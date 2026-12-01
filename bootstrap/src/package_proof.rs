// Copyright Bret Taylor

//! Source-bound evidence for independently checked package declarations.

use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    fs, io,
    path::Path,
    process::ExitCode,
    sync::Arc,
};
use truss::digest::sha256;

use crate::{
    core_validate,
    diagnostic::{Code, Diagnostic},
    elaborate::{
        PortableContractReference, PortableDeclarationEvidence, check_contract_declarations,
        check_linked_contract_declarations,
    },
    ir::{ExprKind, Program, Ty},
    native,
    package::{Coordinate, Inputs, Loaded, LoadedBinding, PublishedContract},
    package_lowering::{self, Lowering},
    portable_affine, portable_control, portable_logic, portable_storage, syntax,
    target::Target,
};

#[path = "package_proof_product_release.rs"]
mod product_release;

#[path = "package_proof_imported_owner.rs"]
mod imported_owner;

#[path = "package_proof_product_empty.rs"]
mod product_empty;

#[path = "package_proof_text.rs"]
mod text;

use text::decode;

const FILE_NAME: &str = "package.proof";
const PUBLIC_LEMMA: u8 = 1;
const LOWERING_CHOICE: u8 = 4;
const FUNCTION: u8 = 5;
const PROVIDER_OPERATION: u8 = 2;
const SUPPORT: u8 = 3;
const PORTABLE_LOGIC: u16 = 1;
const AFFINE: u16 = 2;
type Check<T> = Result<T, String>;
type Digest = [u8; 32];

const CONTRACT_ACCEPTANCE_BYTES: usize = 8 * 1024 * 1024;

type CheckedLemmas = Arc<[(String, String)]>;

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct ContractSnapshot {
    manifest: Digest,
    sources: Digest,
    evidence: Digest,
    has_dependencies: bool,
}

/// An acceptance contains only theorem names reconstructed after checking the
/// exact locked contract in this invocation. It cannot be read from disk.
#[derive(Default)]
pub(crate) struct ContractAcceptances {
    checked: BTreeMap<ContractSnapshot, CheckedLemmas>,
    bytes: usize,
    pub(crate) replayed: usize,
    pub(crate) reused: usize,
}

impl ContractAcceptances {
    fn admit(&mut self, contract: &PublishedContract) -> Check<CheckedLemmas> {
        let snapshot = ContractSnapshot {
            manifest: *contract.manifest_id.as_bytes(),
            sources: *contract.source_id.as_bytes(),
            evidence: *sha256(&contract.proof).as_bytes(),
            has_dependencies: contract.has_dependencies,
        };
        if let Some(checked) = self.checked.get(&snapshot) {
            self.reused += 1;
            return Ok(Arc::clone(checked));
        }
        let checked = check_contract_evidence(contract)?;
        self.replayed += 1;
        let bytes = size_of::<ContractSnapshot>()
            + size_of::<CheckedLemmas>()
            + checked.len() * size_of::<(String, String)>()
            + checked
                .iter()
                .map(|(owner, name)| owner.len() + name.len())
                .sum::<usize>();
        if bytes <= CONTRACT_ACCEPTANCE_BYTES - self.bytes {
            self.checked.insert(snapshot, Arc::clone(&checked));
            self.bytes += bytes;
        }
        Ok(checked)
    }
}

struct Claim<'a> {
    kind: u8,
    owner: &'a str,
    name: &'a str,
    subject: Digest,
    family: Family,
    lowering: Option<Lowering>,
}

impl Claim<'_> {
    fn site(&self) -> u32 {
        self.lowering.map_or(0, |_| package_lowering::SITE)
    }

    fn argument(&self) -> u32 {
        self.lowering.map_or(0, |choice| choice.argument)
    }

    fn key(&self) -> (u8, &str, &str, u32) {
        (self.kind, self.owner, self.name, self.site())
    }
}

fn lowering_claim<'a>(
    function_id: usize,
    function: &'a crate::ir::Function,
    owner: &'a str,
    identity: &[u8; 32],
) -> Option<Claim<'a>> {
    let lowering = Lowering::at(function_id, function)?;
    let name = function
        .provider_specialization
        .as_ref()
        .map_or(function.name.as_str(), |specialization| {
            specialization.operation.as_str()
        });
    Some(Claim {
        kind: LOWERING_CHOICE,
        owner,
        name,
        subject: lowering.subject(identity, owner, name),
        family: Family::Checked,
        lowering: Some(lowering),
    })
}

#[derive(Default)]
pub(crate) struct PublishedClaims {
    pub(crate) providers: BTreeSet<usize>,
    pub(crate) lowering: Vec<Lowering>,
    generic_operations: BTreeMap<usize, BTreeSet<String>>,
    contracts: BTreeSet<Coordinate>,
    lemmas: BTreeMap<usize, BTreeSet<String>>,
}

impl PublishedClaims {
    pub(crate) fn admits_lemma_reference(&self, theorem: &crate::proof::LemmaReference) -> bool {
        self.lemmas
            .get(&theorem.binding)
            .is_some_and(|members| members.contains(&format!("model lemma {}", theorem.name)))
    }

    pub(crate) fn admits_imported_call(&self, function: &crate::ir::Function) -> bool {
        let Some(scope) = function.representation_scope else {
            return false;
        };
        self.providers.contains(&scope)
            && function
                .provider_specialization
                .as_ref()
                .is_none_or(|specialization| {
                    self.generic_operations
                        .get(&scope)
                        .is_some_and(|operations| operations.contains(&specialization.operation))
                })
    }

    pub(crate) fn admits_lemma(&self, lemma: &crate::ir::Function) -> bool {
        if let Some(scope) = lemma.representation_scope {
            return lemma.proof.lemma_binding == Some(scope) && self.providers.contains(&scope);
        }
        lemma
            .proof
            .lemma_binding
            .and_then(|scope| self.lemmas.get(&scope))
            .is_some_and(|names| names.contains(&lemma.name))
    }
}

enum Family {
    Checked,
    Logic(Vec<u8>),
    Affine(Vec<portable_affine::Judgment>),
    RankedModel(Vec<portable_affine::Judgment>),
}

#[derive(Clone, Copy)]
enum Goal<'a> {
    Logic(&'a [u8]),
    Affine(&'a portable_affine::Judgment),
}

impl Goal<'_> {
    fn key(self) -> (u16, Digest) {
        match self {
            Self::Logic(goal) => (PORTABLE_LOGIC, *sha256(goal).as_bytes()),
            Self::Affine(goal) => (AFFINE, goal.key),
        }
    }

    fn replay(self, block: &Block) -> Check<()> {
        match (self, block.rule) {
            (Self::Logic(goal), PORTABLE_LOGIC) => {
                portable_logic::replay_checked(goal, &block.bytes)
            }
            (Self::Affine(goal), AFFINE) => goal.replay(&block.bytes),
            _ => Err("proof block has a different rule than its obligation".into()),
        }
    }

    fn prove(self) -> Check<Vec<u8>> {
        match self {
            Self::Logic(goal) => portable_logic::prove_checked(goal),
            Self::Affine(goal) => goal.prove(),
        }
    }
}

impl Claim<'_> {
    fn goals(&self) -> Check<Vec<Goal<'_>>> {
        Ok(match &self.family {
            Family::Checked => Vec::new(),
            Family::Logic(bytes) => portable_logic::approved_roots(bytes)?
                .into_iter()
                .map(Goal::Logic)
                .collect(),
            Family::Affine(goals) | Family::RankedModel(goals) => {
                goals.iter().map(Goal::Affine).collect()
            }
        })
    }
}

fn contract_claims<'a>(
    source: &'a syntax::Source,
    source_id: &Digest,
    has_dependencies: bool,
) -> Result<Vec<Claim<'a>>, crate::elaborate::Error> {
    lower_contract_claims(
        check_contract_declarations(source, has_dependencies)?,
        source_id,
    )
}

fn lower_contract_claims<'a>(
    declarations: Vec<crate::elaborate::PortableDeclarationClaim<'a>>,
    source_id: &Digest,
) -> Result<Vec<Claim<'a>>, crate::elaborate::Error> {
    let mut claims = Vec::new();
    for declaration in declarations {
        let (kind, subject, family) = match declaration.evidence {
            PortableDeclarationEvidence::Logic(judgment) => {
                let family = portable_logic::package_lemma_subject(
                    declaration.owner,
                    declaration.name,
                    judgment,
                )?;
                (
                    PUBLIC_LEMMA,
                    *sha256(&family).as_bytes(),
                    Family::Logic(family),
                )
            }
            PortableDeclarationEvidence::Scoped(roots) => {
                let subject = source_lemma_subject(
                    b"truss-package-source-lemma-v1\0",
                    source_id,
                    declaration.owner,
                    declaration.name,
                    &roots,
                )?;
                (PUBLIC_LEMMA, subject, Family::Affine(roots))
            }
            PortableDeclarationEvidence::Ranked(roots) => {
                let subject = source_lemma_subject(
                    b"truss-package-ranked-model-v1\0",
                    source_id,
                    declaration.owner,
                    declaration.name,
                    &roots,
                )?;
                (SUPPORT, subject, Family::RankedModel(roots))
            }
            PortableDeclarationEvidence::BlockDigest => (
                SUPPORT,
                block_digest_subject(source_id, declaration.owner, declaration.name)?,
                Family::Checked,
            ),
        };
        claims.push(Claim {
            lowering: None,
            kind,
            owner: declaration.owner,
            name: declaration.name,
            subject,
            family,
        });
    }
    claims.sort_unstable_by_key(|claim| (claim.kind, claim.owner, claim.name));
    Ok(claims)
}

fn block_digest_subject(source_id: &Digest, owner: &str, member: &str) -> Check<Digest> {
    let mut subject = b"truss-package-block-digest-declaration-v1\0".to_vec();
    subject.extend_from_slice(source_id);
    for name in [owner, member] {
        let length = u32::try_from(name.len())
            .map_err(|_| "block digest declaration name exceeds size limit")?;
        subject.extend_from_slice(&length.to_le_bytes());
        subject.extend_from_slice(name.as_bytes());
    }
    Ok(*sha256(&subject).as_bytes())
}

fn source_lemma_subject(
    domain: &[u8],
    source_id: &Digest,
    owner: &str,
    member: &str,
    roots: &[portable_affine::Judgment],
) -> Check<Digest> {
    if roots.len() > portable_logic::MAX_CLAIM_ROOTS
        || roots.windows(2).any(|pair| pair[0].key >= pair[1].key)
    {
        return Err("source lemma roots must be sorted and unique".into());
    }
    let mut subject = domain.to_vec();
    subject.extend_from_slice(source_id);
    for name in [owner, member] {
        let length =
            u32::try_from(name.len()).map_err(|_| "source lemma name exceeds size limit")?;
        subject.extend_from_slice(&length.to_le_bytes());
        subject.extend_from_slice(name.as_bytes());
    }
    subject.extend_from_slice(&(roots.len() as u32).to_le_bytes());
    for root in roots {
        subject.extend_from_slice(&root.key);
    }
    Ok(*sha256(&subject).as_bytes())
}

fn claims<'a>(
    inputs: &Inputs,
    loaded: &'a Loaded,
    program: &'a Program,
    admitted: &PublishedClaims,
) -> Check<Vec<Claim<'a>>> {
    let source = &loaded.client;
    let mut owned = loaded
        .bindings
        .iter()
        .enumerate()
        .filter(|(_, binding)| binding.is_owned());
    if let [implementation] = source.implementations.as_slice()
        && let Some((scope, binding)) = owned.next()
        && owned.next().is_none()
        && source.functions.is_empty()
        && source.externals.is_empty()
        && source.contracts.is_empty()
        && source.records.is_empty()
        && source.tagged_enums.is_empty()
        && source.constants.is_empty()
        && binding.provider.name == implementation.name
    {
        let functions: Vec<_> = program
            .functions
            .iter()
            .enumerate()
            .filter_map(|(id, function)| {
                (function.representation_scope == Some(scope)).then_some(id)
            })
            .collect();
        return provider_claims(loaded, scope, binding, program, &functions, admitted);
    }
    let ordinary = || {
        program
            .functions
            .iter()
            .enumerate()
            .filter(|(_, function)| function.representation_scope.is_none())
    };
    if !source.contracts.is_empty()
        || !source.implementations.is_empty()
        || !source.externals.is_empty()
        || program
            .proof_lemmas
            .iter()
            .any(|lemma| !admitted.admits_lemma(lemma))
        || source.functions.is_empty()
        || source.functions.len() != ordinary().count()
        || source
            .functions
            .iter()
            .any(|function| !function.type_parameters.is_empty())
    {
        return Err("package is outside the supported proof profile".into());
    }

    let legacy_client = matches!(&loaded.bindings[..], [binding]
        if binding.legacy_frame_threshold().is_some());
    let contracts = inputs.caller_contract_id();
    let mut claims = Vec::with_capacity(source.functions.len());
    for (index, function) in ordinary() {
        let entry = Some(index) == program.entry;
        let constant = entry.then(|| constant_entry(source, function)).flatten();
        let (subject, family) = if let Some(value) = constant {
            let mut input = b"truss-package-constant-entry-v1\0".to_vec();
            input.push(value);
            (*sha256(&input).as_bytes(), Family::Checked)
        } else if !legacy_client && !crate::proof::function_needs_proof(program, function) {
            // The typed and ownership checkers already examined this body.
            // Ordinary runtime guards remain responsible for dynamic traps.
            let mut input = b"truss-package-ordinary-function-v1\0".to_vec();
            input.extend_from_slice(loaded.source_id.as_bytes());
            input.extend_from_slice(contracts.as_bytes());
            input.extend_from_slice(function.name.as_bytes());
            (*sha256(&input).as_bytes(), Family::Checked)
        } else if entry {
            if function.parameters != 0
                || function.result != Ty::Unsigned(8)
                || function.host_io
                || function.proof.stream_io
                || !function.proof.requires.is_empty()
                || !function.proof.terminates
                || !function.calls.is_empty()
            {
                return Err(format!(
                    "{}: package entry point needs an unsupported proof",
                    function.name
                ));
            }
            let mut identity = b"truss-package-affine-entry-v1\0".to_vec();
            identity.extend_from_slice(loaded.lock_id.as_bytes());
            identity.extend_from_slice(loaded.source_id.as_bytes());
            let (subject, roots) = portable_affine::function_subject(
                sha256(&identity),
                program,
                function,
                &BTreeSet::new(),
                &BTreeMap::new(),
                None,
            )
            .map_err(|error| format!("{}: {error}", function.name))?;
            (subject, Family::Affine(roots))
        } else {
            let family = portable_logic::package_store_subject(
                (loaded.source_id, loaded.lock_id),
                &program.functions,
                index,
            )
            .map_err(|error| format!("{}: {error}", function.name))?;
            (*sha256(&family).as_bytes(), Family::Logic(family))
        };
        claims.push(Claim {
            lowering: None,
            kind: FUNCTION,
            owner: "",
            name: &function.name,
            subject,
            family,
        });
    }
    claims.extend(ordinary().filter_map(|(id, function)| {
        lowering_claim(id, function, "", loaded.source_id.as_bytes())
    }));
    claims.sort_unstable_by_key(|claim| (claim.kind, claim.name));
    Ok(claims)
}

fn constant_entry(source: &syntax::Source, function: &crate::ir::Function) -> Option<u8> {
    if function.has_proof
        || function.host_io
        || !function.reads.is_empty()
        || function.parameters != 0
        || function.result != Ty::Unsigned(8)
    {
        return None;
    }
    let syntax = source
        .functions
        .iter()
        .find(|item| item.name == function.name)?;
    if !syntax.requires.is_empty()
        || syntax.ensures.is_some()
        || syntax.terminates
        || syntax.deterministic_bytes
        || !syntax.effects.is_empty()
    {
        return None;
    }
    let body = syntax.body.as_ref()?;
    if !body.statements.is_empty() {
        return None;
    }
    let syntax::Expr::Number(literal) = body.tail.as_deref()? else {
        return None;
    };
    let ExprKind::Number(value) = function.body.tail.as_deref()?.kind else {
        return None;
    };
    (value == *literal)
        .then(|| u8::try_from(value).ok())
        .flatten()
}

fn admitted_generic_equalities<'a>(
    loaded: &'a Loaded,
    caller: &'a LoadedBinding,
    declaration: &'a syntax::Function,
    admitted: &PublishedClaims,
) -> Option<Vec<portable_affine::ImportedEquality<'a>>> {
    let mut roles = BTreeSet::new();
    let mut equalities = Vec::new();
    for (alias, role) in &declaration.imports {
        let owner = (!caller.is_owned()).then_some(&caller.provider_scope);
        let mut candidates = loaded.bindings.iter().enumerate().filter(|(_, binding)| {
            binding.declaring.as_ref() == owner
                && binding.contract.name == *role
                && !binding.is_owned()
        });
        let (scope, target) = candidates.next()?;
        if !roles.insert(alias)
            || candidates.next().is_some()
            || !admitted.providers.contains(&scope)
        {
            return None;
        }
        let operations = admitted.generic_operations.get(&scope)?;
        equalities.extend(
            target
                .contract
                .functions
                .iter()
                .filter(|operation| operations.contains(&operation.name))
                .filter_map(|operation| {
                    portable_affine::ImportedEquality::from_declaration(alias, operation)
                }),
        );
    }
    Some(equalities)
}

fn admitted_reserve_summaries<'a>(
    loaded: &'a Loaded,
    caller: &'a LoadedBinding,
    declaration: &'a syntax::Function,
    admitted: &PublishedClaims,
) -> Vec<portable_affine::ImportedReserve<'a>> {
    let owner = (!caller.is_owned()).then_some(&caller.provider_scope);
    declaration
        .imports
        .iter()
        .flat_map(|(alias, contract)| {
            let mut candidates = loaded.bindings.iter().enumerate().filter(|(_, binding)| {
                binding.declaring.as_ref() == owner
                    && binding.contract.name == *contract
                    && !binding.is_owned()
            });
            let Some((scope, target)) = candidates.next() else {
                return vec![];
            };
            if candidates.next().is_some() || !admitted.providers.contains(&scope) {
                return vec![];
            }
            let Some(operations) = admitted.generic_operations.get(&scope) else {
                return vec![];
            };
            target
                .contract
                .functions
                .iter()
                .filter(|operation| operations.contains(&operation.name))
                .filter_map(|declaration| {
                    let records = &target.contract_records;
                    let motion = if crate::elaborate::check_reserve_summary(records, declaration)
                        .is_ok()
                    {
                        portable_affine::StorageMotion::Reserve
                    } else if crate::elaborate::check_grow_summary(records, declaration).is_ok() {
                        portable_affine::StorageMotion::Grow
                    } else {
                        return None;
                    };
                    Some(portable_affine::ImportedReserve {
                        alias,
                        motion,
                        declaration,
                        records,
                    })
                })
                .collect()
        })
        .collect()
}

fn provider_claims<'a>(
    loaded: &'a Loaded,
    scope: usize,
    binding: &'a LoadedBinding,
    program: &'a Program,
    function_ids: &[usize],
    admitted: &PublishedClaims,
) -> Check<Vec<Claim<'a>>> {
    if binding.contract.functions.is_empty()
        || binding.provider.functions.len() != binding.contract.functions.len()
        || binding.contract.buffer_model.is_some()
        || (!binding.contract.lemmas.is_empty()
            || !binding.contract.model_functions.is_empty()
            || !binding.contract.predicates.is_empty())
            && !admitted.contracts.contains(&binding.contract_scope)
    {
        return Err("provider is outside the supported proof profile".into());
    }
    let identities = (
        binding.provider_definition_id,
        sha256(b"truss-package-provider-v1\0"),
    );
    let mut bodies: BTreeMap<_, _> = binding
        .provider
        .functions
        .iter()
        .map(|function| (function.name.as_str(), function))
        .collect();
    let mut functions: BTreeMap<_, Vec<_>> = BTreeMap::new();
    for &id in function_ids {
        crate::proof::verify_deterministic_byte_operation(program, id).map_err(String::from)?;
        let function = &program.functions[id];
        let name = function
            .provider_specialization
            .as_ref()
            .map_or(function.name.as_str(), |specialization| {
                specialization.operation.as_str()
            });
        functions.entry(name).or_default().push(id);
    }

    let readonly: BTreeMap<_, _> = binding
        .provider
        .private_functions
        .iter()
        .enumerate()
        .filter_map(|(ordinal, declaration)| {
            let [function] = functions.get(declaration.name.as_str())?.as_slice() else {
                return None;
            };
            ((portable_affine::readonly_word_slice(declaration)
                || portable_affine::pure_word_record(
                    declaration,
                    &binding.provider.private_records,
                ))
                && program.functions[*function].calls.is_empty())
            .then_some((ordinal, *function))
        })
        .collect();
    let mut helpers = Vec::with_capacity(binding.provider.private_functions.len());
    let mut move_helpers = BTreeSet::new();
    let mut slice_helpers = BTreeMap::new();
    let mut bounded_declarations = binding.contract.functions.clone();
    let mut bounded_slots = BTreeMap::new();
    let mut concrete_prefix_summaries = BTreeSet::new();
    for (ordinal, declaration) in binding.provider.private_functions.iter().enumerate() {
        let concrete = portable_affine::writable_record_prefix_summary(declaration, &binding.contract_records)
            && functions.get(declaration.name.as_str()).is_some_and(|instances| {
                matches!(instances.as_slice(), [id] if program.functions[*id].calls.is_empty())
            });
        if declaration
            .type_parameter_domains
            .iter()
            .any(Option::is_some)
            || concrete
        {
            if concrete {
                concrete_prefix_summaries.insert(bounded_declarations.len());
            }
            bounded_slots.insert(ordinal, bounded_declarations.len());
            let mut signature = declaration.clone();
            signature.imports.clear();
            signature.body = None;
            bounded_declarations.push(signature);
        }
    }
    let mut bounded_support = concrete_prefix_summaries
        .into_iter()
        .map(|slot| (slot, BTreeSet::new()))
        .collect::<BTreeMap<_, _>>();
    let mut transfer_instances = BTreeMap::new();
    let mut owner_support = Vec::new();
    let mut scalar_helpers = BTreeMap::new();
    let mut owner_helpers = BTreeMap::new();
    let mut claims = Vec::with_capacity(
        binding.contract.functions.len() + binding.provider.private_functions.len(),
    );
    for (ordinal, declaration) in binding.provider.private_functions.iter().enumerate() {
        let materialized = functions
            .remove(declaration.name.as_str())
            .unwrap_or_default();
        if !declaration.type_parameters.is_empty() {
            let context =
                |error| format!("{}.{}: {error}", binding.provider.name, declaration.name);
            if materialized
                .iter()
                .any(|&id| program.functions[id].provider_specialization.is_none())
            {
                return Err(context(
                    "missing type identities for a materialized helper".into(),
                ));
            }
            if let Some(&slot) = bounded_slots.get(&ordinal)
                && portable_affine::generic_owner_candidate(declaration)
            {
                owner_support.push((slot, declaration));
                continue;
            }
            if let Some(subject) = crate::portable_slice_copy::subject(
                binding.provider_definition_id,
                None,
                declaration,
            ) {
                slice_helpers.insert(ordinal, BTreeSet::new());
                claims.push(Claim {
                    lowering: None,
                    kind: SUPPORT,
                    owner: &binding.provider.name,
                    name: &declaration.name,
                    subject,
                    family: Family::Checked,
                });
                continue;
            }
            if let Some(&slot) = bounded_slots.get(&ordinal)
                && let Some(equalities) =
                    admitted_generic_equalities(loaded, binding, declaration, admitted)
                && let Ok((subject, roots, calls)) = portable_affine::private_bounded_subject(
                    binding.provider_definition_id,
                    program,
                    declaration,
                    &binding.contract_records,
                    &bounded_declarations,
                    &equalities,
                )
            {
                bounded_support.insert(slot, calls);
                claims.push(Claim {
                    lowering: None,
                    kind: SUPPORT,
                    owner: &binding.provider.name,
                    name: &declaration.name,
                    subject,
                    family: Family::Affine(roots),
                });
                continue;
            }
            if portable_affine::has_nominal_slice(declaration) {
                let (subject, roots, calls) = portable_affine::private_slice_subject(
                    binding.provider_definition_id,
                    program,
                    declaration,
                    &binding.provider.private_records,
                    &binding.provider.private_functions,
                    &binding.contract.model_functions,
                    &readonly,
                )
                .map_err(context)?;
                slice_helpers.insert(ordinal, calls);
                claims.push(Claim {
                    lowering: None,
                    kind: SUPPORT,
                    owner: &binding.provider.name,
                    name: &declaration.name,
                    subject,
                    family: Family::Affine(roots),
                });
                continue;
            }
            let (roots, destination) = portable_storage::check_transfer_body(
                &binding.contract_records,
                &binding.contract,
                &binding.provider,
                ordinal,
            )
            .map_err(context)?;
            for id in materialized {
                let instance = &program.functions[id];
                if !portable_storage::matches_transfer_instance(instance, declaration) {
                    return Err(context(
                        "invalid typed storage transfer specialization".into(),
                    ));
                }
                transfer_instances.insert(id, destination);
            }
            let subject = portable_affine::subject_for_judgments(
                binding.provider_definition_id,
                &declaration.name,
                &roots,
            )
            .map_err(context)?;
            move_helpers.insert(ordinal);
            claims.push(Claim {
                lowering: None,
                kind: SUPPORT,
                owner: &binding.provider.name,
                name: &declaration.name,
                subject,
                family: Family::Affine(roots),
            });
            continue;
        }
        let [id] = materialized.as_slice() else {
            return Err(format!(
                "{}: missing checked support declaration",
                declaration.name
            ));
        };
        if readonly.contains_key(&ordinal) {
            slice_helpers.insert(ordinal, BTreeSet::new());
        }
        helpers.push((declaration, *id));
    }
    portable_affine::reject_bounded_call_cycles(&slice_helpers)?;
    let local: BTreeSet<_> = function_ids
        .iter()
        .copied()
        .filter(|&id| program.functions[id].provider_specialization.is_none())
        .collect();
    let imported: BTreeSet<_> = local
        .iter()
        .flat_map(|&id| program.functions[id].calls.iter().copied())
        .filter(|&id| admitted.admits_imported_call(&program.functions[id]))
        .collect();
    portable_control::check_calls(program, &local, &imported, &transfer_instances)?;
    let mut callees: BTreeSet<_> = local.union(&imported).copied().collect();
    callees.extend(
        program
            .functions
            .iter()
            .enumerate()
            .filter_map(|(id, target)| {
                (target.proof.computed_reference.is_some() && admitted.admits_imported_call(target))
                    .then_some(id)
            }),
    );

    for (declaration, id) in helpers {
        let (subject, family) = concrete_provider_claim(
            binding,
            program,
            id,
            declaration,
            &callees,
            &transfer_instances,
            admitted,
        )
        .map_err(|error| format!("{}.{}: {error}", binding.provider.name, declaration.name))?;
        scalar_helpers.insert(declaration.name.as_str(), &program.functions[id]);
        owner_helpers.insert(
            declaration.name.as_str(),
            (declaration, &program.functions[id]),
        );
        claims.push(Claim {
            lowering: None,
            kind: SUPPORT,
            owner: &binding.provider.name,
            name: &declaration.name,
            subject,
            family,
        });
    }
    let mut generic_calls = bounded_support;
    for (slot, declaration) in owner_support {
        if binding
            .contract_constants
            .iter()
            .any(|constant| matches!(constant.name.as_str(), "SizeOverflow" | "OutOfMemory"))
        {
            return Err("allocation result variant is shadowed by a contract constant".into());
        }
        let mut signature = declaration.clone();
        signature.imports.clear();
        signature.body = None;
        let mut body = declaration.clone();
        body.effects.clear();
        body.requires.clear();
        body.ensures = None;
        let summaries = admitted_reserve_summaries(loaded, binding, declaration, admitted);
        let (subject, roots, calls) = portable_affine::generic_owner_subject(
            binding.provider_definition_id,
            &signature,
            &body,
            &binding.contract_records,
            &bounded_declarations,
            binding.contract.functions.len(),
            &summaries,
            &binding.provider.constants,
            &owner_helpers,
            true,
        )
        .map_err(|error| format!("{}.{}: {error}", binding.provider.name, declaration.name))?;
        generic_calls.insert(slot, calls);
        claims.push(Claim {
            lowering: None,
            kind: SUPPORT,
            owner: &binding.provider.name,
            name: &declaration.name,
            subject,
            family: Family::Affine(roots),
        });
    }
    let mut reserve_operations = BTreeSet::new();
    let mut push_operations = Vec::new();
    for (ordinal, interface) in binding.contract.functions.iter().enumerate() {
        let name = interface.name.as_str();
        let body = bodies
            .remove(name)
            .ok_or_else(|| format!("missing provider body for {name}"))?;
        let materialized = functions.remove(name).unwrap_or_default();
        let (subject, family) = if interface.type_parameters.is_empty() {
            let [id] = materialized.as_slice() else {
                return Err(format!("expected exactly one checked body for {name}"));
            };
            let context = |error| format!("{}.{}: {error}", binding.provider.name, name);
            match concrete_provider_claim(
                binding,
                program,
                *id,
                body,
                &callees,
                &transfer_instances,
                admitted,
            ) {
                Ok(claim) => claim,
                Err(_)
                    if interface.ensures.is_some()
                        && matches!(
                            program.functions[*id].locals.first(),
                            Some(Ty::Slice { mutable: true, .. })
                        ) =>
                {
                    let family =
                        portable_logic::package_store_subject(identities, &program.functions, *id)
                            .map_err(context)?;
                    (*sha256(&family).as_bytes(), Family::Logic(family))
                }
                Err(error) => return Err(context(error)),
            }
        } else if let Some(subject) = (binding.provider.private_records.is_empty()
            && binding.provider.representations.is_empty())
        .then(|| {
            product_empty::subject(
                *binding.provider_definition_id.as_bytes(),
                interface,
                body,
                &binding.contract_records,
            )
        })
        .flatten()
        .or_else(|| {
            product_release::subject(
                *binding.provider_definition_id.as_bytes(),
                interface,
                body,
                &binding.contract_records,
            )
        }) {
            if materialized
                .iter()
                .any(|&id| program.functions[id].provider_specialization.is_none())
            {
                return Err(format!(
                    "{name}: missing type identities for a materialized operation"
                ));
            }
            (subject, Family::Checked)
        } else if let Some(subject) = crate::portable_slice_copy::subject(
            binding.provider_definition_id,
            Some(interface),
            body,
        ) {
            (subject, Family::Checked)
        } else if portable_affine::has_nominal_slice(interface)
            && interface.type_parameter_domains.iter().all(Option::is_none)
        {
            if materialized
                .iter()
                .any(|&id| program.functions[id].provider_specialization.is_none())
            {
                return Err(format!(
                    "{name}: missing type identities for a materialized operation"
                ));
            }
            let (subject, roots, calls) = portable_affine::provider_slice_subject(
                binding.provider_definition_id,
                program,
                interface,
                body,
                &binding.provider.private_records,
                &binding.provider.private_functions,
                &binding.contract.model_functions,
                &readonly,
            )
            .map_err(|error| format!("{}.{}: {error}", binding.provider.name, name))?;
            if !calls
                .iter()
                .all(|ordinal| slice_helpers.contains_key(ordinal))
            {
                return Err(format!("{name}: missing checked generic slice helper"));
            }
            (subject, Family::Affine(roots))
        } else if interface.type_parameter_domains.iter().any(Option::is_some) {
            if !binding.contract_enums.is_empty()
                || !binding.contract.opaque_types.is_empty()
                || !binding.contract.enums.is_empty()
                || !binding.provider.representations.is_empty()
                || !binding.provider.private_records.is_empty()
                || !binding.provider.externals.is_empty()
                || materialized
                    .iter()
                    .any(|&id| program.functions[id].provider_specialization.is_none())
            {
                return Err(format!(
                    "{name}: bounded generic proof requires public layouts and supported effects"
                ));
            }
            let planned = if portable_affine::generic_owner_candidate(interface) {
                if binding.contract_constants.iter().any(|constant| {
                    matches!(constant.name.as_str(), "SizeOverflow" | "OutOfMemory")
                }) {
                    return Err(
                        "allocation result variant is shadowed by a contract constant".into(),
                    );
                }
                let summaries = admitted_reserve_summaries(loaded, binding, body, admitted);
                portable_affine::generic_owner_subject(
                    binding.provider_definition_id,
                    interface,
                    body,
                    &binding.contract_records,
                    &bounded_declarations,
                    binding.contract.functions.len(),
                    &summaries,
                    &binding.provider.constants,
                    &owner_helpers,
                    false,
                )
            } else {
                portable_affine::bounded_provider_subject(
                    binding.provider_definition_id,
                    program,
                    interface,
                    body,
                    &binding.contract_records,
                    &bounded_declarations,
                )
            };
            let (subject, roots, calls) =
                planned.map_err(|error| format!("{}.{}: {error}", binding.provider.name, name))?;
            generic_calls.insert(ordinal, calls);
            (subject, Family::Affine(roots))
        } else {
            if !binding.contract_enums.is_empty()
                || !binding.contract.opaque_types.is_empty()
                || !binding.contract.enums.is_empty()
                || !binding.provider.representations.is_empty()
                || !binding.provider.private_records.is_empty()
                || !binding.provider.externals.is_empty()
            {
                return Err(format!(
                    "{name}: portable storage cannot assume a private type definition"
                ));
            }
            if !binding.contract_records.is_empty() {
                crate::elaborate::check_storage_contract_declaration(
                    interface,
                    &binding.contract_records,
                )
                .map_err(|error| format!("{}.{}: {error}", binding.provider.name, name))?;
            }
            if materialized
                .iter()
                .any(|&id| program.functions[id].provider_specialization.is_none())
            {
                return Err(format!(
                    "{name}: missing type identities for a materialized operation"
                ));
            }
            match portable_storage::provider_subject(
                binding.provider_definition_id,
                interface,
                body,
            ) {
                Ok(subject) => (subject, Family::Checked),
                Err(error) if move_helpers.is_empty() => {
                    return Err(format!("{}.{}: {error}", binding.provider.name, name));
                }
                Err(_) => {
                    let context = |error| format!("{}.{}: {error}", binding.provider.name, name);
                    if binding
                        .contract_constants
                        .iter()
                        .any(|constant| constant.name == "SizeOverflow")
                    {
                        return Err(context(
                            "portable storage cannot shadow the allocation error variant".into(),
                        ));
                    }
                    if interface.params.iter().any(|parameter| {
                        matches!(&parameter.ty, syntax::Type::Named(name)
                            if interface.type_parameters.contains(name))
                    }) {
                        push_operations.push((ordinal, name));
                        continue;
                    }
                    let roots = if interface.params.len() == 3 {
                        let roots = portable_storage::check_reserve_body(
                            &binding.contract_records,
                            &binding.contract,
                            &binding.provider,
                            ordinal,
                            &move_helpers,
                            &scalar_helpers,
                        )
                        .map_err(context)?;
                        reserve_operations.insert(ordinal);
                        roots
                    } else {
                        portable_storage::check_growth_body(
                            &binding.contract_records,
                            &binding.contract,
                            &binding.provider,
                            ordinal,
                            &move_helpers,
                        )
                        .map_err(context)?
                    };
                    let subject = portable_affine::subject_for_judgments(
                        binding.provider_definition_id,
                        name,
                        &roots,
                    )
                    .map_err(context)?;
                    (subject, Family::Affine(roots))
                }
            }
        };
        claims.push(Claim {
            lowering: None,
            kind: PROVIDER_OPERATION,
            owner: &binding.provider.name,
            name,
            subject,
            family,
        });
    }
    for (ordinal, name) in push_operations {
        let context = |error| format!("{}.{}: {error}", binding.provider.name, name);
        let roots = portable_storage::check_push_body(
            &binding.contract_records,
            &binding.contract,
            &binding.provider,
            ordinal,
            &reserve_operations,
        )
        .map_err(context)?;
        let subject =
            portable_affine::subject_for_judgments(binding.provider_definition_id, name, &roots)
                .map_err(context)?;
        claims.push(Claim {
            lowering: None,
            kind: PROVIDER_OPERATION,
            owner: &binding.provider.name,
            name,
            subject,
            family: Family::Affine(roots),
        });
    }
    if !bodies.is_empty() || !functions.is_empty() {
        return Err("unexpected provider declarations outside the proof inventory".into());
    }
    claims.extend(function_ids.iter().filter_map(|&id| {
        lowering_claim(
            id,
            &program.functions[id],
            &binding.provider.name,
            binding.provider_definition_id.as_bytes(),
        )
    }));
    let mut refinements: BTreeMap<_, _> = binding
        .provider
        .lemma_refinements
        .iter()
        .map(|declaration| {
            (
                format!("model lemma {}", declaration.name),
                declaration.name.as_str(),
            )
        })
        .collect();
    for lemma in &program.proof_lemmas {
        if lemma.representation_scope != Some(scope) {
            continue;
        }
        let name = refinements
            .remove(&lemma.name)
            .ok_or("unexpected provider model lemma")?;
        let roots = crate::elaborate::provider_lemma_obligations(lemma, program)
            .map_err(|error| format!("{}.{}: {error}", binding.provider.name, name))?;
        let subject = source_lemma_subject(
            b"truss-package-provider-lemma-v1\0",
            binding.provider_definition_id.as_bytes(),
            &binding.provider.name,
            name,
            &roots,
        )?;
        claims.push(Claim {
            kind: PUBLIC_LEMMA,
            family: Family::Affine(roots),
            owner: &binding.provider.name,
            name,
            subject,
            lowering: None,
        });
    }
    if !refinements.is_empty() {
        return Err("missing provider model lemma in proof inventory".into());
    }
    claims.sort_unstable_by_key(|claim| (claim.kind, claim.name));
    portable_affine::reject_bounded_call_cycles(&generic_calls)?;
    Ok(claims)
}

fn concrete_provider_claim(
    binding: &LoadedBinding,
    program: &Program,
    id: usize,
    source: &syntax::Function,
    callees: &BTreeSet<usize>,
    transfer_instances: &BTreeMap<usize, usize>,
    admitted: &PublishedClaims,
) -> Check<(Digest, Family)> {
    let definition = binding.provider_definition_id;
    let function = &program.functions[id];
    if let Some(subject) =
        portable_storage::forwarded_transfer(definition, function, source, transfer_instances)
    {
        return Ok((subject, Family::Checked));
    }
    if let Some(subject) =
        portable_storage::forwarded_allocation(definition, program, function, callees)
    {
        return Ok((subject, Family::Checked));
    }
    if let Some(subject) = portable_storage::moved_storage(definition, program, function) {
        return Ok((subject, Family::Checked));
    }
    if let Ok(subject) = portable_control::subject(definition, program, function, source, callees) {
        return Ok((subject, Family::Checked));
    }
    if let Ok(subject) =
        crate::portable_resource_control::subject(definition, program, function, source, callees)
    {
        return Ok((subject, Family::Checked));
    }
    if let Some(subject) = imported_owner::subject(definition, program, function, source, callees) {
        return Ok((subject, Family::Checked));
    }
    if let Ok(roots) = crate::elaborate::loop_obligations(
        program, function, admitted, callees, false,
    )
    .or_else(|_| crate::elaborate::loop_obligations(program, function, admitted, callees, true))
    {
        let subject = portable_affine::subject_for_judgments(definition, &function.name, &roots)?;
        return Ok((subject, Family::Affine(roots)));
    }
    if let Ok(roots) =
        crate::elaborate::word_store_obligations(program, function, admitted, callees)
    {
        let subject = portable_affine::subject_for_judgments(definition, &function.name, &roots)?;
        return Ok((subject, Family::Affine(roots)));
    }
    match portable_affine::function_subject(
        definition,
        program,
        function,
        callees,
        transfer_instances,
        Some(admitted),
    ) {
        Ok((subject, roots)) => Ok((subject, Family::Affine(roots))),
        Err(error) => {
            let roots = crate::elaborate::tagged_forwarding_obligations(program, function, callees)
                .map_err(|_| error)?;
            let subject =
                portable_affine::subject_for_judgments(definition, &function.name, &roots)?;
            Ok((subject, Family::Affine(roots)))
        }
    }
}

fn check_contract_evidence(contract: &PublishedContract) -> Check<CheckedLemmas> {
    let claims = contract_claims(
        &contract.source,
        contract.source_id.as_bytes(),
        contract.has_dependencies,
    )
    .map_err(String::from)?;
    checked_contract_exports(&contract.proof, claims)
}

fn checked_contract_exports(proof: &[u8], claims: Vec<Claim<'_>>) -> Check<CheckedLemmas> {
    decode(proof)?.check(&claims)?;
    Ok(claims
        .into_iter()
        .filter_map(|claim| {
            let kind = if claim.kind == PUBLIC_LEMMA {
                "model lemma"
            } else if matches!(claim.family, Family::RankedModel(_)) {
                "model function"
            } else {
                return None;
            };
            Some((claim.owner.to_owned(), format!("{kind} {}", claim.name)))
        })
        .collect())
}

pub(crate) fn replay_imports(
    inputs: &Inputs,
    loaded: &Loaded,
    program: &Program,
    mut accepted_contracts: Option<&mut ContractAcceptances>,
) -> Check<PublishedClaims> {
    let mut admitted = PublishedClaims::default();
    let mut contract_bindings = BTreeMap::<_, Vec<_>>::new();
    for (scope, binding) in loaded.bindings.iter().enumerate() {
        contract_bindings
            .entry((&binding.contract_scope, binding.contract.name.as_str()))
            .or_default()
            .push(scope);
    }
    enum Record<'a> {
        Contract(&'a PublishedContract),
        Provider(usize, &'a LoadedBinding, Option<&'a [u8]>),
    }
    let mut published: Vec<_> = loaded
        .published_contracts
        .iter()
        .map(|contract| {
            (
                inputs.provider_dependency_rank(&contract.coordinate),
                0,
                Record::Contract(contract),
            )
        })
        .collect();
    published.extend(
        loaded
            .bindings
            .iter()
            .enumerate()
            .filter_map(|(scope, binding)| {
                inputs.published_provider_proof(binding).map(|proof| {
                    (
                        inputs.provider_dependency_rank(&binding.provider_scope),
                        scope,
                        Record::Provider(scope, binding, proof),
                    )
                })
            }),
    );
    if published.is_empty() {
        return Ok(admitted);
    }
    published.sort_unstable_by_key(|(rank, scope, _)| (*rank, *scope));
    let mut functions = vec![Vec::new(); loaded.bindings.len()];
    for (id, function) in program.functions.iter().enumerate() {
        if let Some(scope) = function.representation_scope {
            functions[scope].push(id);
        }
    }
    let mut checked = BTreeMap::new();
    // Resolution retained the proof bytes pinned by the checked lock.
    // Equivalent binding aliases share replay but keep their own function IDs.
    for (_, _, record) in published {
        let (scope, binding, proof) = match record {
            Record::Provider(scope, binding, proof) => (scope, binding, proof),
            Record::Contract(published) => {
                let (name, version) = &published.coordinate;
                let exports = if published.has_dependencies {
                    let owner = &published.coordinate;
                    for (scope, binding) in loaded.bindings.iter().enumerate() {
                        if binding.declaring.as_ref() == Some(owner)
                            && (!admitted.providers.contains(&scope) || !admitted.contracts.contains(&binding.contract_scope)) {
                            return Err(format!("{name}@{version}/package.proof: missing checked declaration dependency"));
                        }
                    }
                    let references = visible_declaration_references(loaded, program, Some(owner));
                    let claims = lower_contract_claims(
                        check_linked_contract_declarations(&published.source, &references).map_err(String::from)?,
                        published.source_id.as_bytes(),
                    ).map_err(String::from)?;
                    checked_contract_exports(&published.proof, claims)
                } else {
                    match accepted_contracts.as_deref_mut() {
                        Some(acceptances) => acceptances.admit(published),
                        None => check_contract_evidence(published),
                    }
                }
                .map_err(|error| format!("{name}@{version}/package.proof: {error}"))?;
                for (owner, lemma) in exports.iter() {
                    if let Some(scopes) =
                        contract_bindings.get(&(&published.coordinate, owner.as_str()))
                    {
                        for &scope in scopes {
                            admitted
                                .lemmas
                                .entry(scope)
                                .or_default()
                                .insert(lemma.clone());
                        }
                    }
                }
                admitted.contracts.insert(published.coordinate.clone());
                continue;
            }
        };
        let mut replay = || -> Check<Vec<Lowering>> {
            let bytes = proof.ok_or("missing required evidence")?;
            let claims = provider_claims(
                loaded,
                scope,
                binding,
                program,
                &functions[scope],
                &admitted,
            )?;
            let identity = (
                *sha256(bytes).as_bytes(),
                claims.iter().map(|claim| claim.subject).collect::<Vec<_>>(),
            );
            let selected = match checked.entry(identity) {
                std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
                std::collections::btree_map::Entry::Vacant(entry) => {
                    entry.insert(decode(bytes)?.check(&claims)?)
                }
            };
            Ok(selected_lowering(&claims, selected))
        };
        let lowering = replay().map_err(|error| {
            format!(
                "{}@{}/package.proof: {error}",
                binding.provider_scope.0, binding.provider_scope.1
            )
        })?;
        admitted.lowering.extend(lowering);
        admitted.providers.insert(scope);
        let generic_operations: BTreeSet<_> = binding
            .contract
            .functions
            .iter()
            .filter(|function| !function.type_parameters.is_empty())
            .map(|function| function.name.clone())
            .collect();
        if !generic_operations.is_empty() {
            admitted
                .generic_operations
                .insert(scope, generic_operations);
        }
    }
    Ok(admitted)
}

fn visible_declaration_references<'a>(
    loaded: &'a Loaded,
    program: &Program,
    owner: Option<&Coordinate>,
) -> Vec<PortableContractReference<'a>> {
    let calls: BTreeMap<_, _> = program
        .functions
        .iter()
        .enumerate()
        .filter_map(|(id, function)| {
            let scope = function.representation_scope?;
            crate::proof::accepts_computed_reference(program, id)
                .then_some(((scope, function.name.as_str()), id))
        })
        .collect();
    loaded
        .bindings
        .iter()
        .enumerate()
        .filter(|(_, binding)| binding.declaring.as_ref() == owner && !binding.is_owned())
        .map(|(scope, binding)| PortableContractReference {
            role: &binding.contract.name,
            definition: binding.provider_definition_id,
            operations: binding
                .contract
                .functions
                .iter()
                .filter_map(|function| {
                    calls
                        .get(&(scope, function.name.as_str()))
                        .map(|id| (function.name.as_str(), *id))
                })
                .collect(),
        })
        .collect()
}

fn linked_contract_claims<'a>(
    inputs: &Inputs,
    loaded: &'a Loaded,
) -> Result<Vec<Claim<'a>>, crate::elaborate::Error> {
    if loaded.bindings.is_empty() {
        return contract_claims(&loaded.client, loaded.source_id.as_bytes(), false);
    }
    let program = loaded.elaborate_declaration_dependencies()?;
    core_validate::validate(&program)?;
    crate::proof::verify_program_proof_constraints(&program).map_err(String::from)?;
    let imported = replay_imports(inputs, loaded, &program, None)?;
    require_import_coverage(loaded, &imported.providers)?;
    let references = visible_declaration_references(loaded, &program, None);
    lower_contract_claims(
        check_linked_contract_declarations(&loaded.client, &references)?,
        loaded.source_id.as_bytes(),
    )
}

pub(crate) fn check_contract_root(
    inputs: &Inputs,
    loaded: &Loaded,
    replay_only: bool,
) -> Result<(), Diagnostic> {
    let claims =
        linked_contract_claims(inputs, loaded).map_err(crate::elaborate::Error::diagnostic)?;
    let path = inputs.source_root.join(FILE_NAME);
    let invalid = |error| {
        Diagnostic::new(
            Code::InvalidEvidence,
            format!("{}: {error}", path.display()),
        )
    };
    match read_evidence(&path).map_err(&invalid)? {
        Some(bytes) => decode(&bytes)
            .and_then(|evidence| evidence.check(&claims).map(|_| ()))
            .map_err(invalid),
        None if replay_only => Err(Diagnostic::new(
            Code::MissingEvidence,
            format!("{}: missing required evidence", path.display()),
        )),
        None if claims.is_empty() => Ok(()),
        None => author(&claims, None).map(|_| ()).map_err(invalid),
    }
}

pub(crate) fn require_import_coverage(loaded: &Loaded, scopes: &BTreeSet<usize>) -> Check<()> {
    for (scope, binding) in loaded.bindings.iter().enumerate() {
        if !binding.is_owned() && !scopes.contains(&scope) {
            let (name, version) = &binding.provider_scope;
            return Err(format!(
                "{name}@{version}/package.proof: missing published conformance for {}",
                binding.contract.name
            ));
        }
    }
    Ok(())
}

struct Entry<'a> {
    kind: u8,
    owner: &'a str,
    name: &'a str,
    site: u32,
    argument: u32,
    subject: Digest,
    roots: Vec<usize>,
}

impl Entry<'_> {
    fn key(&self) -> (u8, &str, &str, u32) {
        (self.kind, self.owner, self.name, self.site)
    }
}

fn selected_lowering(claims: &[Claim<'_>], selected: &[usize]) -> Vec<Lowering> {
    selected
        .iter()
        .filter_map(|&index| claims[index].lowering)
        .collect()
}

struct Block {
    digest: Digest,
    rule: u16,
    bytes: Vec<u8>,
}

impl Block {
    fn witness_key(&self) -> Option<(u16, Digest)> {
        match self.rule {
            PORTABLE_LOGIC => portable_logic::witness_subject(&self.bytes),
            AFFINE => portable_affine::witness_key(&self.bytes),
            _ => None,
        }
        .map(|key| (self.rule, key))
    }
}

struct Evidence<'a> {
    entries: Vec<Entry<'a>>,
    blocks: Vec<Block>,
}

impl Evidence<'_> {
    fn check(&self, claims: &[Claim<'_>]) -> Check<Vec<usize>> {
        let mut entries = self.entries.iter().peekable();
        let mut selected = Vec::new();
        for (index, claim) in claims.iter().enumerate() {
            let Some(entry) = entries.next_if(|entry| entry.key() == claim.key()) else {
                if claim.lowering.is_some() {
                    continue;
                }
                return Err(format!("stale or missing evidence for {}", claim.name));
            };
            if entry.argument != claim.argument() || entry.subject != claim.subject {
                return Err(format!("stale or malformed evidence for {}", claim.name));
            }
            self.replay(entry, &claim.goals()?)
                .map_err(|error| format!("{}: {error}", claim.name))?;
            if claim.lowering.is_some() {
                selected.push(index);
            }
        }
        if entries.next().is_some() {
            return Err("extra declaration or lowering choice".into());
        }
        Ok(selected)
    }

    fn replay(&self, entry: &Entry<'_>, goals: &[Goal<'_>]) -> Check<()> {
        if entry.roots.len() != goals.len() {
            return Err("incomplete or extra proof roots".into());
        }
        for (&index, goal) in entry.roots.iter().zip(goals) {
            goal.replay(&self.blocks[index])?;
        }
        Ok(())
    }
}

fn author(claims: &[Claim<'_>], previous: Option<&Evidence<'_>>) -> Check<Vec<u8>> {
    let mut previous_witnesses: BTreeMap<_, Vec<_>> = BTreeMap::new();
    if let Some(previous) = previous {
        for block in &previous.blocks {
            if let Some(subject) = block.witness_key() {
                previous_witnesses.entry(subject).or_default().push(block);
            }
        }
    }
    let mut pool = BTreeMap::new();
    let mut blocks = Vec::new();
    let mut witnesses = BTreeMap::new();
    let mut entries = Vec::with_capacity(claims.len());
    for claim in claims {
        let goals = claim.goals()?;
        let mut roots = Vec::with_capacity(goals.len());
        for goal in goals {
            let subject = goal.key();
            let rule = subject.0;
            if let Some(&index) = witnesses.get(&subject) {
                roots.push(index);
                continue;
            }
            let prior = previous_witnesses
                .get(&subject)
                .and_then(|blocks| blocks.iter().find(|block| goal.replay(block).is_ok()));
            let (digest, bytes) = if let Some(block) = prior {
                (block.digest, block.bytes.clone())
            } else {
                let bytes = goal
                    .prove()
                    .map_err(|error| format!("{}: {error}", claim.name))?;
                (block_id(rule, &bytes), bytes)
            };
            let index = *pool.entry(digest).or_insert_with(|| {
                let index = blocks.len();
                blocks.push(Block {
                    digest,
                    rule,
                    bytes,
                });
                index
            });
            witnesses.insert(subject, index);
            roots.push(index);
        }
        entries.push(Entry {
            kind: claim.kind,
            owner: claim.owner,
            name: claim.name,
            site: claim.site(),
            argument: claim.argument(),
            subject: claim.subject,
            roots,
        });
    }
    text::encode(&Evidence { entries, blocks })
}

fn block_id(rule: u16, payload: &[u8]) -> Digest {
    let mut bytes = Vec::with_capacity(10 + payload.len());
    bytes.extend_from_slice(&rule.to_le_bytes());
    bytes.extend_from_slice(&(payload.len() as u64).to_le_bytes());
    bytes.extend_from_slice(payload);
    *sha256(&bytes).as_bytes()
}

pub(crate) fn read_evidence(path: &Path) -> Check<Option<Vec<u8>>> {
    match fs::symlink_metadata(path) {
        Ok(metadata) if metadata.is_file() => crate::artifact::read_bytes(path).map(Some),
        Ok(_) => Err("expected a regular file".into()),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(error.to_string()),
    }
}

/// Use the same approved source and replay rules as the author command.
pub(crate) fn replay_root(
    inputs: &Inputs,
    loaded: &Loaded,
    program: &Program,
    admitted: &PublishedClaims,
) -> Option<Check<Vec<Lowering>>> {
    let path = inputs.source_root.join(FILE_NAME);
    let bytes = match read_evidence(&path) {
        Ok(Some(bytes)) => bytes,
        Ok(None) => return None,
        Err(error) => return Some(Err(format!("{}: {error}", path.display()))),
    };
    Some(
        crate::proof::verify_program_proof_constraints(program)
            .map_err(String::from)
            .and_then(|()| claims(inputs, loaded, program, admitted))
            .and_then(|claims| {
                let selected = decode(&bytes)?.check(&claims)?;
                Ok(selected_lowering(&claims, &selected))
            })
            .map_err(|error| format!("{}: {error}", path.display())),
    )
}

pub(crate) fn execute(args: &[OsString]) -> Check<ExitCode> {
    proof_command(args, false)
}

pub(crate) fn prepare(args: &[OsString]) -> Check<ExitCode> {
    proof_command(args, true)
}

fn proof_command(args: &[OsString], prepare_only: bool) -> Check<ExitCode> {
    let mut arguments = args.iter();
    let mode = match arguments.next().and_then(|arg| arg.to_str()) {
        Some(mode @ ("update" | "check" | "inspect")) => mode,
        _ => return Err("expected 'proof update', 'proof check', or 'proof inspect'".into()),
    };
    const USAGE: &str = "expected 'proof update|check|inspect [package] [--target <target>]'";
    let mut root = None;
    let mut target = None;
    while let Some(arg) = arguments.next() {
        if arg == "--target" {
            if target.is_some() {
                return Err(USAGE.into());
            }
            target = Some(
                arguments
                    .next()
                    .and_then(|name| Target::parse(name))
                    .ok_or("expected a supported proof target after --target")?,
            );
        } else if arg.as_encoded_bytes().starts_with(b"-") || root.replace(Path::new(arg)).is_some()
        {
            return Err(USAGE.into());
        }
    }
    let root = root.unwrap_or_else(|| Path::new("."));
    let target = target.unwrap_or_else(Target::installed);
    crate::package_commands::prepare_package(root, target, false)?;
    if !prepare_only {
        execute_at(mode, root, target)
            .map_err(|message| format!("{}: {message}", root.join(FILE_NAME).display()))?;
    }
    Ok(ExitCode::SUCCESS)
}

fn execute_at(mode: &str, root: &Path, target: Target) -> Check<()> {
    let update_lock = if mode == "update" {
        // The directory inode remains stable when the files in it are replaced.
        // The self-hosted Darwin compiler opens that inode with O_EXLOCK.
        let directory = fs::File::open(root).map_err(|error| error.to_string())?;
        if !directory
            .metadata()
            .map_err(|error| error.to_string())?
            .is_dir()
        {
            return Err("expected a package directory".into());
        }
        directory
            .lock()
            .map_err(|error| format!("could not lock the package directory: {error}"))?;
        Some(directory)
    } else {
        None
    };
    let inputs = Inputs::resolve_with_overrides(root, &[], target)?;
    let loaded = inputs.load_checked_lock()?;
    let program;
    let claims = if loaded.client.contracts.is_empty() {
        program = loaded.elaborate_for_proof()?;
        core_validate::validate(&program)?;
        crate::proof::verify_program_proof_constraints(&program).map_err(String::from)?;
        let imported = replay_imports(&inputs, &loaded, &program, None)?;
        require_import_coverage(&loaded, &imported.providers)?;
        claims(&inputs, &loaded, &program, &imported)?
    } else {
        linked_contract_claims(&inputs, &loaded).map_err(String::from)?
    };
    let path = inputs.source_root.join(FILE_NAME);
    let existing = read_evidence(&path)?;
    if update_lock.is_some() {
        let previous = existing.as_deref().and_then(|bytes| decode(bytes).ok());
        if previous
            .as_ref()
            .is_some_and(|proof| proof.check(&claims).is_ok())
        {
            return Ok(());
        }
        let candidate = author(&claims, previous.as_ref())?;
        decode(&candidate)?.check(&claims)?;
        let current = Inputs::resolve_with_overrides(root, &[], target)?.load_checked_lock()?;
        if current.source_id != loaded.source_id || current.lock_id != loaded.lock_id {
            return Err("source or package lock changed during proof generation".into());
        }
        native::atomic_write(&path, &candidate)?;
    } else {
        let bytes = existing.as_deref().ok_or("missing required evidence")?;
        let proof = decode(bytes)?;
        proof.check(&claims)?;
        if mode == "inspect" {
            println!(
                "{} package proof, {} bytes, SHA-256 {}",
                inputs.name,
                bytes.len(),
                sha256(bytes)
            );
            if proof.entries.is_empty() {
                println!("  checked contract declarations, no implementation claims");
            }
            for entry in proof.entries {
                if entry.kind == LOWERING_CHOICE {
                    let scope = if entry.owner.is_empty() {
                        String::new()
                    } else {
                        format!("{}.", entry.owner)
                    };
                    println!(
                        "  checked lowering {scope}{} remainder at site {}, retain {} low bits",
                        entry.name, entry.site, entry.argument,
                    );
                } else if entry.owner.is_empty() {
                    println!("  {} ({} proof roots)", entry.name, entry.roots.len());
                } else {
                    println!(
                        "  {}.{} ({} proof roots)",
                        entry.owner,
                        entry.name,
                        entry.roots.len()
                    );
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn author_reuses_a_checked_witness_across_an_enclosing_subject_change() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/package-proof");
        let inputs = Inputs::resolve(&root).unwrap();
        let loaded = inputs.load_checked_lock().unwrap();
        let program = loaded.elaborate_for_proof().unwrap();
        let mut claims = claims(&inputs, &loaded, &program, &PublishedClaims::default()).unwrap();
        let replace = claims
            .iter_mut()
            .find(|claim| claim.name == "replace")
            .unwrap();
        // The small family has unchanged mathematical goals. A wider scope
        // digest can change when editing the package containing it.
        replace.subject[0] ^= 1;
        let goals = replace.goals().unwrap();
        let Goal::Logic(goal) = goals[0] else {
            panic!("expected a logical goal")
        };
        let mut witness = portable_logic::prove_checked(goal).unwrap();
        let count = u16::from_le_bytes(witness[40..42].try_into().unwrap());
        witness[40..42].copy_from_slice(&(count + 1).to_le_bytes());
        witness.extend_from_within(witness.len() - 7..);
        portable_logic::replay_checked(goal, &witness).unwrap();
        let previous = Evidence {
            entries: Vec::new(),
            blocks: vec![Block {
                digest: block_id(PORTABLE_LOGIC, &witness),
                rule: PORTABLE_LOGIC,
                bytes: witness.clone(),
            }],
        };
        let updated = author(&claims, Some(&previous)).unwrap();
        let proof = decode(&updated).unwrap();
        proof.check(&claims).unwrap();
        assert!(proof.blocks.iter().any(|block| block.bytes == witness));
    }
}
