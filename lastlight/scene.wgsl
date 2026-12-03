// The shaders of a page: the scene shader of the engine in the shading
// language of WebGPU. Truss supplies whole numbers in fixed point with
// sixteen fraction bits and the baked materials, and these light them. The
// page compiles the first part with each of the two that follow it: the
// scene, and the passes after it.

//!common

struct Scene { words: array<vec4<i32>, 72> }
@group(0) @binding(0) var<uniform> scene: Scene;

fn word(index: i32) -> i32 { return scene.words[index / 4][index % 4]; }
fn fixed(value: i32) -> f32 { return f32(value) / 65536.0; }

//!scene
struct Vertex { x: i32, y: i32, z: i32, bits: u32 }
struct Part { m: array<i32, 12>, material: u32, spare0: i32, spare1: i32, spare2: i32 }

@group(0) @binding(1) var<storage, read> cells: array<u32>;
@group(0) @binding(2) var materials: texture_2d_array<f32>;
@group(0) @binding(3) var tiled: sampler;
@group(1) @binding(0) var<storage, read> vertices: array<Vertex>;
@group(1) @binding(1) var<storage, read> parts: array<Part>;

struct Varying {
    @builtin(position) position: vec4<f32>,
    @location(0) world: vec3<f32>,
    @location(1) local: vec3<f32>,
    @location(2) normal: vec3<f32>,
    @location(3) @interpolate(flat) material: u32,
}

fn solid(x: i32, z: i32) -> bool {
    let at = u32(z * 24 + x);
    return ((cells[at / 4u] >> (8u * (at % 4u))) & 255u) != 0u;
}

fn unpack_normal(bits: u32) -> vec3<f32> {
    return vec3<f32>(f32(bits & 255u) - 128.0, f32((bits >> 8u) & 255u) - 128.0, f32((bits >> 16u) & 255u) - 128.0) / 127.0;
}

// Project a point of the world onto the screen.
fn project(world: vec3<f32>) -> vec4<f32> {
    let eye = vec3<f32>(fixed(word(0)), fixed(word(1)), fixed(word(2)));
    let yaw = fixed(word(3)) * (6.2831853 / 4096.0);
    let pitch = fixed(word(4)) * (6.2831853 / 4096.0);
    let forward = vec3<f32>(cos(yaw), 0.0, sin(yaw));
    let right = vec3<f32>(-sin(yaw), 0.0, cos(yaw));
    let p = world - eye;
    var view = vec3<f32>(dot(p, right), p.y, dot(p, forward));
    let cp = cos(pitch);
    let sp = sin(pitch);
    view = vec3<f32>(view.x, view.y * cp - view.z * sp, view.y * sp + view.z * cp);
    let aspect = fixed(word(5));
    let f = 1.0 / tan(0.5 * 1.25);
    let near = 0.03;
    let far = 60.0;
    return vec4<f32>(view.x * f / aspect, view.y * f, (view.z - near) * far / (far - near), view.z);
}

@vertex fn level_vertex(@builtin(vertex_index) id: u32) -> Varying {
    let v = vertices[id];
    var out: Varying;
    out.world = vec3<f32>(fixed(v.x), fixed(v.y), fixed(v.z));
    out.local = out.world;
    out.position = project(out.world);
    out.normal = unpack_normal(v.bits);
    out.material = v.bits >> 24u;
    return out;
}

@vertex fn part_vertex(@builtin(vertex_index) id: u32, @builtin(instance_index) instance: u32) -> Varying {
    let v = vertices[id];
    let part = parts[instance];
    let axis_x = vec3<f32>(fixed(part.m[0]), fixed(part.m[1]), fixed(part.m[2]));
    let axis_y = vec3<f32>(fixed(part.m[3]), fixed(part.m[4]), fixed(part.m[5]));
    let axis_z = vec3<f32>(fixed(part.m[6]), fixed(part.m[7]), fixed(part.m[8]));
    let origin = vec3<f32>(fixed(part.m[9]), fixed(part.m[10]), fixed(part.m[11]));
    let local = vec3<f32>(fixed(v.x), fixed(v.y), fixed(v.z));
    let n = unpack_normal(v.bits);
    var out: Varying;
    out.world = origin + axis_x * local.x + axis_y * local.y + axis_z * local.z;
    out.local = local * vec3<f32>(length(axis_x), length(axis_y), length(axis_z));
    out.position = project(out.world);
    out.normal = axis_x * (n.x / max(dot(axis_x, axis_x), 1e-9)) + axis_y * (n.y / max(dot(axis_y, axis_y), 1e-9))
        + axis_z * (n.z / max(dot(axis_z, axis_z), 1e-9));
    out.material = select(v.bits >> 24u, part.material, part.material != 0u);
    return out;
}

// Whether the way from a point to a light is clear of the solid cells.
fn clear_way(near_point: vec2<f32>, far_point: vec2<f32>) -> f32 {
    var d = far_point - near_point;
    let len = length(d);
    if (len < 1e-4) { return 1.0; }
    d = d / len;
    var cx = i32(floor(near_point.x));
    var cy = i32(floor(near_point.y));
    let ix = 1.0 / max(abs(d.x), 1e-6);
    let iy = 1.0 / max(abs(d.y), 1e-6);
    let sx = select(-1, 1, d.x > 0.0);
    let sy = select(-1, 1, d.y > 0.0);
    var tx = select(near_point.x - f32(cx), f32(cx) + 1.0 - near_point.x, d.x > 0.0) * ix;
    var ty = select(near_point.y - f32(cy), f32(cy) + 1.0 - near_point.y, d.y > 0.0) * iy;
    for (var step = 0; step < 50; step++) {
        if (min(tx, ty) >= len) { return 1.0; }
        if (tx < ty) { tx += ix; cx += sx; } else { ty += iy; cy += sy; }
        if (cx < 0 || cy < 0 || cx >= 24 || cy >= 24) { return 0.0; }
        if (solid(cx, cy)) { return 0.0; }
    }
    return 1.0;
}

// How much of a light reaches a point past the bodies, each a soft sphere.
fn body_shadow(near_point: vec3<f32>, far_point: vec3<f32>) -> f32 {
    var lit = 1.0;
    let count = word(9);
    let way = far_point - near_point;
    let len2 = max(dot(way, way), 1e-6);
    for (var index = 0; index < count; index++) {
        let center = vec3<f32>(fixed(word(160 + 4 * index)), fixed(word(161 + 4 * index)), fixed(word(162 + 4 * index)));
        let radius = fixed(word(163 + 4 * index));
        let rel = center - near_point;
        if (dot(rel, rel) < radius * radius * 1.7) { continue; }
        let along = clamp(dot(rel, way) / len2, 0.0, 1.0);
        let miss = length(rel - way * along);
        lit *= smoothstep(radius * 0.55, radius * 1.35, miss);
    }
    return lit;
}

@fragment fn scene_fragment(in: Varying) -> @location(0) vec4<f32> {
    let eye = vec3<f32>(fixed(word(0)), fixed(word(1)), fixed(word(2)));
    let yaw = fixed(word(3)) * (6.2831853 / 4096.0);
    let pitch = fixed(word(4)) * (6.2831853 / 4096.0);
    let forward = vec3<f32>(cos(yaw) * cos(pitch), sin(pitch), sin(yaw) * cos(pitch));
    var n = normalize(in.normal);
    let face = n;
    let a = abs(n);
    let m = in.material;
    let level = m <= 9u;
    // The place on the material: the world for the rooms, and the part for
    // what moves, which carries its material with it and finer.
    let uv = select(select(in.world.xy, in.world.zy, a.x > 0.5), in.world.xz, a.y > 0.5);
    let luv = select(select(in.local.xy, in.local.zy, a.x > 0.5), in.local.xz, a.y > 0.5);
    let tuv = select(luv * 9.0, uv, level);
    let dx = dpdx(tuv);
    let dy = dpdy(tuv);
    let paint = textureSampleGrad(materials, tiled, tuv, i32(2u * m), dx, dy);
    let relief = textureSampleGrad(materials, tiled, tuv, i32(2u * m + 1u), dx, dy);
    var albedo = paint.rgb * paint.rgb;
    var roughness = max(paint.a, 0.08);
    var metal = relief.a;
    var glow = vec3<f32>(0.0);
    let baked = m <= 4u || (m >= 7u && m <= 13u) || m == 16u || (m >= 18u && m <= 21u);
    if (baked) {
        let lean = relief.xyz * 2.0 - 1.0;
        let along = select(select(vec3<f32>(1.0, 0.0, 0.0), vec3<f32>(0.0, 0.0, 1.0), a.x > 0.5), vec3<f32>(1.0, 0.0, 0.0), a.y > 0.5);
        let up = select(vec3<f32>(0.0, 1.0, 0.0), vec3<f32>(0.0, 0.0, 1.0), a.y > 0.5);
        n = normalize(along * lean.x + up * lean.y + n * lean.z);
    } else {
        // What glows is not baked: racks, lamps, eyes, a muzzle flash, blood.
        albedo = vec3<f32>(1.0);
        roughness = 0.5;
        metal = 0.0;
        if (m == 5u || m == 6u) {
            let q = abs(fract(uv) - 0.5);
            let frame = step(0.42, max(q.x, q.y));
            albedo = mix(vec3<f32>(0.06, 0.07, 0.08), vec3<f32>(0.75, 0.55, 0.20), frame);
            metal = 1.0;
            roughness = 0.32;
            let hue = select(vec3<f32>(0.2, 0.7, 1.0), vec3<f32>(1.0, 0.45, 0.1), m == 5u);
            glow = hue * step(0.5, fract(uv.y * 12.0)) * step(max(q.x * 1.2, q.y * 2.4), 0.36) * 1.6;
        } else if (m == 14u) {
            glow = vec3<f32>(6.0, 5.2, 4.0);
        } else if (m == 15u) {
            glow = vec3<f32>(2.4, 1.5, 0.15);
        } else if (m == 17u) {
            glow = vec3<f32>(30.0, 18.0, 5.0);
        } else if (m == 22u) {
            albedo = vec3<f32>(0.30, 0.004, 0.004);
            roughness = 0.18;
        }
    }

    // Corners gather less light.
    var shade = 1.0;
    let height = fixed(word(11));
    if (level) {
        if (a.y > 0.5) {
            let in_cell = fract(in.world.xz);
            let cx = i32(floor(in.world.x));
            let cz = i32(floor(in.world.z));
            if (cx > 0 && cx < 24 && cz >= 0 && cz < 24) {
                if (solid(cx - 1, cz)) { shade *= mix(0.45, 1.0, smoothstep(0.0, 0.30, in_cell.x)); }
                if (cx < 23 && solid(cx + 1, cz)) { shade *= mix(0.45, 1.0, smoothstep(0.0, 0.30, 1.0 - in_cell.x)); }
                if (cz > 0 && solid(cx, cz - 1)) { shade *= mix(0.45, 1.0, smoothstep(0.0, 0.30, in_cell.y)); }
                if (cz < 23 && solid(cx, cz + 1)) { shade *= mix(0.45, 1.0, smoothstep(0.0, 0.30, 1.0 - in_cell.y)); }
            }
        } else {
            shade *= mix(0.5, 1.0, smoothstep(0.0, 0.28, in.world.y)) * mix(0.55, 1.0, smoothstep(0.0, 0.28, height - in.world.y));
        }
        let bodies = word(9);
        for (var index = 0; index < bodies; index += 2) {
            let center = vec3<f32>(fixed(word(160 + 4 * index)), 0.0, fixed(word(162 + 4 * index)));
            let near_feet = length(vec3<f32>(in.world.x, in.world.y * 0.7, in.world.z) - center);
            shade *= mix(0.35, 1.0, smoothstep(0.05, 0.42, near_feet));
        }
    }

    let to_eye = normalize(eye - in.world);
    let base = mix(albedo, albedo * 0.35, metal);
    let f0 = mix(vec3<f32>(0.04), albedo, metal);
    let shininess = 2.0 / max(0.002, pow(roughness, 4.0)) - 2.0;
    var color = base * vec3<f32>(0.035, 0.040, 0.055) * shade + f0 * metal * vec3<f32>(0.012, 0.014, 0.018);
    let origin = in.world + face * 0.02;
    let quality = word(13);

    let count = word(8);
    for (var index = 0; index <= count; index++) {
        var at: vec3<f32>;
        var tint: vec3<f32>;
        let lamp = index < count;
        if (!lamp) {
            // The light on the weapon: a cone along the aim, and the flash of a shot.
            at = eye + vec3<f32>(0.0, -0.05, 0.0);
            let from_light = normalize(in.world - at);
            let cone = smoothstep(0.78, 0.97, dot(from_light, forward));
            tint = vec3<f32>(1.0, 0.95, 0.85) * 0.8 * cone + vec3<f32>(1.0, 0.7, 0.3) * 3.0 * f32(word(7));
        } else {
            at = vec3<f32>(fixed(word(16 + 4 * index)), fixed(word(17 + 4 * index)), fixed(word(18 + 4 * index)));
            let c = word(19 + 4 * index);
            tint = vec3<f32>(f32((c >> 16u) & 255), f32((c >> 8u) & 255), f32(c & 255)) / 255.0 * f32((c >> 24u) & 255) / 32.0;
            tint *= 0.9 + 0.1 * sin(f32(word(6)) * 0.21 + f32(index) * 2.4) * sin(f32(word(6)) * 0.057 + f32(index));
        }
        var to_light = at - in.world;
        var range = length(to_light);
        to_light = to_light / range;
        if (!lamp) { range = max(range, 0.45); }
        let falloff = 1.0 / (1.0 + 0.9 * range * range);
        let lambert = clamp(dot(n, to_light), 0.0, 1.0);
        if (falloff * lambert * max(tint.x, max(tint.y, tint.z)) < 0.003) { continue; }
        var lit = 1.0;
        if (lamp) {
            // A lamp is a short strip, so the edge of its shadow is soft. A
            // page of low quality casts one ray in place of four.
            if (quality == 0) {
                lit = clear_way(origin.xz, at.xz);
            } else {
                lit = 0.25 * (clear_way(origin.xz, at.xz + vec2<f32>(0.16, 0.05)) + clear_way(origin.xz, at.xz + vec2<f32>(-0.16, -0.05))
                    + clear_way(origin.xz, at.xz + vec2<f32>(0.05, -0.12)) + clear_way(origin.xz, at.xz + vec2<f32>(-0.05, 0.12)));
            }
            if (lit > 0.0) { lit *= body_shadow(origin, at); }
        }
        let halfway = normalize(to_light + to_eye);
        let highlight = pow(clamp(dot(n, halfway), 0.0, 1.0), shininess) * (shininess + 8.0) / 25.0;
        let fresnel = f0 + (1.0 - f0) * pow(1.0 - clamp(dot(halfway, to_eye), 0.0, 1.0), 5.0);
        color += (base * shade + fresnel * highlight) * tint * lambert * falloff * lit;
    }
    // Metal mirrors the room: dark below and the lamps' glow above.
    let mirrored = reflect(-to_eye, n);
    color += f0 * metal * (1.0 - roughness) * mix(vec3<f32>(0.03, 0.035, 0.045), vec3<f32>(0.75, 0.70, 0.62), smoothstep(-0.3, 0.9, mirrored.y))
        * (0.4 + 0.6 * shade);
    color += glow;
    let distance_to_eye = length(in.world - eye);
    color = mix(vec3<f32>(0.012, 0.016, 0.024), color, exp(-0.05 * distance_to_eye));
    return vec4<f32>(color, 1.0);
}

//!post
// The passes after the scene draw one triangle that covers the target.
struct Cover { @builtin(position) position: vec4<f32>, @location(0) uv: vec2<f32> }

@vertex fn cover_vertex(@builtin(vertex_index) id: u32) -> Cover {
    var out: Cover;
    let corner = vec2<f32>(f32((id << 1u) & 2u), f32(id & 2u));
    out.position = vec4<f32>(corner * 2.0 - 1.0, 0.0, 1.0);
    out.uv = vec2<f32>(corner.x, 1.0 - corner.y);
    return out;
}

@group(1) @binding(0) var first_picture: texture_2d<f32>;
@group(1) @binding(1) var second_picture: texture_2d<f32>;
@group(1) @binding(2) var smooth_sampler: sampler;

// Keep what is bright, at a quarter of the size.
@fragment fn bright_fragment(in: Cover) -> @location(0) vec4<f32> {
    let texel = 1.0 / vec2<f32>(textureDimensions(first_picture));
    var sum = vec3<f32>(0.0);
    sum += textureSampleLevel(first_picture, smooth_sampler, in.uv + vec2<f32>(-1.0, -1.0) * texel, 0.0).rgb;
    sum += textureSampleLevel(first_picture, smooth_sampler, in.uv + vec2<f32>(1.0, -1.0) * texel, 0.0).rgb;
    sum += textureSampleLevel(first_picture, smooth_sampler, in.uv + vec2<f32>(-1.0, 1.0) * texel, 0.0).rgb;
    sum += textureSampleLevel(first_picture, smooth_sampler, in.uv + vec2<f32>(1.0, 1.0) * texel, 0.0).rgb;
    sum *= 0.25;
    let level = max(sum.r, max(sum.g, sum.b));
    return vec4<f32>(sum * smoothstep(0.9, 2.2, level), 1.0);
}

fn blur(uv: vec2<f32>, stride: vec2<f32>) -> vec3<f32> {
    var sum = textureSampleLevel(first_picture, smooth_sampler, uv, 0.0).rgb * 0.227;
    sum += (textureSampleLevel(first_picture, smooth_sampler, uv + stride * 1.385, 0.0).rgb
        + textureSampleLevel(first_picture, smooth_sampler, uv - stride * 1.385, 0.0).rgb) * 0.316;
    sum += (textureSampleLevel(first_picture, smooth_sampler, uv + stride * 3.231, 0.0).rgb
        + textureSampleLevel(first_picture, smooth_sampler, uv - stride * 3.231, 0.0).rgb) * 0.070;
    return sum;
}

@fragment fn blur_across_fragment(in: Cover) -> @location(0) vec4<f32> {
    return vec4<f32>(blur(in.uv, vec2<f32>(1.6 / f32(textureDimensions(first_picture).x), 0.0)), 1.0);
}

@fragment fn blur_down_fragment(in: Cover) -> @location(0) vec4<f32> {
    return vec4<f32>(blur(in.uv, vec2<f32>(0.0, 1.6 / f32(textureDimensions(first_picture).y))), 1.0);
}

fn tone_map(x: vec3<f32>) -> vec3<f32> {
    return clamp((x * (2.51 * x + 0.03)) / (x * (2.43 * x + 0.59) + 0.14), vec3<f32>(0.0), vec3<f32>(1.0));
}

// Join the scene and its glow, and grade the picture for the display.
@fragment fn finish_fragment(in: Cover) -> @location(0) vec4<f32> {
    let from_center = in.uv - 0.5;
    let split = from_center * dot(from_center, from_center) * 0.012;
    var color = vec3<f32>(textureSampleLevel(first_picture, smooth_sampler, in.uv + split, 0.0).r,
        textureSampleLevel(first_picture, smooth_sampler, in.uv, 0.0).g,
        textureSampleLevel(first_picture, smooth_sampler, in.uv - split, 0.0).b);
    color += textureSampleLevel(second_picture, smooth_sampler, in.uv, 0.0).rgb * 0.55;
    let edge = dot(from_center, from_center);
    color *= 1.0 - 0.9 * edge;
    let wound = f32(word(10)) / 255.0;
    color = mix(color, vec3<f32>(0.35, 0.0, 0.0) * (0.6 + color.r), clamp(wound * (0.25 + 2.6 * edge), 0.0, 1.0));
    color *= 1.0 - f32(word(12)) / 255.0;
    color = tone_map(color * 2.6);
    color = pow(color, vec3<f32>(1.0 / 2.2));
    let luma = dot(color, vec3<f32>(0.299, 0.587, 0.114));
    color = mix(color * vec3<f32>(0.94, 0.99, 1.06), color * vec3<f32>(1.05, 1.0, 0.94), luma);
    let grain = fract(sin(dot(in.position.xy + f32(word(6)) * 7.0, vec2<f32>(12.9898, 78.233))) * 43758.5453);
    color += (grain - 0.5) * 0.02;
    return vec4<f32>(color, 1.0);
}
