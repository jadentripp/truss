// The page's side of a WebAssembly build of a Truss game. The module makes
// everything that the game shows and plays. This draws it with WebGPU,
// plays it, lays out the display over the scene, and reads the keyboard,
// the mouse, and the touch controls.

const KEY = { left: 1, right: 2, forward: 4, back: 8, fire: 16, strafeLeft: 32, strafeRight: 64, reload: 128, use: 256, next: 512 };
const CODES = {
  ArrowLeft: KEY.left, ArrowRight: KEY.right, ArrowUp: KEY.forward, ArrowDown: KEY.back, KeyW: KEY.forward, KeyS: KEY.back,
  KeyA: KEY.strafeLeft, KeyD: KEY.strafeRight, Space: KEY.fire, KeyF: KEY.fire, KeyR: KEY.reload, KeyE: KEY.use, KeyQ: KEY.next,
};
const PARTS = 512;
const PART_BYTES = 64;
const MATERIALS = 24;
const WIDE = 'rgba16float';

export async function run(options) {
  const status = (text) => { options.status.textContent = text; };
  if (!navigator.gpu) {
    status('This browser has no WebGPU. Try a current Safari on iOS 26 or later, or Chrome.');
    return;
  }
  const adapter = await navigator.gpu.requestAdapter({ powerPreference: 'high-performance' });
  if (!adapter) {
    status('WebGPU is present but gave no adapter on this device.');
    return;
  }
  const device = await adapter.requestDevice();
  device.addEventListener('uncapturederror', (event) => { status('GPU: ' + event.error.message); });
  const canvas = options.canvas;
  const context = canvas.getContext('webgpu');
  const display = navigator.gpu.getPreferredCanvasFormat();
  const phone = matchMedia('(pointer: coarse)').matches;
  // A phone draws fewer pixels and one shadow ray to a lamp.
  const quality = options.quality ?? (phone ? 0 : 1);
  const density = Math.min(devicePixelRatio || 1, 2) * (phone ? 0.6 : 0.8);
  const sized = () => {
    const width = Math.max(320, Math.floor(canvas.clientWidth * density / 4) * 4);
    const height = Math.max(240, Math.floor(canvas.clientHeight * density / 4) * 4);
    if (canvas.width !== width || canvas.height !== height) {
      canvas.width = width;
      canvas.height = height;
      return true;
    }
    return false;
  };
  sized();
  context.configure({ device, format: display, alphaMode: 'opaque' });

  status('Compiling shaders');
  const text = await (await fetch(options.shader)).text();
  const [, common, scenePart, postPart] = text.split(/\/\/!\w+\n/);
  const sceneModule = device.createShaderModule({ code: common + scenePart });
  const postModule = device.createShaderModule({ code: common + postPart });
  for (const module of [sceneModule, postModule]) {
    const info = await module.getCompilationInfo();
    const errors = info.messages.filter((message) => message.type === 'error');
    if (errors.length) {
      status('Shader: ' + errors[0].message + ' at line ' + errors[0].lineNum);
      return;
    }
  }
  const scenePipeline = (entry) => device.createRenderPipeline({
    layout: 'auto',
    vertex: { module: sceneModule, entryPoint: entry },
    fragment: { module: sceneModule, entryPoint: 'scene_fragment', targets: [{ format: WIDE }] },
    primitive: { topology: 'triangle-list', cullMode: 'none' },
    depthStencil: { format: 'depth32float', depthWriteEnabled: true, depthCompare: 'less' },
    multisample: { count: 4 },
  });
  const coverPipeline = (entry, format) => device.createRenderPipeline({
    layout: 'auto',
    vertex: { module: postModule, entryPoint: 'cover_vertex' },
    fragment: { module: postModule, entryPoint: entry, targets: [{ format }] },
    primitive: { topology: 'triangle-list' },
  });
  const pipelines = {
    level: scenePipeline('level_vertex'),
    parts: scenePipeline('part_vertex'),
    bright: coverPipeline('bright_fragment', WIDE),
    across: coverPipeline('blur_across_fragment', WIDE),
    down: coverPipeline('blur_down_fragment', WIDE),
    finish: coverPipeline('finish_fragment', display),
  };

  const sceneBuffer = device.createBuffer({ size: 1152, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST });
  const materials = device.createTexture({
    size: [256, 256, 2 * MATERIALS], mipLevelCount: 9, format: 'rgba8unorm',
    usage: GPUTextureUsage.TEXTURE_BINDING | GPUTextureUsage.COPY_DST,
  });
  const tiled = device.createSampler({
    addressModeU: 'repeat', addressModeV: 'repeat', magFilter: 'linear', minFilter: 'linear', mipmapFilter: 'linear', maxAnisotropy: 8,
  });
  const smooth = device.createSampler({ magFilter: 'linear', minFilter: 'linear' });
  let targets = null;
  const target = (width, height, format, samples) => device.createTexture({
    size: [width, height], format, sampleCount: samples,
    usage: GPUTextureUsage.RENDER_ATTACHMENT | (samples === 1 ? GPUTextureUsage.TEXTURE_BINDING : 0),
  });
  const makeTargets = () => {
    if (targets) for (const texture of Object.values(targets)) texture.destroy();
    const width = canvas.width, height = canvas.height;
    targets = {
      samples: target(width, height, WIDE, 4),
      depth: target(width, height, 'depth32float', 4),
      scene: target(width, height, WIDE, 1),
      glow: target(width / 4, height / 4, WIDE, 1),
      spare: target(width / 4, height / 4, WIDE, 1),
    };
  };
  makeTargets();

  // The module and its memory. The page's buffers lie above the module's stack.
  status('Loading the game');
  const handles = new Map();
  let nextHandle = 2;
  const keep = (object) => { handles.set(nextHandle, object); return BigInt(nextHandle++); };
  let memory = null;
  const bytesAt = (at, length) => new Uint8Array(memory.buffer, Number(at), Number(length));
  let encoder = null, pass = null, mapHandle = 0n, groups = null;
  const released = [];
  const sounds = { context: null };
  const hud = options.hud;
  const lines = [];
  const place = (element, at) => {
    const [left, bottom, width, height] = Array.from(new BigUint64Array(memory.buffer.slice(Number(at), Number(at) + 32))).map(Number);
    Object.assign(element.style, { left: left + 'px', bottom: bottom + 'px', width: width + 'px', height: height + 'px' });
  };
  const sceneGroup = (pipeline) => device.createBindGroup({
    layout: pipeline.getBindGroupLayout(0),
    entries: [
      { binding: 0, resource: { buffer: sceneBuffer } },
      { binding: 1, resource: { buffer: handles.get(Number(mapHandle)) } },
      { binding: 2, resource: materials.createView({ dimension: '2d-array' }) },
      { binding: 3, resource: tiled },
    ],
  });
  const host = {
    web_canvas_width: () => BigInt(canvas.width),
    web_canvas_height: () => BigInt(canvas.height),
    web_gpu_buffer: (at, length) => {
      const size = Math.max(64, Math.ceil(Number(length) / 4) * 4);
      const buffer = device.createBuffer({ size, usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST });
      device.queue.writeBuffer(buffer, 0, bytesAt(at, length).slice());
      return keep(buffer);
    },
    web_gpu_release: (handle) => {
      // A buffer that this frame draws lives until the frame is submitted.
      const buffer = handles.get(Number(handle));
      if (buffer) {
        handles.delete(Number(handle));
        if (encoder) released.push(buffer); else buffer.destroy();
      }
    },
    web_gpu_material: (slice, level, at, length) => {
      const size = 256 >> Number(level);
      device.queue.writeTexture({ texture: materials, mipLevel: Number(level), origin: [0, 0, Number(slice)] },
        bytesAt(at, length).slice(), { bytesPerRow: 4 * size }, [size, size, 1]);
    },
    web_gpu_frame: (at, length, map) => {
      const scene = bytesAt(at, length).slice();
      const words = new Int32Array(scene.buffer);
      // The view's shape, and how much the page can afford.
      words[5] = Math.round(65536 * canvas.width / canvas.height);
      words[13] = quality;
      device.queue.writeBuffer(sceneBuffer, 0, scene);
      if (map !== mapHandle || !groups) {
        mapHandle = map;
        groups = { level: sceneGroup(pipelines.level), parts: sceneGroup(pipelines.parts) };
      }
      encoder = device.createCommandEncoder();
      pass = encoder.beginRenderPass({
        colorAttachments: [{
          view: targets.samples.createView(), resolveTarget: targets.scene.createView(),
          loadOp: 'clear', storeOp: 'discard', clearValue: [0, 0, 0, 1],
        }],
        depthStencilAttachment: { view: targets.depth.createView(), depthLoadOp: 'clear', depthStoreOp: 'discard', depthClearValue: 1 },
      });
      return 1n;
    },
    web_gpu_draw: (vertices, count) => {
      pass.setPipeline(pipelines.level);
      pass.setBindGroup(0, groups.level);
      pass.setBindGroup(1, device.createBindGroup({
        layout: pipelines.level.getBindGroupLayout(1),
        entries: [{ binding: 0, resource: { buffer: handles.get(Number(vertices)) } }],
      }));
      pass.draw(Number(count));
    },
    web_gpu_parts: (shapes, parts, at, length) => {
      const table = new BigUint64Array(memory.buffer.slice(Number(at), Number(at) + Number(length)));
      pass.setPipeline(pipelines.parts);
      pass.setBindGroup(0, groups.parts);
      for (let shape = 0; shape < 8; shape++) {
        const first = Number(table[3 * shape]), count = Number(table[3 * shape + 1]), instances = Number(table[3 * shape + 2]);
        if (count === 0 || instances === 0) continue;
        pass.setBindGroup(1, device.createBindGroup({
          layout: pipelines.parts.getBindGroupLayout(1),
          entries: [
            { binding: 0, resource: { buffer: handles.get(Number(shapes)) } },
            { binding: 1, resource: { buffer: handles.get(Number(parts)), offset: shape * PARTS * PART_BYTES, size: instances * PART_BYTES } },
          ],
        }));
        pass.draw(count, instances, first, 0);
      }
    },
    web_gpu_end: () => {
      pass.end();
      const cover = (pipeline, to, first, second) => {
        const entries = [{ binding: 0, resource: first.createView() }, { binding: 2, resource: smooth }];
        if (second) entries.push({ binding: 1, resource: second.createView() });
        const after = encoder.beginRenderPass({ colorAttachments: [{ view: to, loadOp: 'clear', storeOp: 'store' }] });
        after.setPipeline(pipeline);
        // Only the last pass reads the scene, and the others bind nothing there.
        after.setBindGroup(0, device.createBindGroup({
          layout: pipeline.getBindGroupLayout(0), entries: second ? [{ binding: 0, resource: { buffer: sceneBuffer } }] : [],
        }));
        after.setBindGroup(1, device.createBindGroup({ layout: pipeline.getBindGroupLayout(1), entries }));
        after.draw(3);
        after.end();
      };
      cover(pipelines.bright, targets.glow.createView(), targets.scene);
      cover(pipelines.across, targets.spare.createView(), targets.glow);
      cover(pipelines.down, targets.glow.createView(), targets.spare);
      cover(pipelines.across, targets.spare.createView(), targets.glow);
      cover(pipelines.down, targets.glow.createView(), targets.spare);
      cover(pipelines.finish, context.getCurrentTexture().createView(), targets.scene, targets.glow);
      device.queue.submit([encoder.finish()]);
      encoder = null;
      for (const buffer of released.splice(0)) buffer.destroy();
    },
    web_hud_label: (at, length, size, color, alignment) => {
      const line = document.createElement('div');
      line.className = 'line';
      place(line, at);
      Object.assign(line.style, {
        fontSize: Number(size) * (options.textScale ?? 1) + 'px', lineHeight: Number(size) * 1.15 + 'px',
        color: '#' + Number(color).toString(16).padStart(6, '0'), textAlign: ['left', 'center', 'right'][Number(alignment)],
      });
      hud.appendChild(line);
      lines.push(line);
      return keep(line);
    },
    web_hud_bar: (at, length, color, opacity) => {
      const bar = document.createElement('div');
      bar.className = 'bar';
      place(bar, at);
      bar.style.background = '#' + Number(color).toString(16).padStart(6, '0');
      bar.style.opacity = Number(opacity) / 255;
      hud.appendChild(bar);
      return keep(bar);
    },
    web_hud_text: (handle, at, length) => {
      const line = handles.get(Number(handle));
      const decoded = new TextDecoder().decode(bytesAt(at, length));
      const value = options.wording ? options.wording(decoded) : decoded;
      if (line && line.textContent !== value) line.textContent = value;
    },
    web_sound: (at, length) => {
      // A wave of sixteen-bit samples after a header of 44 bytes.
      const wave = bytesAt(at, length).slice();
      return keep({ samples: new Int16Array(wave.buffer, 44, (wave.length - 44) >> 1), buffer: null });
    },
    web_sound_play: (handle) => {
      const sound = handles.get(Number(handle));
      if (!sound || !sounds.context || sounds.context.state !== 'running') return;
      if (!sound.buffer) {
        sound.buffer = sounds.context.createBuffer(1, sound.samples.length, 22050);
        const channel = sound.buffer.getChannelData(0);
        for (let index = 0; index < channel.length; index++) channel[index] = sound.samples[index] / 32768;
      }
      const source = sounds.context.createBufferSource();
      source.buffer = sound.buffer;
      source.connect(sounds.context.destination);
      source.start();
    },
    web_log: (at, length) => console.log(new TextDecoder().decode(bytesAt(at, length))),
  };
  const { instance } = await WebAssembly.instantiateStreaming(fetch(options.module), { truss: host });
  memory = instance.exports.memory;
  const base = 49 * 1024 * 1024;
  const layout = options.buffers;
  const addresses = { words: base, handles: base + 8 * layout.words, bytes: base + 8 * (layout.words + layout.handles) };
  addresses.sines = Math.ceil((addresses.bytes + layout.bytes) / 8) * 8;
  const state = [addresses.words, layout.words, addresses.handles, layout.handles, addresses.bytes, layout.bytes, addresses.sines, layout.sines].map(BigInt);

  status('Making the materials, the models, and the sounds');
  await new Promise((resolve) => setTimeout(resolve, 30));
  if (instance.exports[options.start](...state) !== 1n) {
    status('The game could not start its renderer.');
    return;
  }
  status('');
  options.ready();

  // Input: keys that are down, keys that went down, the aim's motion, and a stick.
  const input = { keys: 0, pressed: 0, turn: 0, tilt: 0, forward: 0, strafe: 0 };
  const press = (bit) => { if (!(input.keys & bit)) input.pressed |= bit; input.keys |= bit; };
  const release = (bit) => { input.keys &= ~bit; };
  const wake = () => {
    if (!sounds.context) sounds.context = new (window.AudioContext || window.webkitAudioContext)();
    if (sounds.context.state !== 'running') sounds.context.resume();
  };
  addEventListener('keydown', (event) => { wake(); const bit = CODES[event.code]; if (bit) { press(bit); event.preventDefault(); } });
  addEventListener('keyup', (event) => { const bit = CODES[event.code]; if (bit) release(bit); });
  canvas.addEventListener('mousedown', () => { wake(); if (!phone) canvas.requestPointerLock?.(); press(KEY.fire); });
  addEventListener('mouseup', () => release(KEY.fire));
  addEventListener('mousemove', (event) => {
    if (document.pointerLockElement === canvas) {
      input.turn += event.movementX;
      input.tilt += event.movementY;
    }
  });
  options.controls({ input, press, release, wake, KEY });

  const words = () => new BigInt64Array(memory.buffer, addresses.words, 8);
  let frames = 0;
  const frame = () => {
    frames++;
    if (options.demo) {
      // The page plays by itself, to show that it runs: start, walk, turn, fire.
      if (frames === 40 || frames % 12 === 0) input.pressed |= KEY.fire;
      input.turn += 3;
      input.forward = frames > 60 ? 0.6 : 0;
    }
    if (sized()) makeTargets();
    const slots = words();
    slots[0] = BigInt(input.keys);
    slots[1] = BigInt(input.pressed);
    slots[2] = BigInt(Math.round(input.turn * 65536));
    slots[3] = BigInt(Math.round(input.tilt * 65536));
    slots[4] = BigInt(Math.round(input.forward * 65536));
    slots[5] = BigInt(Math.round(input.strafe * 65536));
    input.pressed = 0;
    input.turn = 0;
    input.tilt = 0;
    try {
      options.stage(Number(instance.exports[options.frame](...state)));
    } catch (error) {
      status('The game stopped: ' + error.message);
      return;
    }
    requestAnimationFrame(frame);
  };
  requestAnimationFrame(frame);
}
