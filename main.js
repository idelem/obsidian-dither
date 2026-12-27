'use strict';
const {
  Plugin, Modal, Setting, Notice, TFile, MarkdownView,
  FuzzySuggestModal, normalizePath,
} = require('obsidian');

/* ───────────────────────── constants ───────────────────────── */

const IMAGE_EXT = ['png', 'jpg', 'jpeg', 'webp', 'gif', 'bmp'];
const MIME = {
  png: 'image/png', jpg: 'image/jpeg', jpeg: 'image/jpeg',
  webp: 'image/webp', gif: 'image/gif', bmp: 'image/bmp',
};
const fmtSize = (n) => (n < 1024 ? n + ' B' : n < 1048576 ? (n / 1024).toFixed(1) + ' KB' : (n / 1048576).toFixed(2) + ' MB');
const isImage = (f) => f instanceof TFile && IMAGE_EXT.includes(f.extension.toLowerCase());

const PRESETS = {
  bw:    { label: '黑白（1-bit）',            hex: '#000000 #ffffff' },
  gray4: { label: '4 级灰阶',                 hex: '#000000 #555555 #aaaaaa #ffffff' },
  c8:    { label: '8 色（RGB 立方体顶点）',   hex: '#000000 #ff0000 #00ff00 #0000ff #ffff00 #00ffff #ff00ff #ffffff' },
  ega16: { label: '16 色（EGA / VGA）',       hex: '#000000 #0000aa #00aa00 #00aaaa #aa0000 #aa00aa #aa5500 #aaaaaa #555555 #5555ff #55ff55 #55ffff #ff5555 #ff55ff #ffff55 #ffffff' },
  pico8: { label: '16 色（PICO-8）',          hex: '#000000 #1d2b53 #7e2553 #008751 #ab5236 #5f574f #c2c3c7 #fff1e8 #ff004d #ffa300 #ffec27 #00e436 #29adff #83769c #ff77a8 #ffccaa' },
  custom: { label: '自定义', hex: '' },
};

const DEFAULTS = {
  preset: 'c8',
  custom: '#1a1a1a #f2ead3',
  algo: 'fs',
  space: 'rgblab',
  serpentine: true,
  pixel: 2,
  maxWidth: 800,
  brightness: 0,
  contrast: 0,
};

const KERNELS = {
  // [dx, dy, weight]
  fs: { div: 16, taps: [[1, 0, 7], [-1, 1, 3], [0, 1, 5], [1, 1, 1]] },
  atkinson: { div: 8, taps: [[1, 0, 1], [2, 0, 1], [-1, 1, 1], [0, 1, 1], [1, 1, 1], [0, 2, 1]] },
};

/* ───────────────────────── color helpers ───────────────────────── */

function parsePalette(text) {
  const out = [];
  for (const tok of String(text).split(/[\s,;]+/)) {
    const m = /^#?([0-9a-f]{3}|[0-9a-f]{6})$/i.exec(tok);
    if (!m) continue;
    let h = m[1];
    if (h.length === 3) h = h.split('').map((c) => c + c).join('');
    out.push([parseInt(h.slice(0, 2), 16), parseInt(h.slice(2, 4), 16), parseInt(h.slice(4, 6), 16)]);
  }
  return out.slice(0, 256);
}

const LIN = new Float32Array(256);
for (let i = 0; i < 256; i++) {
  const c = i / 255;
  LIN[i] = c <= 0.04045 ? c / 12.92 : Math.pow((c + 0.055) / 1.055, 2.4);
}
const labF = (t) => (t > 0.008856 ? Math.cbrt(t) : 7.787 * t + 16 / 116);

// sRGB (0..255, may be float) -> CIELAB (D65), written into out[0..2]
function rgbToLab(r, g, b, out) {
  r = r < 0 ? 0 : r > 255 ? 255 : r;
  g = g < 0 ? 0 : g > 255 ? 255 : g;
  b = b < 0 ? 0 : b > 255 ? 255 : b;
  const lr = LIN[(r + 0.5) | 0], lg = LIN[(g + 0.5) | 0], lb = LIN[(b + 0.5) | 0];
  const x = (0.4124564 * lr + 0.3575761 * lg + 0.1804375 * lb) / 0.95047;
  const y = 0.2126729 * lr + 0.7151522 * lg + 0.0721750 * lb;
  const z = (0.0193339 * lr + 0.1191920 * lg + 0.9503041 * lb) / 1.08883;
  const fx = labF(x), fy = labF(y), fz = labF(z);
  out[0] = 116 * fy - 16;
  out[1] = 500 * (fx - fy);
  out[2] = 200 * (fy - fz);
}

function bayer(n) {
  let m = [0], size = 1;
  while (size < n) {
    const s2 = size * 2, nm = new Array(s2 * s2);
    for (let y = 0; y < size; y++) {
      for (let x = 0; x < size; x++) {
        const v = m[y * size + x] * 4;
        nm[y * s2 + x] = v;
        nm[y * s2 + x + size] = v + 2;
        nm[(y + size) * s2 + x] = v + 3;
        nm[(y + size) * s2 + x + size] = v + 1;
      }
    }
    m = nm; size = s2;
  }
  return m;
}

/* ───────────────────────── dithering core ─────────────────────────
 * src: RGBA Uint8ClampedArray (w*h*4). Returns a new RGBA array whose
 * opaque pixels are all colors from o.palette.
 *
 * o.space:
 *   'rgblab' – error diffused in RGB, nearest color found in CIELAB
 *   'lab'    – error diffused in CIELAB, nearest in CIELAB (as in the article)
 *   'rgb'    – error diffused in RGB, nearest by weighted RGB (fastest)
 */
function ditherImage(src, w, h, o) {
  const pal = o.palette, n = pal.length;
  const ordered = o.algo === 'bayer4' || o.algo === 'bayer8';
  const labSpace = o.space === 'lab' && !ordered;
  const labMetric = o.space !== 'rgb';
  const [wr, wg, wb] = labMetric ? [1, 1, 1] : [0.30, 0.59, 0.11];

  const palS = new Float64Array(n * 3); // palette in diffusion space
  const palM = new Float64Array(n * 3); // palette in matching space
  const tmp = new Float64Array(3);
  for (let k = 0; k < n; k++) {
    const [r, g, b] = pal[k];
    rgbToLab(r, g, b, tmp);
    const lab = [tmp[0], tmp[1], tmp[2]], rgb = [r, g, b];
    const s = labSpace ? lab : rgb, m = labMetric ? lab : rgb;
    for (let c = 0; c < 3; c++) { palS[k * 3 + c] = s[c]; palM[k * 3 + c] = m[c]; }
  }

  // working buffer (brightness / contrast applied here)
  const buf = new Float32Array(w * h * 3);
  const bc = o.brightness * 2.55, cf = 1 + o.contrast / 100;
  for (let i = 0; i < w * h; i++) {
    let r = (src[i * 4] - 128) * cf + 128 + bc;
    let g = (src[i * 4 + 1] - 128) * cf + 128 + bc;
    let b = (src[i * 4 + 2] - 128) * cf + 128 + bc;
    r = r < 0 ? 0 : r > 255 ? 255 : r;
    g = g < 0 ? 0 : g > 255 ? 255 : g;
    b = b < 0 ? 0 : b > 255 ? 255 : b;
    if (labSpace) {
      rgbToLab(r, g, b, tmp);
      buf[i * 3] = tmp[0]; buf[i * 3 + 1] = tmp[1]; buf[i * 3 + 2] = tmp[2];
    } else {
      buf[i * 3] = r; buf[i * 3 + 1] = g; buf[i * 3 + 2] = b;
    }
  }

  const out = new Uint8ClampedArray(w * h * 4);
  const kernel = KERNELS[o.algo] || null;
  const bn = o.algo === 'bayer4' ? 4 : o.algo === 'bayer8' ? 8 : 0;
  const bm = ordered ? bayer(bn) : null;
  const spread = n <= 8 ? 255 : n <= 16 ? 170 : 128;
  const mm = new Float64Array(3);

  for (let y = 0; y < h; y++) {
    const rev = !!kernel && o.serpentine && (y & 1) === 1;
    for (let xi = 0; xi < w; xi++) {
      const x = rev ? w - 1 - xi : xi;
      const i = y * w + x;
      if (src[i * 4 + 3] < 128) continue; // transparent stays transparent
      const j = i * 3;
      let p0 = buf[j], p1 = buf[j + 1], p2 = buf[j + 2];

      if (!labSpace) {
        if (ordered) {
          const t = (bm[(y % bn) * bn + (x % bn)] + 0.5) / (bn * bn) - 0.5;
          p0 += t * spread; p1 += t * spread; p2 += t * spread;
        }
        p0 = p0 < 0 ? 0 : p0 > 255 ? 255 : p0;
        p1 = p1 < 0 ? 0 : p1 > 255 ? 255 : p1;
        p2 = p2 < 0 ? 0 : p2 > 255 ? 255 : p2;
      }

      let m0 = p0, m1 = p1, m2 = p2;
      if (labMetric && !labSpace) {
        rgbToLab(p0, p1, p2, mm);
        m0 = mm[0]; m1 = mm[1]; m2 = mm[2];
      }

      let best = 0, bd = Infinity;
      for (let k = 0; k < n; k++) {
        const d0 = m0 - palM[k * 3], d1 = m1 - palM[k * 3 + 1], d2 = m2 - palM[k * 3 + 2];
        const d = wr * d0 * d0 + wg * d1 * d1 + wb * d2 * d2;
        if (d < bd) { bd = d; best = k; }
      }

      const c = pal[best];
      out[i * 4] = c[0]; out[i * 4 + 1] = c[1]; out[i * 4 + 2] = c[2]; out[i * 4 + 3] = 255;

      if (kernel) {
        const e0 = p0 - palS[best * 3], e1 = p1 - palS[best * 3 + 1], e2 = p2 - palS[best * 3 + 2];
        const taps = kernel.taps, div = kernel.div;
        for (let t = 0; t < taps.length; t++) {
          const nx = rev ? x - taps[t][0] : x + taps[t][0];
          const ny = y + taps[t][1];
          if (nx < 0 || nx >= w || ny >= h) continue;
          const f = taps[t][2] / div, q = (ny * w + nx) * 3;
          buf[q] += e0 * f; buf[q + 1] += e1 * f; buf[q + 2] += e2 * f;
        }
      }
    }
  }
  return out;
}

/* ───────────────────────── UI ───────────────────────── */

class DitherModal extends Modal {
  constructor(app, plugin, file, ctx) {
    super(app);
    this.plugin = plugin;
    this.file = file;
    this.ctx = ctx || null; // { editor, sourcePath, from?, to? }
    this.opts = plugin.settings;
    this.showOriginal = false;
    this.timer = null;
    this.armTimer = null;
    this.token = 0;
    this.origSize = file.stat ? file.stat.size : 0;
    this.blobPromise = Promise.resolve(null);
  }

  async onOpen() {
    const { contentEl } = this;
    this.modalEl.addClass('dither-modal');
    contentEl.createEl('h3', { text: 'Dither：' + this.file.name });

    try {
      const data = await this.app.vault.readBinary(this.file);
      const blob = new Blob([data], { type: MIME[this.file.extension.toLowerCase()] });
      this.bitmap = await createImageBitmap(blob);
      this.origSize = data.byteLength;
    } catch (e) {
      console.error(e);
      new Notice('无法读取这张图片');
      this.close();
      return;
    }

    const wrap = contentEl.createDiv('dither-preview');
    this.canvas = wrap.createEl('canvas');
    const infoBox = contentEl.createDiv('dither-info');
    this.info = infoBox.createDiv();
    this.sizeInfo = infoBox.createDiv();

    const o = this.opts;
    const again = () => this.schedule();

    new Setting(contentEl).setName('调色板').addDropdown((d) => {
      for (const [k, v] of Object.entries(PRESETS)) d.addOption(k, v.label);
      d.setValue(o.preset).onChange((v) => { o.preset = v; again(); });
    });
    new Setting(contentEl)
      .setName('自定义颜色')
      .setDesc('仅在调色板选「自定义」时使用；用空格或逗号分隔的 #rrggbb，2–256 色')
      .addText((t) => t.setValue(o.custom).onChange((v) => { o.custom = v; again(); }));
    new Setting(contentEl).setName('算法').addDropdown((d) => {
      d.addOption('fs', 'Floyd–Steinberg');
      d.addOption('atkinson', 'Atkinson（对比更高，适合黑白）');
      d.addOption('bayer4', '有序 Bayer 4×4');
      d.addOption('bayer8', '有序 Bayer 8×8');
      d.addOption('none', '不抖动（只映射到调色板）');
      d.setValue(o.algo).onChange((v) => { o.algo = v; again(); });
    });
    new Setting(contentEl)
      .setName('扩散 / 匹配空间')
      .setDesc('只影响误差扩散类算法')
      .addDropdown((d) => {
        d.addOption('rgblab', 'RGB 扩散 + Lab 匹配（推荐）');
        d.addOption('lab', 'Lab 扩散 + Lab 匹配（文章原做法）');
        d.addOption('rgb', 'RGB 扩散 + 加权 RGB 匹配（最快）');
        d.setValue(o.space).onChange((v) => { o.space = v; again(); });
      });
    new Setting(contentEl).setName('蛇形扫描').setDesc('逐行反向扫描，减少斜向纹理')
      .addToggle((t) => t.setValue(o.serpentine).onChange((v) => { o.serpentine = v; again(); }));
    this.addNumber('像素大小', '先缩小再放大回来（最近邻），数字越大颗粒越粗', 'pixel', 1, 8, 1, 32);
    this.addNumber('最大宽度', '超过则先缩小；0 = 保持原尺寸。输入框可填超出滑块范围的值', 'maxWidth', 0, 2048, 32, 16384);
    this.addNumber('亮度', '', 'brightness', -100, 100, 1);
    this.addNumber('对比度', '', 'contrast', -100, 100, 1);

    const row = new Setting(contentEl);
    row.addButton((b) => b.setButtonText('对比原图').onClick(() => {
      this.showOriginal = !this.showOriginal;
      b.setButtonText(this.showOriginal ? '显示结果' : '对比原图');
      this.paint();
    }));
    row.addButton((b) => b.setButtonText('保存为新文件').setCta().onClick(() => this.save(false)));
    let armed = false;
    row.addButton((b) => b.setButtonText('覆盖原图').setWarning().onClick(() => {
      if (!armed) {
        armed = true;
        b.setButtonText('再点一次确认覆盖');
        this.armTimer = setTimeout(() => { armed = false; b.setButtonText('覆盖原图'); }, 3000);
        return;
      }
      clearTimeout(this.armTimer);
      this.overwrite();
    }));
    if (this.ctx && this.ctx.editor) {
      row.addButton((b) => b.setButtonText(this.ctx.from ? '保存并替换链接' : '保存并插入').onClick(() => this.save(true)));
    }

    this.render();
  }

  onClose() {
    clearTimeout(this.timer);
    clearTimeout(this.armTimer);
    this.plugin.saveSettings();
    this.contentEl.empty();
  }

  schedule() {
    clearTimeout(this.timer);
    this.timer = setTimeout(() => { this.timer = null; this.render(); }, 120);
  }

  addNumber(name, desc, key, min, max, step, hardMax) {
    const o = this.opts;
    hardMax = hardMax === undefined ? max : hardMax;
    const s = new Setting(this.contentEl).setName(name);
    if (desc) s.setDesc(desc);
    let slider, text;
    s.addSlider((sl) => {
      slider = sl;
      sl.setLimits(min, max, step).setValue(Math.min(o[key], max)).setDynamicTooltip()
        .onChange((v) => { o[key] = v; text.setValue(String(v)); this.schedule(); });
    });
    s.addText((t) => {
      text = t;
      t.setValue(String(o[key]));
      t.inputEl.type = 'number';
      t.inputEl.addClass('dither-num');
      t.inputEl.addEventListener('blur', () => t.setValue(String(o[key])));
      t.onChange((v) => {
        const n = Math.round(Number(v));
        if (String(v).trim() === '' || !Number.isFinite(n) || n < min || n > hardMax) return;
        o[key] = n;
        slider.setValue(Math.min(n, max));
        this.schedule();
      });
    });
  }

  async getPngData() {
    if (this.timer) { clearTimeout(this.timer); this.timer = null; this.render(); }
    const blob = await this.blobPromise;
    return blob ? blob.arrayBuffer() : null;
  }

  showSize(sz) {
    const d = this.origSize ? ((sz - this.origSize) / this.origSize) * 100 : 0;
    this.sizeInfo.setText(
      `体积：原图 ${fmtSize(this.origSize)} → 结果（PNG）${fmtSize(sz)}（${d >= 0 ? '+' : '−'}${Math.abs(d).toFixed(0)}%）`
    );
  }

  getPalette() {
    const o = this.opts;
    const pal = parsePalette(o.preset === 'custom' ? o.custom : PRESETS[o.preset].hex);
    return pal;
  }

  render() {
    const o = this.opts;
    const palette = this.getPalette();
    if (palette.length < 2) {
      this.info.setText('调色板至少需要 2 个有效颜色');
      this.sizeInfo.setText('');
      this.blobPromise = Promise.resolve(null);
      return;
    }
    const t0 = performance.now();
    const bw = this.bitmap.width, bh = this.bitmap.height;
    let W0 = bw, H0 = bh;
    if (o.maxWidth > 0 && bw > o.maxWidth) {
      W0 = o.maxWidth;
      H0 = Math.round((bh * o.maxWidth) / bw);
    }
    const p = Math.max(1, o.pixel | 0);
    const w = Math.max(1, Math.round(W0 / p)), h = Math.max(1, Math.round(H0 / p));

    const small = document.createElement('canvas');
    small.width = w; small.height = h;
    const sctx = small.getContext('2d', { willReadFrequently: true });
    sctx.imageSmoothingEnabled = true;
    sctx.imageSmoothingQuality = 'high';
    sctx.drawImage(this.bitmap, 0, 0, w, h);
    const img = sctx.getImageData(0, 0, w, h);

    const res = ditherImage(img.data, w, h, Object.assign({}, o, { palette }));
    sctx.putImageData(new ImageData(res, w, h), 0, 0);

    const big = document.createElement('canvas');
    big.width = w * p; big.height = h * p;
    const bctx = big.getContext('2d');
    bctx.imageSmoothingEnabled = false;
    bctx.drawImage(small, 0, 0, w * p, h * p);

    this.result = big;
    this.paint();
    this.info.setText(
      `输出 ${w * p}×${h * p}px · 工作分辨率 ${w}×${h} · ${palette.length} 色 · ${Math.round(performance.now() - t0)} ms`
    );
    const token = ++this.token;
    this.sizeInfo.setText(`体积：原图 ${fmtSize(this.origSize)} → 计算中…`);
    this.blobPromise = new Promise((res) => big.toBlob((b) => {
      if (b && token === this.token) this.showSize(b.size);
      res(b);
    }, 'image/png'));
  }

  paint() {
    if (!this.result) return;
    const c = this.canvas;
    c.width = this.result.width; c.height = this.result.height;
    const ctx = c.getContext('2d');
    ctx.clearRect(0, 0, c.width, c.height);
    if (this.showOriginal) {
      ctx.imageSmoothingEnabled = true;
      ctx.drawImage(this.bitmap, 0, 0, c.width, c.height);
    } else {
      ctx.imageSmoothingEnabled = false;
      ctx.drawImage(this.result, 0, 0);
    }
  }

  async save(insert) {
    const data = await this.getPngData();
    if (!data) { new Notice('导出失败'); return; }

    const dir = this.file.parent && this.file.parent.path !== '/' ? this.file.parent.path + '/' : '';
    let path, n = 1;
    do {
      path = normalizePath(`${dir}${this.file.basename}-dither${n > 1 ? '-' + n : ''}.png`);
      n++;
    } while (this.app.vault.getAbstractFileByPath(path));

    const f = await this.app.vault.createBinary(path, data);
    new Notice('已保存：' + f.path);

    if (insert && this.ctx && this.ctx.editor) {
      let link = this.app.fileManager.generateMarkdownLink(f, this.ctx.sourcePath || '');
      if (!link.startsWith('!')) link = '!' + link;
      const ed = this.ctx.editor;
      if (this.ctx.from) ed.replaceRange(link, this.ctx.from, this.ctx.to);
      else ed.replaceRange(link, ed.getCursor());
    }
    this.close();
  }

  async overwrite() {
    const data = await this.getPngData();
    if (!data) { new Notice('导出失败'); return; }
    const f = this.file;
    let renamed = false;
    try {
      if (f.extension.toLowerCase() !== 'png') {
        const dir = f.parent && f.parent.path !== '/' ? f.parent.path + '/' : '';
        const newPath = normalizePath(`${dir}${f.basename}.png`);
        if (this.app.vault.getAbstractFileByPath(newPath)) {
          new Notice(`已存在 ${newPath}，无法改成 png 后覆盖`);
          return;
        }
        await this.app.fileManager.renameFile(f, newPath); // updates links if the vault setting is on
        renamed = true;
      }
      await this.app.vault.modifyBinary(f, data);
    } catch (e) {
      console.error(e);
      new Notice('覆盖失败，详见控制台');
      return;
    }
    this.plugin.refreshImages(f);
    new Notice(renamed ? `已覆盖，扩展名改为 .png：${f.path}` : `已覆盖原图：${f.path}`);
    this.close();
  }
}

class ImagePicker extends FuzzySuggestModal {
  constructor(app, onChoose) {
    super(app);
    this.onChoose = onChoose;
    this.setPlaceholder('选择要 dither 的图片…');
  }
  getItems() { return this.app.vault.getFiles().filter(isImage); }
  getItemText(f) { return f.path; }
  onChooseItem(f) { this.onChoose(f); }
}

function findEmbedAtCursor(app, editor, sourcePath) {
  const cur = editor.getCursor();
  const line = editor.getLine(cur.line);
  const re = /!\[\[([^\]|#]+)[^\]]*\]\]|!\[[^\]]*\]\(([^)\s]+)[^)]*\)/g;
  let m;
  while ((m = re.exec(line))) {
    const s = m.index, e = s + m[0].length;
    if (cur.ch >= s && cur.ch <= e) {
      let lp = m[1] || m[2];
      try { lp = decodeURIComponent(lp); } catch (_) { /* keep raw */ }
      const f = app.metadataCache.getFirstLinkpathDest(lp, sourcePath);
      if (isImage(f)) return { file: f, from: { line: cur.line, ch: s }, to: { line: cur.line, ch: e } };
    }
  }
  return null;
}

/* ───────────────────────── plugin ───────────────────────── */

class ImageDitherPlugin extends Plugin {
  async onload() {
    this.settings = Object.assign({}, DEFAULTS, await this.loadData());

    this.addCommand({
      id: 'dither-image',
      name: 'Dither image…',
      callback: () => this.runCommand(),
    });

    this.registerEvent(this.app.workspace.on('file-menu', (menu, file) => {
      if (isImage(file)) {
        menu.addItem((item) => item.setTitle('Dither image…').setIcon('image')
          .onClick(() => this.open(file, null)));
      }
    }));
  }

  saveSettings() { return this.saveData(this.settings); }

  // Obsidian does not re-render already-open embeds when an image file changes.
  // 1) re-point every <img> showing this file at a cache-busted URL (matched by URL,
  //    and by the .internal-embed link text); 2) if nothing was found, rebuild the
  //    views of notes that link to the file. Reports what it did in a Notice.
  refreshImages(file) {
    const ws = this.app.workspace;
    const same = (a, b) => {
      try { return decodeURIComponent(a) === decodeURIComponent(b); } catch (_) { return a === b; }
    };
    const collect = () => {
      const leaves = [];
      ws.iterateAllLeaves((leaf) => leaves.push(leaf));
      return leaves;
    };
    const patch = () => {
      const base = this.app.vault.getResourcePath(file).split('?')[0];
      const bust = base + '?' + Date.now();
      const touched = new Set();
      const touch = (img) => {
        if (touched.has(img)) return;
        touched.add(img);
        img.setAttribute('src', bust);
      };
      const leaves = collect();
      const docs = new Set([document]);
      for (const leaf of leaves) {
        const d = leaf.view && leaf.view.containerEl && leaf.view.containerEl.ownerDocument;
        if (d) docs.add(d);
      }
      docs.forEach((d) => d.querySelectorAll('img').forEach((img) => {
        const raw = (img.getAttribute('src') || '').split('?')[0];
        if (raw && same(raw, base)) touch(img);
      }));
      for (const leaf of leaves) {
        const v = leaf.view;
        if (!v || !v.containerEl) continue;
        const from = v.file ? v.file.path : '';
        v.containerEl.querySelectorAll('.internal-embed[src]').forEach((el) => {
          const lp = (el.getAttribute('src') || '').split('#')[0].split('|')[0];
          if (!lp) return;
          const dest = this.app.metadataCache.getFirstLinkpathDest(lp, from);
          if (dest && dest.path === file.path) el.querySelectorAll('img').forEach(touch);
        });
      }
      return touched.size;
    };

    const n = patch();
    if (n > 0) {
      new Notice(`已刷新 ${n} 处图片显示`);
    } else {
      // Nothing matched: rebuild the views of notes that link to this file.
      window.setTimeout(() => {
        const rl = this.app.metadataCache.resolvedLinks || {};
        const users = new Set(Object.keys(rl).filter((src) => rl[src] && rl[src][file.path]));
        let m = 0;
        for (const leaf of collect()) {
          const v = leaf.view;
          if (v instanceof MarkdownView && v.file && users.has(v.file.path) && typeof leaf.rebuildView === 'function') {
            try { leaf.rebuildView(); m++; } catch (e) { console.error(e); }
          }
        }
        new Notice(m > 0 ? `没有直接匹配到图片，已重载 ${m} 个相关笔记视图` : '没有打开的笔记在显示这张图');
      }, 300);
    }
    window.setTimeout(patch, 400); // once more, after a possible rename / link re-render
  }

  open(file, ctx) { new DitherModal(this.app, this, file, ctx).open(); }

  runCommand() {
    const active = this.app.workspace.getActiveFile();
    if (isImage(active)) return this.open(active, null);

    const view = this.app.workspace.getActiveViewOfType(MarkdownView);
    if (view && view.editor) {
      const sourcePath = view.file ? view.file.path : '';
      const hit = findEmbedAtCursor(this.app, view.editor, sourcePath);
      if (hit) {
        return this.open(hit.file, { editor: view.editor, sourcePath, from: hit.from, to: hit.to });
      }
      return new ImagePicker(this.app, (f) => this.open(f, { editor: view.editor, sourcePath })).open();
    }
    new ImagePicker(this.app, (f) => this.open(f, null)).open();
  }
}

ImageDitherPlugin.ditherImage = ditherImage; // exposed for testing
ImageDitherPlugin.parsePalette = parsePalette;
ImageDitherPlugin.PRESETS = PRESETS;
module.exports = ImageDitherPlugin;
