/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Exact finite-geometry layouts & canvas renderers for Pauli-Doily-Moonlab Observatory:
 *   0. 5-fold Cremona-Richmond / Saniga Doily W(3,2) = GQ(2,2) (15 pts, 10 straight + 5 exact arcs)
 *   1. Plate 1 (ppig_bw.pdf): 15-fold Singer-cycle PPIG of Q+(7,2) (135 pts, 1,575 contexts;
 *      YYYY dead-top, 30 outer-rim nodes strictly outside 30-gon, 75 exact chord-aligned nodes)
 *   2. Plate 2 (linear-troily-heptad.pdf): 7-fold 4Q Conwell heptad W(5,2) (YZIX..IYXX;
 *      63 pts, 315 contexts; central IIII hex, 5 canonical colored triangles + indicator dots,
 *      and 35-pt/105-line Klein quadric Q+(5,2) = W(5,2) cap Q+(7,2))
 *   3. Plate 3 (octad-of-troilies2.pdf): 8-around-1 Octagon Plate of 9 synchronized PPIGs
 *      (central bold octagon YZYZ [71 pts] + 8 poles IIIY..IIYX [63 pts each], mult {0:35, 1:840, 2:420, 3:280})
 */
(function (root) {
  'use strict';

  function pop4(n) {
    return (n & 1) + ((n >> 1) & 1) + ((n >> 2) & 1) + ((n >> 3) & 1);
  }

  function p2c(s) {
    let x = 0;
    let z = 0;
    for (let i = 0; i < 4; i++) {
      const b = 1 << (3 - i);
      const ch = s[i];
      if (ch === 'X' || ch === 'Y') x |= b;
      if (ch === 'Z' || ch === 'Y') z |= b;
    }
    return x | (z << 4);
  }

  function c2p(u) {
    let s = '';
    for (let i = 0; i < 4; i++) {
      const b = 1 << (3 - i);
      s += 'IXZY'[((u & b) ? 1 : 0) + (((u >> 4) & b) ? 2 : 0)];
    }
    return s;
  }

  function symp4(u, v) {
    return (pop4((u & 15) & (v >> 4)) + pop4((u >> 4) & (v & 15))) & 1;
  }

  function qform4(u) {
    return pop4((u & 15) & (u >> 4)) & 1;
  }

  function sign4(u, v) {
    const ux = u & 15;
    const uz = u >> 4;
    const vx = v & 15;
    const vz = v >> 4;
    const wx = ux ^ vx;
    const wz = uz ^ vz;
    const ph = (pop4(ux & uz) + pop4(vx & vz) + 2 * pop4(uz & vx) + 4 - pop4(wx & wz)) % 4;
    return ph === 0 ? 1 : -1;
  }

  function compileLines4(codes) {
    const sorted = [...new Set(codes)].sort((a, b) => a - b);
    const set = new Set(sorted);
    const lines = [];
    for (let i = 0; i < sorted.length; i++) {
      const u = sorted[i];
      for (let j = i + 1; j < sorted.length; j++) {
        const v = sorted[j];
        const w = u ^ v;
        if (w > v && set.has(w) && symp4(u, v) === 0) {
          lines.push({
            codes: [u, v, w],
            words: [c2p(u), c2p(v), c2p(w)],
            sign: sign4(u, v),
          });
        }
      }
    }
    return lines;
  }

  // ---------------------------------------------------------------------------
  // 0. Exact 5-Fold Cremona-Richmond / Saniga Doily W(3,2) = GQ(2,2)
  // ---------------------------------------------------------------------------
  // Exact S6 ovoid-duad map onto the 15 canonical two-qubit Pauli masks 1..15:
  //   A_k = {k, 5} (inner pentagon, R_A = R_C * cos(pi/5))
  //   B_k = {k+2, k+3} (outer pentagon, R_B = R)
  //   C_k = {k+1, k+4} (middle rotated pentagon at th + pi, R_C = 0.67 * R)
  const DOILY_WORDS = [
    null,
    'XI', 'ZI', 'YI', 'IX', 'XX', 'ZX', 'YX',
    'IZ', 'XZ', 'ZZ', 'YZ', 'IY', 'XY', 'ZY', 'YY',
  ];
  const DOILY_DUAD_TO_MASK = {
    '0,1': 1, '0,2': 2, '1,2': 3, '3,4': 4, '2,5': 5,
    '1,5': 6, '0,5': 7, '3,5': 8, '2,4': 9, '1,4': 10,
    '0,4': 11, '4,5': 12, '2,3': 13, '1,3': 14, '0,3': 15,
  };
  function duadKey(a, b) {
    return a < b ? `${a},${b}` : `${b},${a}`;
  }

  function buildDoily5FoldLayout(w, h) {
    const cx = w / 2;
    const cy = h / 2;
    const R = Math.min(w, h) * 0.42;
    const RB = R;
    const RC = 0.67 * R;
    const RA = RC * Math.cos(Math.PI / 5);

    const byMask = new Map();
    for (let k = 0; k < 5; k++) {
      const th = -Math.PI / 2 + (2 * Math.PI * k) / 5;
      const mA = DOILY_DUAD_TO_MASK[duadKey(k, 5)];
      const mB = DOILY_DUAD_TO_MASK[duadKey((k + 2) % 5, (k + 3) % 5)];
      const mC = DOILY_DUAD_TO_MASK[duadKey((k + 1) % 5, (k + 4) % 5)];
      byMask.set(mA, { mask: mA, word: DOILY_WORDS[mA], x: cx + RA * Math.cos(th), y: cy + RA * Math.sin(th), ring: 'inner', k });
      byMask.set(mB, { mask: mB, word: DOILY_WORDS[mB], x: cx + RB * Math.cos(th), y: cy + RB * Math.sin(th), ring: 'outer', k });
      byMask.set(mC, { mask: mC, word: DOILY_WORDS[mC], x: cx + RC * Math.cos(th + Math.PI), y: cy + RC * Math.sin(th + Math.PI), ring: 'middle', k });
    }

    // 15 exact doily lines in 3 five-fold orbits:
    //   radial (5 exact straight diameters): C_k -- A_k -- B_k
    //   pentagon (5 exact straight sides):   C_{k+2} -- A_k -- C_{k+3} (A_k = exact midpoint)
    //   arc (5 smooth symmetric curves):     B_{k+1} -- A_k -- B_{k+4} (passes literally through A_k at t=0.5)
    const geomLines = [];
    for (let k = 0; k < 5; k++) {
      const mA = DOILY_DUAD_TO_MASK[duadKey(k, 5)];
      const mB = DOILY_DUAD_TO_MASK[duadKey((k + 2) % 5, (k + 3) % 5)];
      const mC = DOILY_DUAD_TO_MASK[duadKey((k + 1) % 5, (k + 4) % 5)];
      geomLines.push({ kind: 'radial', ordered: [mC, mA, mB], setKey: [mC, mA, mB].sort((x, y) => x - y).join(',') });

      const c1 = DOILY_DUAD_TO_MASK[duadKey((k + 1) % 5, (k + 3) % 5)];
      const c2 = DOILY_DUAD_TO_MASK[duadKey((k + 2) % 5, (k + 4) % 5)];
      geomLines.push({ kind: 'pentagon', ordered: [c1, mA, c2], setKey: [c1, mA, c2].sort((x, y) => x - y).join(',') });

      const b1 = DOILY_DUAD_TO_MASK[duadKey((k + 1) % 5, (k + 2) % 5)];
      const b2 = DOILY_DUAD_TO_MASK[duadKey((k + 3) % 5, (k + 4) % 5)];
      const p0 = byMask.get(b1);
      const pm = byMask.get(mA);
      const p2 = byMask.get(b2);
      geomLines.push({
        kind: 'arc',
        ordered: [b1, mA, b2],
        setKey: [b1, mA, b2].sort((x, y) => x - y).join(','),
        ctrl: { x: 2 * pm.x - 0.5 * (p0.x + p2.x), y: 2 * pm.y - 0.5 * (p0.y + p2.y) },
      });
    }

    return { cx, cy, R, RA, RC, RB, byMask, geomLines };
  }

  // ---------------------------------------------------------------------------
  // 1. Plate 1 (ppig_bw.pdf): 15-Fold Singer-Cycle PPIG of Q+(7,2)
  // ---------------------------------------------------------------------------
  const PPIG_Z15_LABELS = [
    'ZZZZ', 'ZZII', 'IZZI', 'IIIZ', 'ZZZI',
    'IIZI', 'IZII', 'IZIZ', 'ZIZZ', 'ZIIZ',
    'ZZIZ', 'ZIII', 'IIZZ', 'ZIZI', 'IZZZ',
  ];
  const PPIG_X15_LABELS = [
    'XXXX', 'XXXI', 'IXXI', 'XXII', 'IIIX',
    'XIII', 'XIXI', 'XXIX', 'XIIX', 'IIXI',
    'IXXX', 'IXII', 'XIXX', 'IXIX', 'IIXX',
  ];
  const PPIG_Z15 = PPIG_Z15_LABELS.map(p2c);
  const PPIG_X15 = PPIG_X15_LABELS.map(p2c);

  const PPIG_OUTER_OFFSETS = [
    { d: 0,  halfStep: +0.5, label: 'outer rim d=0 (+1)' },
    { d: 14, halfStep: -0.5, label: 'outer rim d=14 (−1)' },
  ];
  const PPIG_INTERIOR_OFFSETS = [
    { d: 13, t: 0.50, span: -3,  label: 'chord d=13 (−3, mid)' },
    { d: 2,  t: 0.50, span: +5,  label: 'chord d=2 (+5, mid)' },
    { d: 3,  t: 0.50, span: +7,  label: 'chord d=3 (+7, mid)' },
    { d: 8,  t: 0.19, span: -13, label: 'chord d=8 (−13, t=0.19)' },
    { d: 6,  t: 0.24, span: +13, label: 'chord d=6 (+13, t=0.24)' },
  ];

  const ALL_Q135_CODES = Array.from({ length: 255 }, (_, i) => i + 1).filter((u) => qform4(u) === 0);

  function buildPpig4HLayout(w, h, opts) {
    const options = opts || {};
    const cx = options.cx !== undefined ? options.cx : w / 2;
    const cy = options.cy !== undefined ? options.cy : h / 2;
    const R = options.R !== undefined ? options.R : Math.min(w, h) * 0.43;
    const R30 = R * 0.89;
    const R_RIM = R30 * 1.10;
    const scale = R / 230;
    const byCode = new Map();
    const outerRing = [];
    const outerRimNodes = [];
    const chords = [];
    const interiorChords = [];

    for (let i = 0; i < 15; i++) {
      const az = -Math.PI / 2 + (2 * Math.PI * (2 * i - 0.5)) / 30;
      const ax = -Math.PI / 2 + (2 * Math.PI * (2 * i + 0.5)) / 30;
      const zx = cx + R30 * Math.cos(az);
      const zy = cy + R30 * Math.sin(az);
      const xx = cx + R30 * Math.cos(ax);
      const xy = cy + R30 * Math.sin(ax);
      const zv = PPIG_Z15[i];
      const xv = PPIG_X15[i];
      outerRing.push({ v: zv, label: PPIG_Z15_LABELS[i], x: zx, y: zy, kind: 'Z', idx: i, ang: az });
      outerRing.push({ v: xv, label: PPIG_X15_LABELS[i], x: xx, y: xy, kind: 'X', idx: i, ang: ax });
      byCode.set(zv, {
        v: zv, label: PPIG_Z15_LABELS[i], x: zx, y: zy, role: 'Z-solid', idx: i, ang: az,
        radius: Math.max(1.7, 4.7 * scale),
        note: `Pure-Z solid Z[${i}] = ${PPIG_Z15_LABELS[i]}`,
      });
      byCode.set(xv, {
        v: xv, label: PPIG_X15_LABELS[i], x: xx, y: xy, role: 'X-solid', idx: i, ang: ax,
        radius: Math.max(1.7, 4.7 * scale),
        note: `Pure-X solid X[${i}] = ${PPIG_X15_LABELS[i]}`,
      });
    }

    for (const cfg of PPIG_OUTER_OFFSETS) {
      for (let i = 0; i < 15; i++) {
        const j = (i + cfg.d) % 15;
        const zv = PPIG_Z15[i];
        const xv = PPIG_X15[j];
        const wv = zv ^ xv;
        const slot = 2 * i - 0.5 + cfg.halfStep;
        const ang = -Math.PI / 2 + (2 * Math.PI * slot) / 30;
        const px = cx + R_RIM * Math.cos(ang);
        const py = cy + R_RIM * Math.sin(ang);
        const zp = byCode.get(zv);
        const xp = byCode.get(xv);
        const ch = { v: wv, z: zv, x: xv, x1: zp.x, y1: zp.y, x2: xp.x, y2: xp.y, d: cfg.d, outer: true };
        chords.push(ch);
        outerRimNodes.push({ v: wv, label: c2p(wv), x: px, y: py, d: cfg.d, ang });
        byCode.set(wv, {
          v: wv, label: c2p(wv), x: px, y: py, role: 'outer-rim', d: cfg.d, idx: i, z: zv, xEnd: xv, ang,
          radius: Math.max(1.2, 3.1 * scale),
          note: `PPIG ${cfg.label}: ${PPIG_Z15_LABELS[i]} · ${PPIG_X15_LABELS[j]}`,
        });
      }
    }

    for (const cfg of PPIG_INTERIOR_OFFSETS) {
      for (let i = 0; i < 15; i++) {
        const j = (i + cfg.d) % 15;
        const zv = PPIG_Z15[i];
        const xv = PPIG_X15[j];
        const wv = zv ^ xv;
        const zp = byCode.get(zv);
        const xp = byCode.get(xv);
        const px = (1 - cfg.t) * zp.x + cfg.t * xp.x;
        const py = (1 - cfg.t) * zp.y + cfg.t * xp.y;
        const ch = { v: wv, z: zv, x: xv, x1: zp.x, y1: zp.y, x2: xp.x, y2: xp.y, d: cfg.d, outer: false, t: cfg.t };
        chords.push(ch);
        interiorChords.push(ch);
        byCode.set(wv, {
          v: wv, label: c2p(wv), x: px, y: py, role: 'chord', d: cfg.d, idx: i, z: zv, xEnd: xv, t: cfg.t,
          radius: Math.max(1.2, 3.0 * scale),
          note: `PPIG ${cfg.label}: ${PPIG_Z15_LABELS[i]} · ${PPIG_X15_LABELS[j]}`,
        });
      }
    }

    const positions = ALL_Q135_CODES.map((v) => byCode.get(v));
    return {
      kind: 'saniga-ppig',
      cx, cy, R, R30, R_RIM,
      voidRadius: R30 * Math.cos((13 * Math.PI) / 30),
      positions, byCode, outerRing, outerRimNodes, chords, interiorChords,
    };
  }

  // ---------------------------------------------------------------------------
  // 2. Plate 2 (linear-troily-heptad.pdf): Native 4-Qubit Conwell Heptad W(5,2)
  // ---------------------------------------------------------------------------
  const HEPTAD_4Q_LABELS = ['YZIX', 'YXII', 'IZYZ', 'XIYX', 'YYYI', 'ZXZY', 'IYXX'];
  const HEPTAD_4Q_CODES = HEPTAD_4Q_LABELS.map(p2c);
  const HEPTAD_4Q_ORTH_LABELS = ['IXXZ', 'ZYXI', 'ZZIZ'];

  // Exact 5 cyclic triple orbits + 5 canonical dotted triangles (colors tuned for crisp publication legibility)
  const HEPTAD_ORBITS = [
    { id: 'cyan',   name: 'Cyan (0,1,6)',   triple: [0, 1, 6], dotSlot: 0, tri: [6, 0, 1], r: 0.51, dth: 0.0,         color: '#0284c7', fill: 'rgba(2, 132, 199, 0.14)' },
    { id: 'red',    name: 'Red (0,2,3)',    triple: [0, 2, 3], dotSlot: 3, tri: [3, 5, 6], r: 0.43, dth: 0.24,        color: '#e11d48', fill: 'rgba(225, 29, 72, 0.13)' },
    { id: 'purple', name: 'Purple (0,4,5)', triple: [0, 4, 5], dotSlot: 4, tri: [1, 2, 4], r: 0.43, dth: -0.24,       color: '#7c3aed', fill: 'rgba(124, 58, 237, 0.13)' },
    { id: 'yellow', name: 'Yellow (0,1,4)', triple: [0, 1, 4], dotSlot: 3, tri: [0, 3, 4], r: 0.29, dth: Math.PI / 7, color: '#ca8a04', fill: 'rgba(202, 138, 4, 0.16)' },
    { id: 'green',  name: 'Green (0,2,5)',  triple: [0, 2, 5], dotSlot: 0, tri: [0, 2, 5], r: 0.17, dth: 0.0,         color: '#15803d', fill: 'rgba(21, 128, 61, 0.15)' },
  ];

  function buildHeptad4QLayout(w, h) {
    const cx = w / 2;
    const cy = h / 2;
    const R = Math.min(w, h) * 0.43;
    const R_HEPT = 0.67;
    const byCode = new Map();
    const heptVerts = [];
    const spokes = [];
    const canonicalTriangles = [];
    const kleinCodes = new Set();

    for (let k = 0; k < 7; k++) {
      const th = -Math.PI / 2 + (2 * Math.PI * k) / 7;
      const vx = cx + R * R_HEPT * Math.cos(th);
      const vy = cy + R * R_HEPT * Math.sin(th);
      const v = HEPTAD_4Q_CODES[k];
      heptVerts.push({ v, label: HEPTAD_4Q_LABELS[k], x: vx, y: vy, k });
      byCode.set(v, {
        v, label: HEPTAD_4Q_LABELS[k], x: vx, y: vy, role: 'heptad', k, parents: [k],
        ringColor: '#1a2126', radius: 7.5, q4: qform4(v),
        note: `Conwell heptad H${k} = ${HEPTAD_4Q_LABELS[k]} (q₄ = 1, odd Y)`,
      });
      const branches = [
        { off: 2, dth: -0.17, rb: 0.90 },
        { off: 4, dth: 0.0,   rb: 0.96 },
        { off: 6, dth: 0.17,  rb: 0.90 },
      ];
      for (const br of branches) {
        const k2 = (k + br.off) % 7;
        const c = HEPTAD_4Q_CODES[k] ^ HEPTAD_4Q_CODES[k2];
        const px = cx + R * br.rb * Math.cos(th + br.dth);
        const py = cy + R * br.rb * Math.sin(th + br.dth);
        spokes.push({ x1: vx, y1: vy, x2: px, y2: py, v: c });
        byCode.set(c, {
          v: c, label: c2p(c), x: px, y: py, role: 'pair', k, parents: [k, k2],
          ringColor: '#64748b', radius: 5.0, q4: qform4(c),
          note: `Outer pair H${k}·H${k2} = ${c2p(c)} (q₄ = 1, odd Y)`,
        });
      }
    }

    for (const orb of HEPTAD_ORBITS) {
      for (let k = 0; k < 7; k++) {
        const a = (k + orb.triple[0]) % 7;
        const b = (k + orb.triple[1]) % 7;
        const cIdx = (k + orb.triple[2]) % 7;
        const code = HEPTAD_4Q_CODES[a] ^ HEPTAD_4Q_CODES[b] ^ HEPTAD_4Q_CODES[cIdx];
        kleinCodes.add(code);
        const th = -Math.PI / 2 + (2 * Math.PI * k) / 7 + orb.dth;
        const px = cx + R * orb.r * Math.cos(th);
        const py = cy + R * orb.r * Math.sin(th);
        const isDotted = k === orb.dotSlot;
        byCode.set(code, {
          v: code, label: c2p(code), x: px, y: py, role: 'triple', orbit: orb.id, parents: [a, b, cIdx],
          ringColor: orb.color, radius: 5.2, dotted: isDotted, q4: qform4(code),
          note: `${orb.name}: H${a}·H${b}·H${cIdx} = ${c2p(code)} (Klein quadric Q⁺(5,2), q₄ = 0)` +
            (isDotted ? ' [● canonical dotted triangle product]' : ''),
        });
        if (isDotted) {
          canonicalTriangles.push({
            orbit: orb.id, color: orb.color, fill: orb.fill,
            verts: [a, b, cIdx], dotCode: code, dotLabel: c2p(code), dotX: px, dotY: py,
          });
        }
      }
    }

    const codes = [...byCode.keys()].sort((a, b) => a - b);
    return {
      kind: 'saniga-heptad-4q',
      cx, cy, R, codes, positions: codes.map((v) => byCode.get(v)),
      byCode, kleinCodes, centerHex: { x: cx, y: cy, r: R * 0.08, label: 'IIII' },
      heptVerts, spokes, orbits: HEPTAD_ORBITS, canonicalTriangles,
      orthLabels: HEPTAD_4Q_ORTH_LABELS,
    };
  }

  // ---------------------------------------------------------------------------
  // 3. Plate 3 (octad-of-troilies2.pdf): 8-Around-1 Octagon of 9 PPIGs
  // ---------------------------------------------------------------------------
  const OCTAD_POLES = [
    { label: 'IIIY', code: p2c('IIIY') },
    { label: 'ZZYZ', code: p2c('ZZYZ') },
    { label: 'XZYZ', code: p2c('XZYZ') },
    { label: 'IYZX', code: p2c('IYZX') },
    { label: 'IYXX', code: p2c('IYXX') },
    { label: 'IXYZ', code: p2c('IXYZ') },
    { label: 'IYIZ', code: p2c('IYIZ') },
    { label: 'IIYX', code: p2c('IIYX') },
  ];
  const OCTAD_CENTER = { label: 'YZYZ', code: p2c('YZYZ') };

  function buildOctadNinePpigLayout(w, h) {
    const cx = w / 2;
    const cy = h / 2;
    const dim = Math.min(w, h);
    const ringR = dim * 0.355;
    const miniR = dim * 0.123;
    const centerR = dim * 0.142;
    const octR = dim * 0.214;

    const membership = new Map();
    for (const v of ALL_Q135_CODES) {
      const poles = [];
      for (const p of OCTAD_POLES) {
        if (symp4(p.code, v) === 0) poles.push(p.label);
      }
      membership.set(v, poles);
    }

    const panels = [];
    const centerBlack = new Set(ALL_Q135_CODES.filter((v) => symp4(OCTAD_CENTER.code, v) === 0));
    panels.push({
      id: 'YZYZ', label: 'YZYZ', code: OCTAD_CENTER.code, isCenter: true,
      cx, cy, R: centerR, blackSet: centerBlack,
      layout: buildPpig4HLayout(w, h, { cx, cy, R: centerR }),
    });
    for (let k = 0; k < 8; k++) {
      const pole = OCTAD_POLES[k];
      const ang = -Math.PI / 2 + (2 * Math.PI * k) / 8;
      const px = cx + ringR * Math.cos(ang);
      const py = cy + ringR * Math.sin(ang);
      const blackSet = new Set(ALL_Q135_CODES.filter((v) => symp4(pole.code, v) === 0));
      panels.push({
        id: pole.label, label: pole.label, code: pole.code, isCenter: false, index: k,
        cx: px, cy: py, R: miniR, blackSet,
        layout: buildPpig4HLayout(w, h, { cx: px, cy: py, R: miniR }),
      });
    }

    const octagonVerts = [];
    for (let k = 0; k < 8; k++) {
      const ang = -Math.PI / 2 + (2 * Math.PI * k) / 8;
      octagonVerts.push({ x: cx + octR * Math.cos(ang), y: cy + octR * Math.sin(ang) });
    }

    return { kind: 'saniga-octad-plate', cx, cy, octR, octagonVerts, panels, membership };
  }

  function octadLineMultiplicity(lineCodes) {
    let m = 0;
    for (const p of OCTAD_POLES) {
      if (symp4(p.code, lineCodes[0]) === 0 && symp4(p.code, lineCodes[1]) === 0) m++;
    }
    return m;
  }

  // ---------------------------------------------------------------------------
  // 4. Shared Crisp Light-Theme Canvas Renderers (Zero-CDN)
  // ---------------------------------------------------------------------------
  function setupHiDpi(canvas, cssW, cssH) {
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    canvas.width = Math.round(cssW * dpr);
    canvas.height = Math.round(cssH * dpr);
    const ctx = canvas.getContext('2d');
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    return ctx;
  }

  function drawPpigCanvas(canvas, layout, opts) {
    const o = opts || {};
    const w = o.width || canvas.clientWidth || 540;
    const h = o.height || canvas.clientHeight || 540;
    const ctx = setupHiDpi(canvas, w, h);
    ctx.fillStyle = '#fcfbf7';
    ctx.fillRect(0, 0, w, h);

    const activeSet = o.activeSet || null;
    const highlightLines = o.highlightLines || [];
    const selectedCode = o.selectedCode || null;
    const hoverCode = o.hoverCode || null;
    const showLabels = o.showLabels !== false;
    const selectedContext = o.selectedContext || null;

    // 1. 75 straight interior chords (ppig_bw.pdf exact chord mesh + central void)
    ctx.save();
    ctx.strokeStyle = 'rgba(26, 33, 38, 0.14)';
    ctx.lineWidth = 0.75;
    for (const ch of layout.interiorChords) {
      ctx.beginPath();
      ctx.moveTo(ch.x1, ch.y1);
      ctx.lineTo(ch.x2, ch.y2);
      ctx.stroke();
    }
    // 30-gon perimeter
    ctx.strokeStyle = 'rgba(26, 33, 38, 0.28)';
    ctx.lineWidth = 1.05;
    ctx.beginPath();
    layout.outerRing.forEach((p, idx) => {
      if (idx === 0) ctx.moveTo(p.x, p.y);
      else ctx.lineTo(p.x, p.y);
    });
    ctx.closePath();
    ctx.stroke();
    ctx.restore();

    // 2. Highlighted section / context lines (e.g. Q+(3,2) 6 lines or selected triple)
    if (highlightLines.length) {
      ctx.save();
      for (const L of highlightLines) {
        const p0 = layout.byCode.get(L.codes[0]);
        const p1 = layout.byCode.get(L.codes[1]);
        const p2 = layout.byCode.get(L.codes[2]);
        if (!p0 || !p1 || !p2) continue;
        ctx.strokeStyle = L.sign < 0 ? 'rgba(166, 43, 43, 0.85)' : 'rgba(15, 92, 100, 0.75)';
        ctx.lineWidth = L.bold ? 2.4 : 1.7;
        ctx.beginPath();
        ctx.moveTo(p0.x, p0.y);
        ctx.lineTo(p1.x, p1.y);
        ctx.lineTo(p2.x, p2.y);
        ctx.closePath();
        ctx.stroke();
      }
      ctx.restore();
    }

    if (selectedContext) {
      const pts = selectedContext.codes.map((c) => layout.byCode.get(c)).filter(Boolean);
      if (pts.length === 3) {
        ctx.save();
        ctx.strokeStyle = selectedContext.sign < 0 ? '#a62b2b' : '#0f5c64';
        ctx.lineWidth = 2.8;
        ctx.beginPath();
        ctx.moveTo(pts[0].x, pts[0].y);
        ctx.lineTo(pts[1].x, pts[1].y);
        ctx.lineTo(pts[2].x, pts[2].y);
        ctx.closePath();
        ctx.stroke();
        ctx.restore();
      }
    }

    // 3. Draw all 135 Q+(7,2) nodes
    const ctxCodes = selectedContext ? new Set(selectedContext.codes) : null;
    for (const p of layout.positions) {
      const inSet = !activeSet || activeSet.has(p.v);
      const isCtx = ctxCodes && ctxCodes.has(p.v);
      const isSel = p.v === selectedCode || p.v === hoverCode;
      let fill = '#ffffff';
      let stroke = '#334155';
      let rad = p.radius;
      let lw = 1.05;

      if (activeSet) {
        if (inSet) {
          fill = o.activeColor || '#0f5c64';
          stroke = '#08363b';
          rad = Math.max(rad * 1.35, 4.6);
          lw = 1.4;
        } else {
          fill = '#ffffff';
          stroke = 'rgba(100, 116, 139, 0.42)';
        }
      } else {
        if (p.role === 'Z-solid') { fill = '#e0f2fe'; stroke = '#0369a1'; lw = 1.35; }
        else if (p.role === 'X-solid') { fill = '#fef3c7'; stroke = '#b45309'; lw = 1.35; }
        else if (p.role === 'outer-rim') { fill = '#f1f5f9'; stroke = '#475569'; }
        else { fill = '#ffffff'; stroke = '#334155'; }
      }

      if (isCtx) {
        fill = selectedContext.sign < 0 ? '#a62b2b' : '#0f5c64';
        stroke = '#ffffff';
        rad = Math.max(rad * 1.45, 5.5);
        lw = 1.8;
      }
      if (isSel) {
        stroke = '#d97706';
        rad = Math.max(rad + 2.0, 6.2);
        lw = 2.2;
      }

      ctx.beginPath();
      ctx.arc(p.x, p.y, rad, 0, Math.PI * 2);
      ctx.fillStyle = fill;
      ctx.fill();
      ctx.lineWidth = lw;
      ctx.strokeStyle = stroke;
      ctx.stroke();
    }

    // 4. Optional labels on 30-gon or active section points
    if (showLabels) {
      ctx.save();
      ctx.font = '600 9px ui-monospace, Consolas, monospace';
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      if (activeSet && activeSet.size <= 12) {
        for (const v of activeSet) {
          const p = layout.byCode.get(v);
          if (!p) continue;
          ctx.fillStyle = '#0f172a';
          ctx.fillText(p.label, p.x, p.y - p.radius - 7);
        }
      } else {
        const R_LBL = layout.R_RIM + 14;
        for (const p of layout.outerRing) {
          const lx = layout.cx + R_LBL * Math.cos(p.ang);
          const ly = layout.cy + R_LBL * Math.sin(p.ang);
          ctx.fillStyle = p.kind === 'Z' ? '#0369a1' : '#92400e';
          ctx.fillText(p.label, lx, ly);
        }
      }
      ctx.restore();
    }
  }

  function drawHeptadCanvas(canvas, layout, opts) {
    const o = opts || {};
    const w = o.width || canvas.clientWidth || 540;
    const h = o.height || canvas.clientHeight || 540;
    const ctx = setupHiDpi(canvas, w, h);
    ctx.fillStyle = '#fcfbf7';
    ctx.fillRect(0, 0, w, h);

    const activeOrbit = o.activeOrbit || 'all';
    const selectedCode = o.selectedCode || null;
    const hoverCode = o.hoverCode || null;
    const selectedContext = o.selectedContext || null;
    const showLabels = o.showLabels !== false;

    // 1. 21 outer pair spokes
    ctx.save();
    ctx.strokeStyle = 'rgba(71, 85, 105, 0.35)';
    ctx.lineWidth = 1.1;
    for (const sp of layout.spokes) {
      ctx.beginPath();
      ctx.moveTo(sp.x1, sp.y1);
      ctx.lineTo(sp.x2, sp.y2);
      ctx.stroke();
    }
    // Heptagon border
    ctx.strokeStyle = 'rgba(26, 33, 38, 0.45)';
    ctx.lineWidth = 1.3;
    ctx.beginPath();
    layout.heptVerts.forEach((v, i) => {
      if (i === 0) ctx.moveTo(v.x, v.y);
      else ctx.lineTo(v.x, v.y);
    });
    ctx.closePath();
    ctx.stroke();

    // 2. 5 canonical colored triangles (Plate 2 signature)
    for (const tri of layout.canonicalTriangles) {
      const dimTri = activeOrbit !== 'all' && activeOrbit !== 'klein35' && activeOrbit !== tri.orbit;
      const pts = tri.verts.map((k) => layout.heptVerts[k]);
      ctx.save();
      ctx.globalAlpha = dimTri ? 0.15 : 1.0;
      ctx.fillStyle = tri.fill;
      ctx.strokeStyle = tri.color;
      ctx.lineWidth = 1.9;
      ctx.beginPath();
      ctx.moveTo(pts[0].x, pts[0].y);
      ctx.lineTo(pts[1].x, pts[1].y);
      ctx.lineTo(pts[2].x, pts[2].y);
      ctx.closePath();
      ctx.fill();
      ctx.stroke();
      ctx.restore();
    }

    // 3. Central IIII hexagon
    const hx = layout.centerHex;
    ctx.beginPath();
    for (let i = 0; i < 6; i++) {
      const a = -Math.PI / 6 + (Math.PI * i) / 3;
      const px = hx.x + hx.r * Math.cos(a);
      const py = hx.y + hx.r * Math.sin(a);
      if (i === 0) ctx.moveTo(px, py);
      else ctx.lineTo(px, py);
    }
    ctx.closePath();
    ctx.fillStyle = '#efece3';
    ctx.fill();
    ctx.strokeStyle = '#1a2126';
    ctx.lineWidth = 1.3;
    ctx.stroke();
    ctx.fillStyle = '#1a2126';
    ctx.font = '700 10px ui-monospace, Consolas, monospace';
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    ctx.fillText(hx.label, hx.x, hx.y);
    ctx.restore();

    // 4. Selected context triangle
    if (selectedContext) {
      const pts = selectedContext.codes.map((c) => layout.byCode.get(c)).filter(Boolean);
      if (pts.length === 3) {
        ctx.save();
        ctx.strokeStyle = selectedContext.sign < 0 ? '#a62b2b' : '#0f5c64';
        ctx.lineWidth = 2.8;
        ctx.beginPath();
        ctx.moveTo(pts[0].x, pts[0].y);
        ctx.lineTo(pts[1].x, pts[1].y);
        ctx.lineTo(pts[2].x, pts[2].y);
        ctx.closePath();
        ctx.stroke();
        ctx.restore();
      }
    }

    // 5. All 63 observables (7 heptad + 21 outer pairs + 35 Klein quadric triples)
    const ctxCodes = selectedContext ? new Set(selectedContext.codes) : null;
    for (const p of layout.positions) {
      let inFilter = true;
      if (activeOrbit === 'klein35') inFilter = p.role === 'triple';
      else if (activeOrbit === 'heptad28') inFilter = p.role !== 'triple';
      else if (activeOrbit !== 'all') inFilter = p.orbit === activeOrbit || p.role === 'heptad';

      const isCtx = ctxCodes && ctxCodes.has(p.v);
      const isSel = p.v === selectedCode || p.v === hoverCode;

      ctx.save();
      ctx.globalAlpha = (inFilter || isCtx || isSel) ? 1.0 : 0.24;
      const rad = isSel ? p.radius + 2.2 : (isCtx ? p.radius + 1.5 : p.radius);
      ctx.beginPath();
      ctx.arc(p.x, p.y, rad, 0, Math.PI * 2);
      if (p.role === 'heptad') {
        ctx.fillStyle = '#1a2126';
        ctx.strokeStyle = '#ffffff';
        ctx.lineWidth = 1.6;
      } else if (p.role === 'pair') {
        ctx.fillStyle = '#ffffff';
        ctx.strokeStyle = '#475569';
        ctx.lineWidth = 1.3;
      } else {
        ctx.fillStyle = p.dotted ? p.ringColor : '#ffffff';
        ctx.strokeStyle = p.ringColor;
        ctx.lineWidth = 1.9;
      }
      if (isCtx) {
        ctx.fillStyle = selectedContext.sign < 0 ? '#a62b2b' : '#0f5c64';
        ctx.strokeStyle = '#ffffff';
        ctx.lineWidth = 2.0;
      }
      if (isSel) {
        ctx.strokeStyle = '#d97706';
        ctx.lineWidth = 2.4;
      }
      ctx.fill();
      ctx.stroke();

      // Inner white dot marker on the 5 canonical dotted triangle products
      if (p.dotted && !isCtx) {
        ctx.beginPath();
        ctx.arc(p.x, p.y, 2.2, 0, Math.PI * 2);
        ctx.fillStyle = '#ffffff';
        ctx.fill();
      }
      ctx.restore();
    }

    // 6. Labels on heptad vertices + dotted products (and hovered/selected)
    if (showLabels) {
      ctx.save();
      ctx.font = '700 10px ui-monospace, Consolas, monospace';
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      for (const v of layout.heptVerts) {
        const dx = v.x - layout.cx;
        const dy = v.y - layout.cy;
        const d = Math.hypot(dx, dy) || 1;
        ctx.fillStyle = '#1a2126';
        ctx.fillText(v.label, v.x + (dx / d) * 16, v.y + (dy / d) * 16);
      }
      ctx.font = '700 8.5px ui-monospace, Consolas, monospace';
      for (const tri of layout.canonicalTriangles) {
        ctx.fillStyle = tri.color;
        ctx.fillText(tri.dotLabel, tri.dotX, tri.dotY - 10);
      }
      ctx.restore();
    }
  }

  function drawOctadPlateCanvas(canvas, layout, opts) {
    const o = opts || {};
    const w = o.width || canvas.clientWidth || 580;
    const h = o.height || canvas.clientHeight || 580;
    const ctx = setupHiDpi(canvas, w, h);
    ctx.fillStyle = '#fcfbf7';
    ctx.fillRect(0, 0, w, h);

    const activePanelId = o.activePanelId || null;
    const hoverCode = o.hoverCode || null;

    // Bold central octagon framing YZYZ (signature visual of octad-of-troilies2.pdf)
    ctx.save();
    ctx.beginPath();
    layout.octagonVerts.forEach((pt, i) => {
      if (i === 0) ctx.moveTo(pt.x, pt.y);
      else ctx.lineTo(pt.x, pt.y);
    });
    ctx.closePath();
    ctx.fillStyle = 'rgba(15, 92, 100, 0.05)';
    ctx.fill();
    ctx.strokeStyle = '#1a2126';
    ctx.lineWidth = 2.6;
    ctx.stroke();
    ctx.restore();

    for (const panel of layout.panels) {
      const isActive = activePanelId === panel.id;
      const pl = panel.layout;

      if (isActive) {
        ctx.save();
        ctx.beginPath();
        ctx.arc(panel.cx, panel.cy, panel.R * 1.12, 0, Math.PI * 2);
        ctx.fillStyle = 'rgba(15, 92, 100, 0.08)';
        ctx.fill();
        ctx.strokeStyle = '#0f5c64';
        ctx.lineWidth = 2.0;
        ctx.stroke();
        ctx.restore();
      }

      // Faint interior chord skeleton
      ctx.save();
      ctx.strokeStyle = 'rgba(26, 33, 38, 0.10)';
      ctx.lineWidth = 0.45;
      for (const ch of pl.interiorChords) {
        ctx.beginPath();
        ctx.moveTo(ch.x1, ch.y1);
        ctx.lineTo(ch.x2, ch.y2);
        ctx.stroke();
      }
      ctx.restore();

      // 135 dots: filled = commuting with panel's pole (71 for YZYZ, 63 for each of 8 troilies)
      for (const p of pl.positions) {
        const filled = panel.blackSet.has(p.v);
        const isHover = hoverCode === p.v;
        ctx.beginPath();
        ctx.arc(p.x, p.y, isHover ? Math.max(p.radius * 2.1, 3.8) : p.radius, 0, Math.PI * 2);
        ctx.fillStyle = isHover ? '#d97706' : (filled ? (panel.isCenter ? '#0f5c64' : '#1a2126') : '#ffffff');
        ctx.fill();
        ctx.strokeStyle = isHover ? '#92400e' : (filled ? '#1a2126' : 'rgba(71, 85, 105, 0.5)');
        ctx.lineWidth = isHover ? 1.4 : 0.6;
        ctx.stroke();
      }

      // Pole label inside central void of each PPIG
      ctx.save();
      ctx.font = `700 ${panel.isCenter ? 11 : 9.5}px ui-monospace, Consolas, monospace`;
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      ctx.fillStyle = isActive ? '#0f5c64' : '#1a2126';
      ctx.fillText(panel.label, panel.cx, panel.cy - (panel.isCenter ? 4 : 3));
      ctx.font = '600 8px ui-monospace, Consolas, monospace';
      ctx.fillStyle = '#4b5a63';
      ctx.fillText(panel.isCenter ? '71 pts' : '63 pts', panel.cx, panel.cy + (panel.isCenter ? 8 : 7));
      ctx.restore();
    }
  }

  const api = {
    p2c, c2p, symp4, qform4, sign4, compileLines4,
    DOILY_WORDS,
    PPIG_Z15_LABELS, PPIG_X15_LABELS, PPIG_Z15, PPIG_X15,
    PPIG_OUTER_OFFSETS, PPIG_INTERIOR_OFFSETS,
    ALL_Q135_CODES,
    HEPTAD_4Q_LABELS, HEPTAD_4Q_CODES, HEPTAD_4Q_ORTH_LABELS, HEPTAD_ORBITS,
    OCTAD_POLES, OCTAD_CENTER,
    buildDoily5FoldLayout,
    buildPpig4HLayout,
    buildHeptad4QLayout,
    buildOctadNinePpigLayout,
    octadLineMultiplicity,
    drawPpigCanvas,
    drawHeptadCanvas,
    drawOctadPlateCanvas,
  };

  root.SANIGA_BRIDGE = api;
  if (typeof module !== 'undefined') module.exports = api;
})(globalThis);
