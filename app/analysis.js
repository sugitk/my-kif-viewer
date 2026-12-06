/* =========================================================
 * app/analysis.js — deep search / 3-layer judgment / loss criteria / ambiguity judgment
 * Exports window.ShogiAnalysis (IIFE, to avoid name collision with inline script)
 * Depends on the inline script's pure engine region (constants..detectTurningPoints), serialized into a Web Worker at runtime.
 * ========================================================== */
(function () {
  'use strict';

  const MATE_TH = 3001;        // score >= this is considered a mate line seen within search depth
  const LOSS_GOOD = 300;       // expected material gain (good move)
  let deepWorker = null;       // singleton Worker (lazy init)
  const jobs = new Map();      // jobId -> {resolve,reject}

  /* ---------------- Worker bundle build ---------------- */

  function inlineText() {
    const ss = document.querySelectorAll('script:not([src])');
    for (let i = ss.length - 1; i >= 0; i--) {
      const t = ss[i].textContent || '';
      if (t.includes('function detectTurningPoints')) return t;
    }
    return '';
  }

  /* Extracts the whole function via brace-matching (skips string/template literals) */
  function fnSrc(text, name) {
    const idx = text.indexOf('function ' + name + '(');
    if (idx < 0) return '';
    let d = 0, i = idx, q = '';
    for (; i < text.length; i++) {
      const c = text[i];
      if (q) {
        if (c === '\\') { i++; continue; }
        if (c === q) q = '';
        continue;
      }
      if (c === "'" || c === '"' || c === '`') { q = c; continue; }
      if (c === '{') d++;
      else if (c === '}') { d--; if (!d) return text.slice(idx, i + 1); }
    }
    return '';
  }

  /* Slices the engine region up to parseKifText and adds promotion helpers used by generateLegalMoves */
  function bundle() {
    const src = inlineText();
    if (!src) throw new Error('inline engine script not found');
    const s0 = src.indexOf('\nconst PIECE_NAMES'), s1 = src.indexOf('\nfunction parseKifText(');
    if (s0 < 0 || s1 < 0 || s1 <= s0) throw new Error('engine region markers not found');
    const engine = src.slice(s0, s1);
    const promo = [fnSrc(src, 'canPromoteMove'), fnSrc(src, 'mustPromoteMove')].join('\n');
    if (!promo) throw new Error('promotion helpers missing');
    return { engine: engine, promo: promo };
  }

  /* ---------------- Worker-side driver (embedded source; runs inside Worker) ---------------- */

const DRIVER = `/* ---- fast deep-search driver (in-place simulation; runs inside the Worker) ---- */
var SB = null, HB = null, TN = '';
var V = { board: null, hands: null };
var DEADLINE = 0, UNDO = [], NODES = 0, ABORTED = false;
var KS_C = 5, KS_R = 9, KG_C = 5, KG_R = 1;
var H1 = 0, H2 = 0;

var PIECE_IDX = { FU: 0, KY: 1, KE: 2, GI: 3, KI: 4, KA: 5, HI: 6, OU: 7, TO: 8, NY: 9, NK: 10, NG: 11, UM: 12, RY: 13 };
var HAND_IDX = { HI: 0, KA: 1, KI: 2, GI: 3, KE: 4, KY: 5, FU: 6 };
var IS_MAJOR = { HI: 1, KA: 1, RY: 1, UM: 1 };
var IS_GOLD = { KI: 1, TO: 1, NY: 1, NK: 1, NG: 1 };
var HANG_PEN = {};
(function () {
  for (var k in PIECE_BASE_VALUES) HANG_PEN[k] = Math.round((PIECE_BASE_VALUES[k] || 100) * 0.28);
})();

/* ---- Zobrist tables + Transposition Table + History/Killer ---- */
var Z_SQ1 = new Int32Array(2800), Z_SQ2 = new Int32Array(2800);
var Z_HD1 = new Int32Array(280), Z_HD2 = new Int32Array(280);
var Z_TURN1 = 0, Z_TURN2 = 0;
(function () {
  var s1 = 0x12345678, s2 = 0x9abcdef1;
  function rng() {
    s1 ^= s1 << 13; s1 ^= s1 >>> 17; s1 ^= s1 << 5;
    s2 = (Math.imul ? Math.imul(s2, 1664525) : (s2 * 1664525)) + 1013904223 | 0;
    return (s1 ^ s2) | 0;
  }
  for (var i = 0; i < 2800; i++) { Z_SQ1[i] = rng(); Z_SQ2[i] = rng(); }
  for (var j = 0; j < 280; j++) { Z_HD1[j] = rng(); Z_HD2[j] = rng(); }
  Z_TURN1 = rng(); Z_TURN2 = rng();
})();

var TT_SIZE = 1 << 17, TT_MASK = TT_SIZE - 1;
var TT_K1 = new Int32Array(TT_SIZE), TT_K2 = new Int32Array(TT_SIZE);
var TT_VAL = new Int16Array(TT_SIZE), TT_DEPTH = new Int8Array(TT_SIZE);
var TT_FLAG = new Uint8Array(TT_SIZE), TT_MOVE = new Int32Array(TT_SIZE);
var KILLER1 = new Int32Array(64), KILLER2 = new Int32Array(64);
var HIST = new Int32Array(2800);

function opp(s) { return s === 'SENTE' ? 'GOTE' : 'SENTE'; }

function moveKey(mv) {
  if (mv.mk) return mv.mk;
  if (mv.isDrop) return (1 << 17) | (PIECE_IDX[mv.piece] << 8) | (mv.to[0] << 4) | mv.to[1];
  return (mv.from[0] << 12) | (mv.from[1] << 8) | (mv.to[0] << 4) | mv.to[1] | (mv.promote ? 0x10000 : 0);
}

/* ---- flat attack detection on shared board SB (mirrors isSquareAttackedBy) ---- */
function sbAttacked(tc, tr, attacker) {
  var dir = attacker === 'SENTE' ? -1 : 1;
  var revDir = -dir;
  var p, c, r;

  var fuRow = tr + revDir;
  if (fuRow >= 1 && fuRow <= 9) {
    p = SB[fuRow][tc];
    if (p && p.owner === attacker && p.type === 'FU') return true;
  }

  var keRow = tr + revDir * 2;
  if (keRow >= 1 && keRow <= 9) {
    if (tc - 1 >= 1) { p = SB[keRow][tc - 1]; if (p && p.owner === attacker && p.type === 'KE') return true; }
    if (tc + 1 <= 9) { p = SB[keRow][tc + 1]; if (p && p.owner === attacker && p.type === 'KE') return true; }
  }

  for (var dr = -1; dr <= 1; dr++) {
    var nr = tr + dr;
    if (nr < 1 || nr > 9) continue;
    for (var dc = -1; dc <= 1; dc++) {
      if (dr === 0 && dc === 0) continue;
      var nc = tc + dc;
      if (nc < 1 || nc > 9) continue;
      p = SB[nr][nc];
      if (!p || p.owner !== attacker) continue;
      var pt = p.type;
      if (pt === 'OU' || pt === 'UM' || pt === 'RY') return true;
      var mdr = -dr;
      if (IS_GOLD[pt]) {
        if (mdr === dir || (mdr === 0 && (dc === 1 || dc === -1)) || (mdr === revDir && dc === 0)) return true;
      } else if (pt === 'GI') {
        if (mdr === dir || (mdr === revDir && (dc === 1 || dc === -1))) return true;
      }
    }
  }

  /* Orthogonal rays: up, down, left, right */
  r = tr - 1; while (r >= 1) { p = SB[r][tc]; if (p) { if (p.owner === attacker && (p.type === 'HI' || p.type === 'RY' || (p.type === 'KY' && revDir === -1))) return true; break; } r--; }
  r = tr + 1; while (r <= 9) { p = SB[r][tc]; if (p) { if (p.owner === attacker && (p.type === 'HI' || p.type === 'RY' || (p.type === 'KY' && revDir === 1))) return true; break; } r++; }
  c = tc - 1; while (c >= 1) { p = SB[tr][c]; if (p) { if (p.owner === attacker && (p.type === 'HI' || p.type === 'RY')) return true; break; } c--; }
  c = tc + 1; while (c <= 9) { p = SB[tr][c]; if (p) { if (p.owner === attacker && (p.type === 'HI' || p.type === 'RY')) return true; break; } c++; }

  /* Diagonal rays */
  c = tc - 1; r = tr - 1; while (c >= 1 && r >= 1) { p = SB[r][c]; if (p) { if (p.owner === attacker && (p.type === 'KA' || p.type === 'UM')) return true; break; } c--; r--; }
  c = tc + 1; r = tr - 1; while (c <= 9 && r >= 1) { p = SB[r][c]; if (p) { if (p.owner === attacker && (p.type === 'KA' || p.type === 'UM')) return true; break; } c++; r--; }
  c = tc - 1; r = tr + 1; while (c >= 1 && r <= 9) { p = SB[r][c]; if (p) { if (p.owner === attacker && (p.type === 'KA' || p.type === 'UM')) return true; break; } c--; r++; }
  c = tc + 1; r = tr + 1; while (c <= 9 && r <= 9) { p = SB[r][c]; if (p) { if (p.owner === attacker && (p.type === 'KA' || p.type === 'UM')) return true; break; } c++; r++; }

  return false;
}

function sbInCheck(owner) {
  if (owner === 'SENTE') return KS_C > 0 && sbAttacked(KS_C, KS_R, 'GOTE');
  return KG_C > 0 && sbAttacked(KG_C, KG_R, 'SENTE');
}

/* ---- in-place board/hand simulation (with Zobrist & king tracking) ---- */
function sbApply(mv) {
  var owner = TN, oi = owner === 'SENTE' ? 0 : 1, tc = mv.to[0], tr = mv.to[1];
  var toSq = tr * 10 + tc;
  var oh1 = H1, oh2 = H2;
  H1 ^= Z_TURN1; H2 ^= Z_TURN2;
  if (mv.isDrop) {
    var baseType = UNPROMOTE_MAP[mv.piece] || mv.piece;
    var bi = PIECE_IDX[baseType], hi = HAND_IDX[baseType];
    var cnt = HB[owner][baseType] || 0;
    if (cnt > 0) {
      var hBase = (oi * 7 + hi) * 20;
      H1 ^= Z_HD1[hBase + cnt]; H2 ^= Z_HD2[hBase + cnt];
      HB[owner][baseType] = cnt - 1;
      H1 ^= Z_HD1[hBase + cnt - 1]; H2 ^= Z_HD2[hBase + cnt - 1];
    }
    var ex = SB[tr][tc];
    var capAdd = null;
    if (ex && ex.owner !== owner) {
      var ei = PIECE_IDX[ex.type], eoi = 1 - oi;
      H1 ^= Z_SQ1[(eoi * 14 + ei) * 100 + toSq]; H2 ^= Z_SQ2[(eoi * 14 + ei) * 100 + toSq];
      var cb = UNPROMOTE_MAP[ex.type];
      if (cb && cb !== 'OU') {
        var chi = HAND_IDX[cb], ccnt = HB[owner][cb] || 0, chBase = (oi * 7 + chi) * 20;
        H1 ^= Z_HD1[chBase + ccnt]; H2 ^= Z_HD2[chBase + ccnt];
        HB[owner][cb] = ccnt + 1; capAdd = cb;
        H1 ^= Z_HD1[chBase + ccnt + 1]; H2 ^= Z_HD2[chBase + ccnt + 1];
      }
    }
    SB[tr][tc] = { owner: owner, type: baseType };
    H1 ^= Z_SQ1[(oi * 14 + bi) * 100 + toSq]; H2 ^= Z_SQ2[(oi * 14 + bi) * 100 + toSq];
    UNDO.push({ drop: true, owner: owner, toC: tc, toR: tr, before: ex, pieceBase: baseType, handCap: capAdd, h1: oh1, h2: oh2 });
    TN = opp(owner);
    return;
  }
  var fc = mv.from[0], fr = mv.from[1], fromSq = fr * 10 + fc;
  var p = SB[fr][fc];
  if (!p || p.owner !== owner) { UNDO.push({ no: true, owner: owner, h1: oh1, h2: oh2 }); TN = opp(owner); return; }
  var oldIdx = PIECE_IDX[p.type];
  H1 ^= Z_SQ1[(oi * 14 + oldIdx) * 100 + fromSq]; H2 ^= Z_SQ2[(oi * 14 + oldIdx) * 100 + fromSq];
  var tgt = SB[tr][tc];
  var handCap = null;
  if (tgt && tgt.owner !== owner) {
    var ti = PIECE_IDX[tgt.type], eoi2 = 1 - oi;
    H1 ^= Z_SQ1[(eoi2 * 14 + ti) * 100 + toSq]; H2 ^= Z_SQ2[(eoi2 * 14 + ti) * 100 + toSq];
    var cb2 = UNPROMOTE_MAP[tgt.type];
    if (cb2 && cb2 !== 'OU') {
      var chi2 = HAND_IDX[cb2], ccnt2 = HB[owner][cb2] || 0, chBase2 = (oi * 7 + chi2) * 20;
      H1 ^= Z_HD1[chBase2 + ccnt2]; H2 ^= Z_HD2[chBase2 + ccnt2];
      HB[owner][cb2] = ccnt2 + 1; handCap = cb2;
      H1 ^= Z_HD1[chBase2 + ccnt2 + 1]; H2 ^= Z_HD2[chBase2 + ccnt2 + 1];
    }
  }
  SB[fr][fc] = null;
  var ft = mv.promote ? (PROMOTE_MAP[p.type] || p.type) : p.type;
  var fi = PIECE_IDX[ft];
  SB[tr][tc] = { owner: owner, type: ft };
  H1 ^= Z_SQ1[(oi * 14 + fi) * 100 + toSq]; H2 ^= Z_SQ2[(oi * 14 + fi) * 100 + toSq];
  var wasKing = (p.type === 'OU');
  if (wasKing) { if (owner === 'SENTE') { KS_C = tc; KS_R = tr; } else { KG_C = tc; KG_R = tr; } }
  UNDO.push({ drop: false, owner: owner, src: p, before: tgt, fromC: fc, fromR: fr, toC: tc, toR: tr, handCap: handCap, wasKing: wasKing, h1: oh1, h2: oh2 });
  TN = opp(owner);
}

function sbUndo() {
  var u = UNDO.pop();
  if (!u) return;
  TN = opp(TN);
  H1 = u.h1; H2 = u.h2;
  if (u.no) return;
  if (u.drop) {
    SB[u.toR][u.toC] = u.before || null;
    HB[u.owner][u.pieceBase] += 1;
    if (u.handCap) HB[u.owner][u.handCap] -= 1;
    return;
  }
  SB[u.toR][u.toC] = u.before || null;
  SB[u.fromR][u.fromC] = u.src;
  if (u.handCap) HB[u.owner][u.handCap] -= 1;
  if (u.wasKing) { if (u.owner === 'SENTE') { KS_C = u.fromC; KS_R = u.fromR; } else { KG_C = u.fromC; KG_R = u.fromR; } }
}

/* ---- shared view + Zobrist init ---- */
function setupSearch(state) {
  SB = []; KS_C = 0; KS_R = 0; KG_C = 0; KG_R = 0; H1 = 0; H2 = 0;
  for (var r = 0; r <= 10; r++) { var row = new Array(11); for (var c = 0; c <= 10; c++) row[c] = null; SB[r] = row; }
  var b = state.board;
  for (var r2 = 1; r2 <= 9; r2++) {
    for (var c2 = 1; c2 <= 9; c2++) {
      var p = b[r2][c2];
      if (!p) continue;
      SB[r2][c2] = p;
      var oi = p.owner === 'SENTE' ? 0 : 1, pi = PIECE_IDX[p.type], sq = r2 * 10 + c2;
      H1 ^= Z_SQ1[(oi * 14 + pi) * 100 + sq]; H2 ^= Z_SQ2[(oi * 14 + pi) * 100 + sq];
      if (p.type === 'OU') { if (p.owner === 'SENTE') { KS_C = c2; KS_R = r2; } else { KG_C = c2; KG_R = r2; } }
    }
  }
  HB = { SENTE: {}, GOTE: {} };
  var hs = state.hands || {};
  for (var oi2 = 0; oi2 < 2; oi2++) {
    var o = oi2 === 0 ? 'SENTE' : 'GOTE';
    var h = hs[o] || {};
    for (var hi2 = 0; hi2 < HAND_ORDER.length; hi2++) {
      var t = HAND_ORDER[hi2];
      var cnt = h[t] || 0;
      HB[o][t] = cnt;
      var idx = (oi2 * 7 + HAND_IDX[t]) * 20 + cnt;
      H1 ^= Z_HD1[idx]; H2 ^= Z_HD2[idx];
    }
  }
  V.board = SB; V.hands = HB;
  TN = state.turn || 'SENTE';
  if (TN === 'GOTE') { H1 ^= Z_TURN1; H2 ^= Z_TURN2; }
}

/* ---- closure-free fast move generator on SB ---- */
function fgAdd(pseudo, owner, prefix, capturesOnly, fc, fr, tc, tr, pieceType) {
  var target = SB[tr][tc];
  if (target && target.owner === owner) return;
  var canPromo = canPromoteMove(pieceType, owner, fr, tr);
  var mustPromo = mustPromoteMove(pieceType, owner, tr);
  if (capturesOnly && !target && !canPromo) return;
  var capType = target ? target.type : null;
  var baseLabel = prefix + NUM_TO_ZENKAKU[tc] + NUM_TO_KANJI_ROW[tr] + PIECE_NAMES[pieceType];
  var baseMk = (fc << 12) | (fr << 8) | (tc << 4) | tr;
  if (canPromo) pseudo.push({ owner: owner, from: [fc, fr], to: [tc, tr], piece: pieceType, promote: true, isDrop: false, captured: capType, label: baseLabel + '成', mk: baseMk | 0x10000 });
  if (!mustPromo) pseudo.push({ owner: owner, from: [fc, fr], to: [tc, tr], piece: pieceType, promote: false, isDrop: false, captured: capType, label: canPromo ? baseLabel + '不成' : baseLabel, mk: baseMk });
}

function fgSlide(pseudo, owner, prefix, capturesOnly, fc, fr, dc, dr, pieceType) {
  var nc = fc + dc, nr = fr + dr;
  while (nc >= 1 && nc <= 9 && nr >= 1 && nr <= 9) {
    var occ = SB[nr][nc];
    if (!occ) fgAdd(pseudo, owner, prefix, capturesOnly, fc, fr, nc, nr, pieceType);
    else { if (occ.owner !== owner) fgAdd(pseudo, owner, prefix, capturesOnly, fc, fr, nc, nr, pieceType); break; }
    nc += dc; nr += dr;
  }
}

function fastGen(owner, capturesOnly) {
  var pseudo = [];
  var dir = owner === 'SENTE' ? -1 : 1;
  var opponent = owner === 'SENTE' ? 'GOTE' : 'SENTE';
  var prefix = owner === 'SENTE' ? '▲' : '△';
  var nc, nr;

  for (var r = 1; r <= 9; r++) {
    for (var c = 1; c <= 9; c++) {
      var p = SB[r][c];
      if (!p || p.owner !== owner) continue;
      var pt = p.type;
      switch (pt) {
        case 'FU':
          nr = r + dir;
          if (nr >= 1 && nr <= 9) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c, nr, 'FU');
          break;
        case 'KY':
          fgSlide(pseudo, owner, prefix, capturesOnly, c, r, 0, dir, 'KY');
          break;
        case 'KE':
          nr = r + 2 * dir;
          if (nr >= 1 && nr <= 9) {
            if (c - 1 >= 1) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c - 1, nr, 'KE');
            if (c + 1 <= 9) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c + 1, nr, 'KE');
          }
          break;
        case 'GI':
          nr = r + dir;
          if (nr >= 1 && nr <= 9) {
            if (c - 1 >= 1) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c - 1, nr, 'GI');
            fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c, nr, 'GI');
            if (c + 1 <= 9) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c + 1, nr, 'GI');
          }
          nr = r - dir;
          if (nr >= 1 && nr <= 9) {
            if (c - 1 >= 1) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c - 1, nr, 'GI');
            if (c + 1 <= 9) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c + 1, nr, 'GI');
          }
          break;
        case 'KI': case 'TO': case 'NY': case 'NK': case 'NG':
          nr = r + dir;
          if (nr >= 1 && nr <= 9) {
            if (c - 1 >= 1) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c - 1, nr, pt);
            fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c, nr, pt);
            if (c + 1 <= 9) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c + 1, nr, pt);
          }
          if (c - 1 >= 1) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c - 1, r, pt);
          if (c + 1 <= 9) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c + 1, r, pt);
          nr = r - dir;
          if (nr >= 1 && nr <= 9) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c, nr, pt);
          break;
        case 'OU':
          for (var dr = -1; dr <= 1; dr++) {
            nr = r + dr;
            if (nr < 1 || nr > 9) continue;
            for (var dc = -1; dc <= 1; dc++) {
              if (dr === 0 && dc === 0) continue;
              nc = c + dc;
              if (nc >= 1 && nc <= 9) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, nc, nr, 'OU');
            }
          }
          break;
        case 'KA':
          fgSlide(pseudo, owner, prefix, capturesOnly, c, r, -1, -1, 'KA');
          fgSlide(pseudo, owner, prefix, capturesOnly, c, r, 1, -1, 'KA');
          fgSlide(pseudo, owner, prefix, capturesOnly, c, r, -1, 1, 'KA');
          fgSlide(pseudo, owner, prefix, capturesOnly, c, r, 1, 1, 'KA');
          break;
        case 'HI':
          fgSlide(pseudo, owner, prefix, capturesOnly, c, r, 0, -1, 'HI');
          fgSlide(pseudo, owner, prefix, capturesOnly, c, r, 0, 1, 'HI');
          fgSlide(pseudo, owner, prefix, capturesOnly, c, r, -1, 0, 'HI');
          fgSlide(pseudo, owner, prefix, capturesOnly, c, r, 1, 0, 'HI');
          break;
        case 'UM':
          fgSlide(pseudo, owner, prefix, capturesOnly, c, r, -1, -1, 'UM');
          fgSlide(pseudo, owner, prefix, capturesOnly, c, r, 1, -1, 'UM');
          fgSlide(pseudo, owner, prefix, capturesOnly, c, r, -1, 1, 'UM');
          fgSlide(pseudo, owner, prefix, capturesOnly, c, r, 1, 1, 'UM');
          if (r - 1 >= 1) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c, r - 1, 'UM');
          if (r + 1 <= 9) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c, r + 1, 'UM');
          if (c - 1 >= 1) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c - 1, r, 'UM');
          if (c + 1 <= 9) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c + 1, r, 'UM');
          break;
        case 'RY':
          fgSlide(pseudo, owner, prefix, capturesOnly, c, r, 0, -1, 'RY');
          fgSlide(pseudo, owner, prefix, capturesOnly, c, r, 0, 1, 'RY');
          fgSlide(pseudo, owner, prefix, capturesOnly, c, r, -1, 0, 'RY');
          fgSlide(pseudo, owner, prefix, capturesOnly, c, r, 1, 0, 'RY');
          if (c - 1 >= 1 && r - 1 >= 1) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c - 1, r - 1, 'RY');
          if (c + 1 <= 9 && r - 1 >= 1) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c + 1, r - 1, 'RY');
          if (c - 1 >= 1 && r + 1 <= 9) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c - 1, r + 1, 'RY');
          if (c + 1 <= 9 && r + 1 <= 9) fgAdd(pseudo, owner, prefix, capturesOnly, c, r, c + 1, r + 1, 'RY');
          break;
      }
    }
  }

  /* ---- drops ---- */
  if (!capturesOnly) {
    var pawnMask = 0;
    for (var dr2 = 1; dr2 <= 9; dr2++) {
      for (var dc2 = 1; dc2 <= 9; dc2++) {
        var pf = SB[dr2][dc2];
        if (pf && pf.owner === owner && pf.type === 'FU') pawnMask |= (1 << dc2);
      }
    }
    var hOwner = HB[owner];
    for (var ho = 0; ho < HAND_ORDER.length; ho++) {
      var pieceType = HAND_ORDER[ho];
      if ((hOwner[pieceType] || 0) <= 0) continue;
      var pIdx = PIECE_IDX[pieceType];
      for (var r2 = 1; r2 <= 9; r2++) {
        if ((pieceType === 'FU' || pieceType === 'KY') && ((owner === 'SENTE' && r2 === 1) || (owner === 'GOTE' && r2 === 9))) continue;
        if (pieceType === 'KE' && ((owner === 'SENTE' && r2 <= 2) || (owner === 'GOTE' && r2 >= 8))) continue;
        for (var c2 = 1; c2 <= 9; c2++) {
          if (SB[r2][c2] !== null) continue;
          if (pieceType === 'FU' && (pawnMask & (1 << c2))) continue;
          pseudo.push({ owner: owner, from: null, to: [c2, r2], piece: pieceType, promote: false, isDrop: true, captured: null, label: prefix + NUM_TO_ZENKAKU[c2] + NUM_TO_KANJI_ROW[r2] + PIECE_NAMES[pieceType] + '打', mk: (1 << 17) | (pIdx << 8) | (c2 << 4) | r2 });
        }
      }
    }
  }

  /* ---- legality filter (uses sbInCheck instead of 81-square scan) ---- */
  var legal = [];
  for (var li = 0; li < pseudo.length; li++) {
    var mv = pseudo[li];
    sbApply(mv);
    if (sbInCheck(owner)) { sbUndo(); continue; }
    if (mv.isDrop && mv.piece === 'FU') {
      var frontRow = mv.to[1] + dir;
      if (frontRow >= 1 && frontRow <= 9) {
        var frontPiece = SB[frontRow][mv.to[0]];
        if (frontPiece && frontPiece.owner === opponent && frontPiece.type === 'OU') {
          if (fastGen(opponent, false).length === 0) { sbUndo(); continue; }
        }
      }
    }
    sbUndo();
    legal.push(mv);
  }
  return legal;
}

/* ---- fast static evaluator on SB/HB (exact parity with evaluateStatic) ---- */
function sbRayCount(col, row, dc, dr) {
  var cnt = 0, c = col + dc, r = row + dr;
  while (c >= 1 && c <= 9 && r >= 1 && r <= 9) {
    cnt++;
    if (SB[r][c] !== null) break;
    c += dc; r += dr;
  }
  return cnt;
}

function sbCountAttacks(col, row, pt, dir) {
  var a = 0, nr;
  switch (pt) {
    case 'FU': if (row + dir >= 1 && row + dir <= 9) a = 1; break;
    case 'KY': a = sbRayCount(col, row, 0, dir); break;
    case 'KE':
      nr = row + dir * 2;
      if (nr >= 1 && nr <= 9) { if (col - 1 >= 1) a++; if (col + 1 <= 9) a++; }
      break;
    case 'GI':
      nr = row + dir;
      if (nr >= 1 && nr <= 9) { if (col - 1 >= 1) a++; a++; if (col + 1 <= 9) a++; }
      nr = row - dir;
      if (nr >= 1 && nr <= 9) { if (col - 1 >= 1) a++; if (col + 1 <= 9) a++; }
      break;
    case 'KI': case 'TO': case 'NY': case 'NK': case 'NG':
      nr = row + dir;
      if (nr >= 1 && nr <= 9) { if (col - 1 >= 1) a++; a++; if (col + 1 <= 9) a++; }
      if (col - 1 >= 1) a++;
      if (col + 1 <= 9) a++;
      if (row - dir >= 1 && row - dir <= 9) a++;
      break;
    case 'KA':
      a = sbRayCount(col, row, -1, -1) + sbRayCount(col, row, 1, -1) + sbRayCount(col, row, -1, 1) + sbRayCount(col, row, 1, 1);
      break;
    case 'HI':
      a = sbRayCount(col, row, 0, -1) + sbRayCount(col, row, 0, 1) + sbRayCount(col, row, -1, 0) + sbRayCount(col, row, 1, 0);
      break;
    case 'UM':
    case 'RY':
      a = sbRayCount(col, row, -1, -1) + sbRayCount(col, row, 1, -1) + sbRayCount(col, row, -1, 1) + sbRayCount(col, row, 1, 1) +
          sbRayCount(col, row, 0, -1) + sbRayCount(col, row, 0, 1) + sbRayCount(col, row, -1, 0) + sbRayCount(col, row, 1, 0);
      break;
  }
  return a;
}

function sbKingSafety(kc, kr, owner) {
  if (kc <= 0) return 0;
  var safety = 0, enemy = owner === 'SENTE' ? 'GOTE' : 'SENTE';
  for (var dr = -2; dr <= 2; dr++) {
    var nr = kr + dr;
    if (nr < 1 || nr > 9) continue;
    var adr = dr < 0 ? -dr : dr;
    for (var dc = -2; dc <= 2; dc++) {
      if (dr === 0 && dc === 0) continue;
      var nc = kc + dc;
      if (nc < 1 || nc > 9) continue;
      var p = SB[nr][nc];
      if (!p) continue;
      var adc = dc < 0 ? -dc : dc;
      var dist = adc > adr ? adc : adr;
      var pt = p.type;
      if (p.owner === owner) {
        if (pt === 'KI' || pt === 'GI' || pt === 'NG' || pt === 'TO') safety += (dist === 1 ? 68 : 24);
      } else {
        if (pt === 'RY' || pt === 'UM') safety -= (dist === 1 ? 215 : 105);
        else if (pt === 'HI' || pt === 'KA' || pt === 'KI' || pt === 'GI' || pt === 'TO' || pt === 'NG' || pt === 'NK' || pt === 'NY') safety -= (dist === 1 ? 120 : 50);
        else if ((pt === 'KE' || pt === 'FU') && dist === 1) safety -= 55;
      }
    }
  }
  var esc = 0;
  for (var dr2 = -1; dr2 <= 1; dr2++) {
    var nr2 = kr + dr2;
    if (nr2 < 1 || nr2 > 9) continue;
    for (var dc2 = -1; dc2 <= 1; dc2++) {
      if (dr2 === 0 && dc2 === 0) continue;
      var nc2 = kc + dc2;
      if (nc2 < 1 || nc2 > 9) continue;
      var occ = SB[nr2][nc2];
      if ((!occ || occ.owner !== owner) && !sbAttacked(nc2, nr2, enemy)) esc++;
    }
  }
  return safety + esc * 18;
}

function sbEval() {
  var score = 0;
  for (var r = 1; r <= 9; r++) {
    for (var c = 1; c <= 9; c++) {
      var p = SB[r][c];
      if (!p) continue;
      var pt = p.type;
      if (pt === 'OU') {
        score += (p.owner === 'SENTE' ? getPstBonus('OU', 'SENTE', c, r) : -getPstBonus('OU', 'GOTE', c, r));
        continue;
      }
      var enemy = p.owner === 'SENTE' ? 'GOTE' : 'SENTE';
      var dir = p.owner === 'SENTE' ? -1 : 1;
      var val = (PIECE_BASE_VALUES[pt] || 0) + getPstBonus(pt, p.owner, c, r);
      val += sbCountAttacks(c, r, pt, dir) * (IS_MAJOR[pt] ? 11 : 6);
      if (sbAttacked(c, r, enemy) && !sbAttacked(c, r, p.owner)) val -= HANG_PEN[pt];
      score += (p.owner === 'SENTE' ? val : -val);
    }
  }
  for (var ho = 0; ho < HAND_ORDER.length; ho++) {
    var ht = HAND_ORDER[ho], hv = HAND_PIECE_VALUES[ht] || 0;
    score += ((HB.SENTE[ht] || 0) - (HB.GOTE[ht] || 0)) * hv;
  }
  score += sbKingSafety(KS_C, KS_R, 'SENTE') - sbKingSafety(KG_C, KG_R, 'GOTE');
  var out = Math.round(score);
  return out > 3500 ? 3500 : (out < -3500 ? -3500 : out);
}

/* ---- triangular PV buffer ---- */
var PV_STR = new Array(4096);
var PV_LEN = new Int32Array(64);

/* ---- quiescence search on shared board ---- */
function sbQuiescence(alpha, beta, qDepth) {
  if ((++NODES & 1023) === 0 && performance.now() > DEADLINE) { ABORTED = true; return 0; }
  if (ABORTED) return 0;

  var raw = sbEval();
  var standPat = TN === 'SENTE' ? raw : -raw;
  if (standPat >= beta) return beta;
  if (standPat > alpha) alpha = standPat;
  if (qDepth <= 0) return alpha;

  var capMoves = fastGen(TN, true);
  var n = capMoves.length;
  if (n > 1) {
    for (var j = 0; j < n; j++) {
      var cm = capMoves[j];
      cm.ord = (cm.captured ? (PIECE_BASE_VALUES[cm.captured] || 100) * 10 - (PIECE_BASE_VALUES[cm.piece] || 100) : 0) + (cm.promote ? 360 : 0);
    }
    capMoves.sort(function (a, b) { return b.ord - a.ord; });
  }

  for (var i = 0; i < n; i++) {
    sbApply(capMoves[i]);
    var score = -sbQuiescence(-beta, -alpha, qDepth - 1);
    sbUndo();
    if (ABORTED) return 0;
    if (score >= beta) return beta;
    if (score > alpha) alpha = score;
  }
  return alpha;
}

/* ---- alpha-beta with TT, PVS, NMP, LMR, killer & history ---- */
function sbAlphaBeta(depth, alpha, beta, ply, allowNull) {
  if (ply < 64) PV_LEN[ply] = ply;
  if ((++NODES & 1023) === 0 && performance.now() > DEADLINE) { ABORTED = true; return 0; }
  if (ABORTED) return 0;

  var inCheck = sbInCheck(TN);
  if (depth <= 0 && inCheck && ply < 20) depth = 1;
  if (depth <= 0) return sbQuiescence(alpha, beta, 3);

  var isPV = (beta - alpha > 1);
  var ttIdx = (H1 ^ H2) & TT_MASK;
  var ttMove = 0;
  if (TT_K1[ttIdx] === H1 && TT_K2[ttIdx] === H2) {
    ttMove = TT_MOVE[ttIdx];
    if (!isPV && TT_DEPTH[ttIdx] >= depth) {
      var ttVal = TT_VAL[ttIdx];
      if (ttVal > -3000 && ttVal < 3000) {
        var ttFlag = TT_FLAG[ttIdx];
        if (ttFlag === 1) return ttVal;
        if (ttFlag === 2 && ttVal >= beta) return ttVal;
        if (ttFlag === 3 && ttVal <= alpha) return ttVal;
      }
    }
  }

  /* Null-Move Pruning */
  if (!inCheck && !isPV && allowNull && depth >= 3 && beta < 3000 && alpha > -3000) {
    TN = opp(TN); H1 ^= Z_TURN1; H2 ^= Z_TURN2;
    var R = depth >= 6 ? 3 : 2;
    var nullSc = -sbAlphaBeta(depth - 1 - R, -beta, -beta + 1, ply + 1, false);
    TN = opp(TN); H1 ^= Z_TURN1; H2 ^= Z_TURN2;
    if (ABORTED) return 0;
    if (nullSc >= beta) return beta;
  }

  var moves = fastGen(TN, false);
  var nMoves = moves.length;
  if (nMoves === 0) {
    return -3200 - depth * 50;
  }

  var k1 = KILLER1[ply], k2 = KILLER2[ply];
  var oi = TN === 'SENTE' ? 0 : 1;
  for (var m = 0; m < nMoves; m++) {
    var mm = moves[m], s = 0;
    if (mm.mk === ttMove) s = 1000000;
    else if (mm.captured) s = 100000 + (PIECE_BASE_VALUES[mm.captured] || 100) * 10 - (PIECE_BASE_VALUES[mm.piece] || 100) + (mm.promote ? 360 : 0);
    else if (mm.promote) s = 50000;
    else if (mm.mk === k1) s = 40000;
    else if (mm.mk === k2) s = 30000;
    else s = HIST[(oi * 14 + PIECE_IDX[mm.piece]) * 100 + mm.to[1] * 10 + mm.to[0]] + (mm.isDrop ? 35 : 0);
    mm.ord = s;
  }
  moves.sort(function (a, b) { return b.ord - a.ord; });

  var origAlpha = alpha, bestScore = -4000, bestMk = 0;
  for (var i = 0; i < nMoves; i++) {
    var mv = moves[i];
    sbApply(mv);
    var sc;
    if (i === 0) {
      sc = -sbAlphaBeta(depth - 1, -beta, -alpha, ply + 1, true);
    } else {
      var red = 0;
      if (depth >= 3 && i >= 3 && !mv.captured && !mv.promote && !inCheck && mv.mk !== k1 && mv.mk !== k2 && !sbInCheck(TN)) {
        red = (depth >= 6 && i >= 8) ? 2 : 1;
      }
      sc = -sbAlphaBeta(depth - 1 - red, -alpha - 1, -alpha, ply + 1, true);
      if (!ABORTED && red > 0 && sc > alpha) {
        sc = -sbAlphaBeta(depth - 1, -alpha - 1, -alpha, ply + 1, true);
      }
      if (!ABORTED && sc > alpha && sc < beta) {
        sc = -sbAlphaBeta(depth - 1, -beta, -alpha, ply + 1, true);
      }
    }
    sbUndo();
    if (ABORTED) return 0;

    if (sc > bestScore) {
      bestScore = sc;
      bestMk = mv.mk;
      if (sc > alpha) {
        alpha = sc;
        if (ply < 63) {
          PV_STR[ply * 64 + ply] = mv.label;
          var clen = PV_LEN[ply + 1];
          for (var pi = ply + 1; pi < clen; pi++) PV_STR[ply * 64 + pi] = PV_STR[(ply + 1) * 64 + pi];
          PV_LEN[ply] = clen;
        }
        if (alpha >= beta) {
          if (!mv.captured && ply < 64) {
            if (KILLER1[ply] !== mv.mk) { KILLER2[ply] = KILLER1[ply]; KILLER1[ply] = mv.mk; }
            var hIdx = (oi * 14 + PIECE_IDX[mv.piece]) * 100 + mv.to[1] * 10 + mv.to[0];
            HIST[hIdx] += depth * depth;
            if (HIST[hIdx] > 25000) HIST[hIdx] = 25000;
          }
          break;
        }
      }
    }
  }

  /* Store in TT (always save bestMk; skip score bounds for mate scores to preserve exact distance) */
  if (TT_DEPTH[ttIdx] <= depth || TT_K1[ttIdx] !== H1 || TT_K2[ttIdx] !== H2) {
    TT_K1[ttIdx] = H1; TT_K2[ttIdx] = H2; TT_MOVE[ttIdx] = bestMk;
    if (bestScore > -3000 && bestScore < 3000) {
      TT_DEPTH[ttIdx] = depth;
      TT_VAL[ttIdx] = bestScore;
      TT_FLAG[ttIdx] = bestScore <= origAlpha ? 3 : (bestScore >= beta ? 2 : 1);
    } else {
      TT_DEPTH[ttIdx] = 0; TT_FLAG[ttIdx] = 0;
    }
  }
  return bestScore;
}

/* ---- Worker entrypoint (root uses global generateLegalMoves for T4 stub compatibility) ---- */
self.onmessage = function (ev) {
  var d = ev.data || {};
  if (d.cmd !== 'deep') return;
  var t0 = performance.now();
  var deadline = t0 + Math.min(6000, d.budgetMs || 3000);
  DEADLINE = deadline - 30;
  var state = d.state;
  var moves0 = generateLegalMoves(state, state.turn, false);
  if (!moves0.length) {
    self.postMessage({ jobId: d.jobId, result: { bestMoveLabel: null, bestScore: -3200, pv: [], iterations: [], elapsedMs: performance.now() - t0 } });
    return;
  }
  setupSearch(state);
  UNDO = []; NODES = 0; ABORTED = false;
  TT_K1.fill(0); TT_K2.fill(0); TT_DEPTH.fill(0); TT_FLAG.fill(0); TT_MOVE.fill(0);
  KILLER1.fill(0); KILLER2.fill(0); HIST.fill(0);
  for (var k = 0; k < moves0.length; k++) moves0[k].mk = moveKey(moves0[k]);

  var iters = [], bestMv = null, bestPv = [], bestScore = -3200;
  for (var depth = 1; depth <= d.depth; depth++) {
    if (performance.now() > deadline - 80) break;
    var ordered = moves0.slice().sort(function (a, b) { return scoreMoveOrder(b) - scoreMoveOrder(a); });
    if (bestMv) {
      for (var p = 0; p < ordered.length; p++) {
        if (ordered[p].label === bestMv.label) { var x = ordered.splice(p, 1)[0]; ordered.unshift(x); break; }
      }
    }

    var useAsp = (depth >= 4 && bestMv !== null);
    var winA = useAsp ? Math.max(-4000, bestScore - 80) : -4000;
    var winB = useAsp ? Math.min(4000, bestScore + 80) : 4000;
    var iBestMv = null, iBestPv = [], iScore = -4000, limited = false;

    for (var pass = 0; pass < 2; pass++) {
      var alpha = winA, beta = winB;
      iBestMv = null; iBestPv = []; iScore = -4000; limited = false;
      for (var i = 0; i < ordered.length; i++) {
        if (performance.now() > deadline - 80) { limited = true; break; }
        var mv = ordered[i];
        sbApply(mv);
        PV_LEN[1] = 1;
        var sc;
        if (i === 0) {
          sc = -sbAlphaBeta(depth - 1, -beta, -alpha, 1, true);
        } else {
          sc = -sbAlphaBeta(depth - 1, -alpha - 1, -alpha, 1, true);
          if (!ABORTED && sc > alpha && sc < beta) {
            sc = -sbAlphaBeta(depth - 1, -beta, -alpha, 1, true);
          }
        }
        sbUndo();
        if (ABORTED) { limited = true; ABORTED = false; break; }
        if (sc > iScore) {
          iScore = sc;
          iBestMv = mv;
          iBestPv = [mv.label];
          for (var pi = 1; pi < PV_LEN[1]; pi++) iBestPv.push(PV_STR[64 + pi]);
          if (sc > alpha) alpha = sc;
          if (alpha >= beta) break;
        }
      }
      if (limited || !useAsp || (iScore > winA && iScore < winB)) break;
      winA = -4000; winB = 4000;
    }

    iters.push({ depth: depth, score: iBestMv ? iScore : bestScore, timeLimited: limited });
    if (iBestMv && (!limited || !bestMv || iScore > bestScore)) {
      bestMv = iBestMv; bestPv = iBestPv; bestScore = iScore;
    }
    if (limited) break;
  }

  self.postMessage({ jobId: d.jobId, result: {
    bestMoveLabel: bestMv ? bestMv.label : null,
    bestScore: bestScore,
    pv: bestPv,
    iterations: iters,
    elapsedMs: performance.now() - t0
  } });
};`;

  /* ---------------- Worker lifecycle ---------------- */

  function ensureWorker() {
    if (deepWorker) return deepWorker;
    const b = bundle();
    const src = [b.engine, '', '/* --- promotion helpers (hoisted) --- */', b.promo, '', DRIVER].join('\n');
    deepWorker = new Worker(URL.createObjectURL(new Blob([src], { type: 'application/javascript' })));
    deepWorker.onmessage = e => {
      const j = jobs.get(e.data.jobId);
      if (j) { jobs.delete(e.data.jobId); j.resolve(e.data.result || null); }
    };
    return deepWorker;
  }

  /* Asks the Worker for ID search at requested depth, returns best move/PV. */
  function requestDeepSearch(state, opts) {
    const o = opts || {};
    const depth = Math.max(4, Math.min(12, o.depth || 10));
    const budgetMs = Math.max(500, o.budgetMs || 3000);
    ensureWorker();
    return new Promise((resolve, reject) => {
      const jobId = 'j' + Date.now() + Math.random().toString(36).slice(2, 8);
      jobs.set(jobId, { resolve: r => resolve(r), reject: e => reject(e) });
      deepWorker.postMessage({ cmd: 'deep', jobId: jobId, state: JSON.parse(JSON.stringify(state)), depth: depth, budgetMs: budgetMs });
    });
  }

  /* ---------------- Loss criteria grading (synchronous, no Δeval) ---------------- */

  function tally(state, owner) {
    // Top-level `const` in classic scripts live in the global lexical environment, not on `window`.
    const PV = (typeof PIECE_BASE_VALUES !== 'undefined' ? PIECE_BASE_VALUES : {}) || {};
    const HV = (typeof HAND_PIECE_VALUES !== 'undefined' ? HAND_PIECE_VALUES : {}) || {};
    let v = 0;
    for (const row of state.board) for (const p of row) if (p && p.owner === owner) v += PV[p.type] || 0;
    const h = state.hands[owner] || {};
    for (const t in h) v += (HV[t] || 0) * h[t];
    return v;
  }

  /* Net own-side material/hand diff from the mover's move */
  function moverGain(state, move) {
    const apply = window.applyMoveStrict;
    if (!apply || !move) return 0;
    const before = tally(state, state.turn);
    const after = tally(apply(state, move), state.turn);
    return after - before;
  }

  /* Loss-based grading: opponent's best response line (material expectation) + own net gain. */
  function gradeLoss(state, userMove) {
    let gain = 0, refScore = -3200, refLabels = [];
    const apply = window.applyMoveStrict, search = window.searchMultiPV;
    if (apply && userMove) {
      gain = moverGain(state, userMove);
      const stU = apply(state, userMove);
      const cs = search ? search(stU, 3, 1, 200) : [];
      if (cs.length) { refScore = cs[0].score; refLabels = (cs[0].pv || []).slice(0, 4).map(m => m.label); }
    }
    const expectedLoss = Math.max(0, refScore);
    let tier, label;
    if (refScore >= MATE_TH) { tier = 'blunder'; label = '💥 Big blunder - line where mate is allowed'; }
    else if (expectedLoss >= 400) { tier = 'blunder'; label = '🔻 Big blunder - material loss'; }
    else if (expectedLoss >= 220) { tier = 'question'; label = '❓ Questionable move - decline in position'; }
    else if (gain >= LOSS_GOOD && expectedLoss < 150) { tier = 'good'; label = '✨ Good move - lead expansion'; }
    else { tier = 'ok'; label = '👍 Decent move'; }
    return { tier, label, userGain: gain, expectedLoss: refScore >= MATE_TH ? 0 : expectedLoss, refutationLabels: refLabels };
  }

  /* ---------------- 3-layer position judgment (MATE / non-mate win-loss / MATEN) ---------------- */

  async function judgePosition(state, depth) {
    const moves = typeof window.generateLegalMoves === 'function' ? window.generateLegalMoves(state, state.turn, false) : [];
    if (!moves.length && typeof window.isKingInCheck === 'function' && window.isKingInCheck(state.board, state.turn)) {
      return { layer: 'MATE', label: 'Checkmate', detail: 'No legal moves and king is in check', bestScore: null };
    }
    try {
      const r = await requestDeepSearch(state, { depth: depth || 8, budgetMs: 1500 });
      const s = r.bestScore == null ? -3200 : r.bestScore;
      if (s >= MATE_TH) return { layer: 'MATE', label: 'Mate in sight', detail: `Best score +${s} at depth ${r.iterations.length} sees a mate`, bestScore: s };
      if (s > 250) return { layer: 'WIN', label: 'Non-mate advantage', detail: `Advantage for the side to move (+${s})`, bestScore: s };
      if (s < -250) return { layer: 'LOSS', label: 'Non-mate disadvantage', detail: `Disadvantage for the side to move (${s})`, bestScore: s };
      return { layer: 'DRAW', label: 'MATEN / equal position', detail: 'Within ±250, judged as even', bestScore: s };
    } catch (e) {
      return { layer: 'UNKNOWN', label: 'Search failed', detail: String(e), bestScore: null };
    }
  }

  /* ---------------- Multi-PV ambiguity judgment + counter-line display ---------------- */

  function judgeAmbiguity(candidates) {
    if (!candidates || candidates.length < 2) return { ambiguous: false, note: 'Only one candidate' };
    const top = candidates[0], second = candidates[1];
    const gap = Math.abs(top.score - second.score);
    const amb = (Math.abs(top.score) > 120 && gap < Math.max(40, Math.abs(top.score) * 0.35)) ||
                (Math.abs(top.score - second.score) < 40);
    return {
      ambiguous: amb,
      note: amb
        ? 'Top two candidates are nearly equal in strength — there may be multiple reasonable choices. Please verify the opponent\'s counter-attack (counter-line).'
        : 'Clear single-best move tendency (candidate 2 gap ' + (top.score - second.score) + ')',
      topLabel: top.move.label,
      secondLabel: second.move.label,
      gap: top.score - second.score
    };
  }

  /* Returns counter-line after user plays a candidate move (opponent-side ID search). */
  async function refuteLine(stateAfterMove) {
    try {
      const r = await requestDeepSearch(stateAfterMove, { depth: 7, budgetMs: 1200 });
      return { labels: r.pv || [], bestScore: r.bestScore };
    } catch (e) { return { labels: [], bestScore: -3200 }; }
  }

  /* ---------------- export ---------------- */
  window.ShogiAnalysis = Object.freeze({
    requestDeepSearch, judgePosition, gradeLoss, moverGain, judgeAmbiguity, refuteLine,
    MATE_TH, LOSS_GOOD
  });
})();

