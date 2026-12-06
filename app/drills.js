/* =========================================================
 * app/drills.js — 弱点統計 / 停滞盤面検出 / 序盤定石分類 /
 *   4-type drill generation (receiving, siege-break, josei, mate-in-waiting)
 * Exports window.ShogiDrills (IIFE). wire() is called from the inline init.
 * Depends on: window.ShogiAnalysis + inline engine globals
 *   (app.kifData, applyMoveStrict, searchMultiPV, evaluateBoard, cloneState...).
 * NOTE: `app` is a top-level `const` of the inline script; it is only read
 * inside functions that run after the inline script has executed.
 * ========================================================== */
(function () {
  'use strict';

  const LOSS_GOOD = 300;       // own-gain threshold for "good" moves (analysis parity)
  const MATE_TH = 3001;        // >= this is treated as a seen mate line
  const BATCH = 24;            // candidate states screened per idle slice
  const MAX_CARDS = 6;         // drill cards per generated type

  let wired = false;           // listener guard (wire() may be re-entered)
  let scanToken = 0;           // cancels superseded drill scans
  let currentType = null;      // last requested drill type

  const TYPE_DEFS = {
    receiving: { label: '受け方問題', icon: '🛡️', color: 'bg-sky-600', hint: '相手の攻撃を受けて、最善の受け手を指してください' },
    siege:     { label: '包囲崩し',   icon: '⚔️', color: 'bg-amber-600', hint: '有利な局面から優勢を拡大する一手を選んでください' },
    josei:     { label: '序盤定石',   icon: '📖', color: 'bg-indigo-600', hint: '静かな序盤の定石筋。最善手を探してください' },
    mate:      { label: '待ち詰み',   icon: '🚩', color: 'bg-rose-600',  hint: '大石差の局面です。読み筋に詰みがある一手を選んでください' }
  };

  /* ---------- tiny helpers ---------- */

  function esc(s) { return String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;'); }
  function get(id) { return document.getElementById(id); }
  function show(el, on) { if (el) el.classList.toggle('hidden', !on); }
  function setStatus(txt) { const el = get('drillGenStatusText'); if (el) el.textContent = txt; }

  /* signed eval from the side-to-move perspective of kifData.states[i] */
  function evalFor(state, i) {
    const k = app.kifData;
    if (!k || !k.evals || !k.evals[i]) return 0;
    return state.turn === 'SENTE' ? k.evals[i] : -k.evals[i];
  }

  function bandLabel(ply) { // ply = 1-based move number
    if (ply <= 8) return '開局期';
    if (ply <= 20) return '序盤期';
    if (ply <= 35) return '中盤前期';
    if (ply <= 60) return '中盤後期';
    return '終盤期';
  }

  function fmtEval(sc) {
    const v = Math.round(sc);
    return (v >= 0 ? '+' : '') + v;
  }

  /* ---------- synchronous loss-based classifier (mirrors ShogiAnalysis.gradeLoss) ---------- */

  function gradeSync(state, move) {
    let gain = 0, refScore = -3200, tier = 'ok', label = '👍 まずまず';
    const apply = window.applyMoveStrict, search = window.searchMultiPV;
    if (apply && move) {
      // own net material/hand change from the mover's move
      const PV = typeof PIECE_BASE_VALUES !== 'undefined' ? PIECE_BASE_VALUES : {};
      const HV = typeof HAND_PIECE_VALUES !== 'undefined' ? HAND_PIECE_VALUES : {};
      const tallyOf = s => {
        let v = 0;
        for (const row of s.board) for (const p of row) if (p && p.owner === state.turn) v += PV[p.type] || 0;
        const h = s.hands[state.turn] || {};
        for (const t in h) v += (HV[t] || 0) * h[t];
        return v;
      };
      gain = tallyOf(apply(state, move)) - tallyOf(state);
      const cs = search ? search(apply(state, move), 3, 1, 120) : [];
      if (cs.length) refScore = cs[0].score;
    }
    if (refScore >= MATE_TH) { tier = 'blunder'; label = '💥 大損（詰みを見逃した筋）'; }
    else if (Math.max(0, refScore) >= 400) { tier = 'blunder'; label = '🔻 大損（実損が想定より大きい手）'; }
    else if (Math.max(0, refScore) >= 220) { tier = 'question'; label = '❓ 疑問手（形勢劣化）'; }
    else if (gain >= LOSS_GOOD && Math.max(0, refScore) < 150) { tier = 'good'; label = '✨ 好手'; }
    return { tier, label, userGain: gain, expectedLoss: refScore >= MATE_TH ? 0 : Math.max(0, refScore) };
  }

  /* ---------- stagnation (quiet-stretch) detection on evals/moves ---------- */

  function detectStalls() {
    const k = app.kifData;
    if (!k || !k.moves.length) return [];
    const n = k.moves.length;
    const stalls = [];
    let start = null;
    for (let i = 0; i < n; i++) {
      const dEval = Math.abs((k.evals[i + 1] || 0) - (k.evals[i] || 0));
      const quiet = !k.moves[i].captured && !k.moves[i].isDrop && dEval < 15;
      if (quiet && start === null) start = i;
      if (!quiet && start !== null) { // window closes at the move that broke it
        const len = i - start + 1;
        if (len >= 8) stalls.push({ start, end: i, len });
        start = null;
      }
    }
    if (start !== null) {
      const len = n - start + 1;
      if (len >= 8) stalls.push({ start, end: n - 1, len });
    }
    // keep the longest few, non-overlapping
    stalls.sort((a, b) => b.len - a.len);
    const out = [];
    for (const s of stalls) {
      if (out.some(o => !(s.start >= o.end + 2 || o.start >= s.end + 2))) continue;
      out.push(s);
    }
    return out.slice(0, 4);
  }

  /* ---------- opening (josei-ish) classification ---------- */

  function classifyOpening() {
    const k = app.kifData;
    if (!k || !k.moves.length) return null;
    const nOpen = Math.min(8, k.moves.length);
    let quiet = true;
    for (let i = 0; i < nOpen; i++) {
      if (k.moves[i].captured || k.moves[i].isDrop) { quiet = false; break; }
    }
    return quiet
      ? { kind: 'josei', label: '静かな序盤（定石型）' }
      : { kind: 'scramble', label: '序盤から攻め合い（乱戦型）' };
  }

  /* ---------- weakness statistics: move-band × miss-type histogram (chunked) ---------- */

  const BANDS_ORDER = ['開局期', '序盤期', '中盤前期', '中盤後期', '終盤期'];
  let statsToken = 0;              // invalidates superseded chunked computations
  const STATS_CHUNK = 24;          // moves graded per idle slice
  const STATS_LONG = 120;          // above this many moves, stats run in chunks

  function makeEmptyHist() {
    const h = {};
    for (const b of BANDS_ORDER) h[b] = { blunder: 0, question: 0, good: 0, ok: 0, total: 0 };
    return h;
  }

  /* Grade one move and accumulate into hist / worstMoves */
  function gradeMoveInto(k, i, hist, worstMoves) {
    const state = k.states[i], move = k.moves[i];
    if (!state || !move) return false;
    const g = gradeSync(state, move);
    const band = bandLabel(i + 1);
    hist[band][g.tier]++;
    hist[band].total++;
    if (g.tier === 'blunder' || g.tier === 'question') {
      worstMoves.push({ ply: i + 1, label: move.label, band: band, tier: g.tier, loss: g.expectedLoss, gain: g.userGain });
    }
    return true;
  }

  function finalizeStats(hist, worstMoves) {
    let maxTotal = 0;
    for (const b of BANDS_ORDER) maxTotal = Math.max(maxTotal, hist[b].total);
    worstMoves.sort((a, b2) => b2.loss - a.loss);
    return { bandsOrder: BANDS_ORDER, hist: hist, worstMoves: worstMoves.slice(0, 8), maxTotal: maxTotal };
  }

  /* Synchronous core — used only for short games */
  function computeWeaknessStatsSync() {
    const k = app.kifData;
    if (!k || !k.moves.length) return null;
    const hist = makeEmptyHist();
    let worstMoves = [];
    for (let i = 0; i < k.moves.length; i++) gradeMoveInto(k, i, hist, worstMoves);
    return finalizeStats(hist, worstMoves);
  }

  /* Chunked runner for long games: idle slices with a progress line */
  function runChunkedStats(myToken, k) {
    const statsEl = get('weaknessStatsContainer');
    if (!statsEl || !k || !k.moves.length) return;
    const hist = makeEmptyHist();
    let worstMoves = [];
    let cursor = 0;
    const nMoves = k.moves.length;

    const step = () => {
      if (myToken !== statsToken) return;                 // superseded by a newer render
      const end = Math.min(nMoves, cursor + STATS_CHUNK);
      while (cursor < end) {
        gradeMoveInto(k, cursor, hist, worstMoves);
        cursor++;
      }
      if (cursor < nMoves) {
        statsEl.innerHTML = `<p class="text-xs text-stone-500 py-2">⏳ 統計を集計中…（${cursor}/${nMoves}手）</p>`;
        window.requestIdleCallback ? window.requestIdleCallback(step, { timeout: 300 }) : setTimeout(step, 40);
        return;
      }
      renderStatsHtml(finalizeStats(hist, worstMoves));
    };
    step();
  }

  /* Pure renderer for a computed stats object */
  function renderStatsHtml(stats) {
    const statsEl = get('weaknessStatsContainer');
    if (!statsEl || !stats) return;

    let html = '';
    // opening classification badge
    const occ = classifyOpening();
    if (occ) html += `<div class="flex items-center gap-2 mb-1"><span class="text-[10px] px-2 py-0.5 rounded-full font-bold ${occ.kind === 'josei' ? 'bg-indigo-100 text-indigo-700' : 'bg-orange-100 text-orange-700'}">${esc(occ.label)}</span></div>`;

    // band × miss-type histogram
    const bar = (n, color, max) => `<div class="h-2 rounded-full ${color}" style="width:${Math.min(100, Math.round(n / Math.max(1, max) * 100))}%"></div>`;
    html += '<table class="w-full text-[11px] border-collapse"><thead><tr class="text-stone-500 font-bold">' +
      '<th class="text-left py-1 pr-2">手帯</th>' +
      '<th class="py-1">総手</th>' +
      '<th class="py-1 text-rose-600">大損</th>' +
      '<th class="py-1 text-orange-600">疑問手</th>' +
      '<th class="py-1 text-emerald-600">好手</th></tr></thead><tbody>';
    for (const b of stats.bandsOrder) {
      const h = stats.hist[b];
      html += `<tr class="border-b border-stone-100">
        <td class="py-1 pr-2 font-semibold text-stone-700">${b}</td>
        <td class="py-1 text-center text-stone-500">${h.total}</td>
        <td class="py-1"><div class="flex items-center gap-1">${bar(h.blunder, 'bg-rose-400', stats.maxTotal)}<span class="text-rose-700 font-bold">${h.blunder}</span></div></td>
        <td class="py-1"><div class="flex items-center gap-1">${bar(h.question, 'bg-orange-400', stats.maxTotal)}<span class="text-orange-600 font-bold">${h.question}</span></div></td>
        <td class="py-1"><div class="flex items-center gap-1">${bar(h.good, 'bg-emerald-400', stats.maxTotal)}<span class="text-emerald-700 font-bold">${h.good}</span></div></td>
      </tr>`;
    }
    html += '</tbody></table>';

    // worst offenders list
    if (stats.worstMoves.length) {
      html += '<div class="mt-2"><p class="text-[10px] font-bold text-stone-500 mb-1">損が大きい順のミス一覧（見逃し候補）</p>';
      for (const m of stats.worstMoves) {
        const icon = m.tier === 'blunder' ? '💥' : '❓';
        html += `<div class="flex items-center gap-2 px-2 py-0.5 rounded bg-stone-50 text-[11px]">
          <span>${icon}</span><span class="font-semibold text-stone-700">${m.ply}手目 ${esc(m.label)}</span>
          <span class="text-stone-400">${bandLabel(m.ply)}帯</span>
          <span class="ml-auto font-bold ${m.tier === 'blunder' ? 'text-rose-600' : 'text-orange-600'}">${esc(fmtEval(-Math.max(0, m.loss)))}</span>
        </div>`;
      }
      html += '</div>';
    } else {
      html += '<p class="mt-2 text-[11px] text-emerald-600 font-semibold">この対局に大損・疑問手の検出はありません。</p>';
    }

    statsEl.innerHTML = html;
  }

  /* Stagnation (quiet-stretch) detection rendering — cheap, always synchronous */
  function renderStallsHtml(k) {
    const stallEl = get('stallContainer');
    if (!stallEl || !k) return;
    const stalls = detectStalls();
    if (!stalls.length) {
      stallEl.innerHTML = '<p class="text-[11px] text-stone-400">8手以上の停滞区間（無captures・小幅評価振動）は検出されませんでした。</p>';
    } else {
      let sh = '<div class="space-y-1">';
      for (const s of stalls) {
        sh += `<button type="button" data-stall-start="${s.start}" class="stall-jump w-full flex items-center gap-2 px-2 py-1 rounded bg-stone-50 hover:bg-stone-100 text-[11px] text-left transition">
          <span>🕸️</span><span class="font-semibold text-stone-700">${s.start + 1}〜${s.end + 1}手（${s.len}手）の停滞区間</span>
          <span class="ml-auto text-stone-400">Δ評価 ±15以内</span></button>`;
      }
      stallEl.innerHTML = sh + '</div>';
      stallEl.querySelectorAll('.stall-jump').forEach(btn => {
        btn.addEventListener('click', () => {
          const si = Number(btn.getAttribute('data-stall-start'));
          if (window.goToMainMove) window.goToMainMove(Math.min(si, app.kifData.moves.length - 1));
        });
      });
    }
  }

  /* ---------- weakness statistics panel rendering ---------- */

  function renderWeaknessPanel() {
    const statsEl = get('weaknessStatsContainer'), stallEl = get('stallContainer');
    if (!statsEl || !stallEl) return;
    const k = app.kifData;
    if (!k || !k.moves.length) {
      statsEl.innerHTML = '<p class="text-xs text-stone-400">KIFを読み込むと自動集計されます。</p>';
      stallEl.innerHTML = '<p class="text-xs text-stone-400">KIFを読み込むと自動検出されます。</p>';
      return;
    }

    statsToken++;                      // invalidate any in-flight chunked computation
    renderStallsHtml(k);               // cheap, synchronous

    if (k.moves.length > STATS_LONG) {
      statsEl.innerHTML = '<p class="text-xs text-stone-500 py-2">⏳ 統計を集計中…</p>';
      runChunkedStats(statsToken, k);
    } else {
      const stats = computeWeaknessStatsSync();
      if (!stats) {
        statsEl.innerHTML = '<p class="text-xs text-stone-400">統計の計算に失敗しました。</p>';
        return;
      }
      renderStatsHtml(stats);
    }
  }

/* ---------- card rendering (placeholder until async judgment resolves) ---------- */

  function renderCard(seed, def) {
    const turnLabel = seed.state.turn === 'SENTE' ? '▲先手番' : '△後手番';
    const band = bandLabel(seed.stateIdx + 1);
    return `<div class="p-3 rounded-xl border border-stone-200 bg-white shadow-sm space-y-1.5" data-card-stateidx="${seed.stateIdx}">
      <div class="flex items-center gap-2">
        <span class="text-lg">${def.icon}</span>
        <span class="text-xs font-bold text-stone-800">${def.label}</span>
        <span class="text-[10px] px-1.5 py-0.5 rounded-full bg-stone-100 text-stone-600 font-bold">${seed.stateIdx + 1}手目</span>
        <span class="text-[10px] text-stone-400">${band}</span>
        <span class="ml-auto font-mono text-[11px] ${seed.evalS >= 0 ? 'text-emerald-600' : 'text-rose-500'} font-bold">${fmtEval(seed.evalS)}</span>
      </div>
      <p class="text-[11px] text-stone-600 leading-relaxed">${turnLabel}｜${esc(def.hint)}</p>
      ${seed.top ? `<p class="text-[11px] font-mono text-stone-500">浅い読みの最善候補: <span class="font-bold text-stone-700">${esc(seed.top.move.label)}</span> (${fmtEval(seed.top.score)})</p>` : ''}
      <div data-judge-slot class="text-[11px] px-2 py-1 rounded bg-stone-50 text-stone-400">🔍 深読み判定中…（Worker）</div>
    </div>`;
  }

  function renderCards(list, def) {
    const container = get('drillListContainer');
    if (!container) return;
    container.innerHTML = list.map(s => renderCard(s, def)).join('');
  }

  /* ---------- async judgment fill-in (ShogiAnalysis.judgePosition on the Worker) ---------- */

  function judgeAndFill(seeds, typeKey) {
    const def = TYPE_DEFS[typeKey];
    setStatus(`${def.label}を生成中…（Worker判定 0/${seeds.length}）`);
    let done = 0;
    const depthSel = get('deepSearchDepth');
    const depth = Math.max(4, Math.min(12, Number(depthSel && depthSel.value) || 8));

    const judgeBadgeFor = (layer) => ({
      MATE:   { cls: 'bg-rose-50 text-rose-700 border-rose-200', icon: '🚩' },
      WIN:    { cls: 'bg-emerald-50 text-emerald-700 border-emerald-200', icon: '✅' },
      LOSS:   { cls: 'bg-amber-50 text-amber-800 border-amber-200', icon: '⚠️' },
      DRAW:   { cls: 'bg-slate-50 text-slate-600 border-slate-200', icon: '⚖️' }
    })[layer] || { cls: 'bg-stone-50 text-stone-500 border-stone-200', icon: '❔' };

    seeds.forEach((seed, idx) => {
      if (scanToken !== currentScanToken()) return;
      window.ShogiAnalysis.judgePosition(seed.state, depth).then(res => {
        const slot = document.querySelector(`[data-card-stateidx="${seed.stateIdx}"] [data-judge-slot]`);
        if (!slot) return;
        const badge = judgeBadgeFor(res.layer);
        slot.className = `text-[11px] px-2 py-1 rounded border font-bold ${badge.cls}`;
        slot.innerHTML = `${badge.icon} 判定：${esc(res.label)} — <span class="font-normal">${esc(res.detail || '')}</span>` +
          (typeof res.bestScore === 'number' ? ` <span class="font-mono">(${fmtEval(res.bestScore)})</span>` : '');
        done++;
        setStatus(`${def.label}を生成中…（Worker判定 ${done}/${seeds.length}）`);
      }).catch(() => {
        const slot = document.querySelector(`[data-card-stateidx="${seed.stateIdx}"] [data-judge-slot]`);
        if (slot) { slot.textContent = '⚠️ Worker判定に失敗しました'; }
        done++;
        setStatus(`${def.label}を生成中…（Worker判定 ${done}/${seeds.length}）`);
      });
    });

    // when every card is resolved, finalize status + attach "この局面で練習" buttons
    const checkEvery = setInterval(() => {
      if (scanToken !== currentScanToken()) { clearInterval(checkEvery); return; }
      const slots = document.querySelectorAll('[data-judge-slot]');
      let pending = 0;
      slots.forEach(s => { if (/判定中/.test(s.textContent)) pending++; });
      if (!pending) {
        clearInterval(checkEvery);
        setStatus(`${def.label}を生成しました（${seeds.length}問）。カードの「この局面で練習」から開始できます。`);
        attachPracticeButtons(seeds, def);
      } else if (done >= seeds.length + 2 && pending > 0) {
        // judgment stalled — force-complete after a grace period
        slots.forEach(s => { if (/判定中/.test(s.textContent)) s.textContent = '⚠️ 判定タイムアウト'; });
        clearInterval(checkEvery);
      }
    }, 700);
    currentIntervals.push(checkEvery);
  }

  const currentIntervals = [];
  function clearTimers() {
    for (const t of currentIntervals) clearInterval(t);
    currentIntervals.length = 0;
  }
  function currentScanToken() { return scanToken; }

  /* ---------- chunked generation pipeline ---------- */

  function generateDrills(typeKey) {
    const k = app.kifData;
    if (!k || !k.moves.length) { setStatus('まずKIFを読み込んでください'); return; }
    currentType = typeKey;
    scanToken++;                 // cancel any superseded run
    clearTimers();
    const def = TYPE_DEFS[typeKey];
    setStatus(`${def.label}をスキャン中…`);

    const list = get('drillListContainer');
    if (list) list.innerHTML = `<p class="text-xs text-stone-400 py-2">🔍 ${esc(def.label)}の候補局面を対局記録から抽選しています…</p>`;

    // cheap synchronous pre-screen in idle slices so the UI stays responsive
    const seeds = [];
    let cursor = 0;
    const screenChunk = () => {
      if (scanToken !== currentScanToken()) return;
      while (cursor < k.states.length - 1 && seeds.length < MAX_CARDS * 2) {
        const state = k.states[cursor];
        const ev = evalFor(state, cursor);
        let pass = false;
        switch (typeKey) {
          case 'receiving': {
            const prev = cursor > 0 ? k.moves[cursor - 1] : null;
            pass = (prev && prev.captured) || ev < -40;
            if (pass && ev < -750) pass = false;
            break;
          }
          case 'siege':     pass = ev >= 80 && ev < MATE_TH; break;
          case 'josei': {
            const quiet = k.moves.slice(0, Math.min(8, k.moves.length)).every(m => !m.captured && !m.isDrop);
            pass = cursor < 24 && quiet && Math.abs(ev) <= 200;
            break;
          }
          case 'mate':      pass = ev >= 450 && ev < MATE_TH; break;
        }
        if (pass && k.moves[cursor + 1]) {
          const cand = window.searchMultiPV ? window.searchMultiPV(state, 2, 1, 60) : [];
          seeds.push({ stateIdx: cursor, state, evalS: ev, top: cand.length ? cand[0] : null });
        }
        cursor++;
      }
      setStatus(`${def.label}をスキャン中…（${cursor}/${k.states.length - 1}局面）`);

      if (cursor >= k.states.length - 1 || seeds.length >= MAX_CARDS * 2) {
        // done screening → pick the strongest and render
        if (typeKey === 'siege' || typeKey === 'mate') seeds.sort((a, b) => b.evalS - a.evalS);
        else if (typeKey === 'receiving') seeds.sort((a, b) => a.evalS - b.evalS);
        else seeds.sort((a, b) => a.stateIdx - b.stateIdx);
        const final = seeds.slice(0, MAX_CARDS);
        renderCards(final, def);
        if (!final.length) {
          setStatus(`${def.label}に合う局面がこの対局には見つかりませんでした（他のタイプを試してください）`);
          return;
        }
        judgeAndFill(final, typeKey);
        return;
      }
      window.requestIdleCallback ? window.requestIdleCallback(screenChunk, { timeout: 400 }) : setTimeout(screenChunk, 60);
    };
    screenChunk();
  }

  /* ---------- attach practice buttons to rendered cards ---------- */

  function attachPracticeButtons(seeds, def) {
    document.querySelectorAll('[data-card-stateidx]').forEach(card => {
      const idx = Number(card.getAttribute('data-card-stateidx'));
      if (card.querySelector('[data-practice-btn]')) return;
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.setAttribute('data-practice-btn', '1');
      btn.className = `mt-1 px-2 py-1 rounded-lg ${def.color} hover:opacity-90 text-white text-[11px] font-bold transition`;
      btn.textContent = `${def.icon} この局面で練習する`;
      btn.addEventListener('click', () => {
        // startNextMoveDrill takes the 1-based move index of the actual game continuation
        if (window.startNextMoveDrill) window.startNextMoveDrill(idx + 1);
      });
      card.appendChild(btn);
    });
  }

  /* ---------- wiring ---------- */

  function setActiveMode(which) { // which: 'weakness' | 'drills'
    const wb = get('modeWeaknessBtn'), db = get('modeDrillGenBtn');
    if (wb) wb.className = `px-3 py-1.5 rounded-lg text-xs font-bold shadow-sm transition ${which === 'weakness' ? 'bg-emerald-600 text-white' : 'bg-stone-200 hover:bg-stone-300 text-stone-700'}`;
    if (db) db.className = `px-3 py-1.5 rounded-lg text-xs font-bold transition ${which === 'drills' ? 'bg-emerald-600 text-white shadow-sm' : 'bg-stone-200 hover:bg-stone-300 text-stone-700'}`;
    show(get('weaknessPanel'), which === 'weakness');
    show(get('drillGenPanel'), which === 'drills');
  }

  function wire() {
    if (wired) return;
    wired = true;

    const wb = get('modeWeaknessBtn'), db = get('modeDrillGenBtn');
    if (wb) setActiveMode('weakness'); // default to weakness tab
    if (wb) wb.addEventListener('click', () => { setActiveMode('weakness'); renderWeaknessPanel(); });
    if (db) db.addEventListener('click', () => {
      setActiveMode('drills');
      const k = app.kifData;
      if (!k || !k.moves.length) setStatus('まずKIFを読み込んでください');
      else setStatus('生成するタイプを選んでください（4種）');
    });

    for (const [id, typeKey] of [['drillGenReceivingBtn', 'receiving'], ['drillGenSiegeBtn', 'siege'], ['drillGenJoseiBtn', 'josei'], ['drillGenMateBtn', 'mate']]) {
      const b = get(id);
      if (b) b.addEventListener('click', () => generateDrills(typeKey));
    }
  }

  function onKifLoaded() { renderWeaknessPanel(); }
  function onKifReset() { renderWeaknessPanel(); }

  /* ---------- export ---------- */
  window.ShogiDrills = Object.freeze({ wire, renderWeaknessPanel, generateDrills, onKifLoaded, onKifReset });
})();
