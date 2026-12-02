// Nonogram solver, written from scratch for make.fun nonogram-solver-01.
//
// Method: exact per-line placement DP (forward/backward reachability over the
// clue blocks) + row/column propagation to a fixed point, probing (a cell
// value that contradicts under propagation is ruled out; cells both trials
// agree on are forced), and depth-first search. Large puzzles additionally
// use loopy belief propagation (weighted line DPs, two-message updates) to
// order the branches: the most likely line placement is tried first. All
// budgets are counted in work (line solves and search nodes), so the run is
// fully deterministic and never reads the wall clock.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const U = 0; // unknown
const F = 1; // filled
const E = 2; // empty

// ---------------------------------------------------------------------------
// Exact line solver. `line` is an Int8Array of U/F/E, `clue` the block lengths.
// Writes the cells every consistent placement agrees on into `out` (U where
// placements disagree). Returns false when no placement fits.
// ---------------------------------------------------------------------------
function solveLine(st, line, clue, out) {
  const L = line.length;
  const k = clue.length;
  const W1 = L + 1;
  const W2 = L + 2;
  const { emp, fil, fwd, bwd, canE, mark } = st;
  for (let i = 0; i < L; i++) {
    emp[i + 1] = emp[i] + (line[i] === E ? 1 : 0);
    fil[i + 1] = fil[i] + (line[i] === F ? 1 : 0);
  }
  // fwd[j*(L+1)+i]: blocks 0..j-1 fit inside [0, i).
  for (let i = 0; i <= L; i++) fwd[i] = fil[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) fwd[j * W1] = 0; // no block fits in an empty prefix
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const pb = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let v = 0;
      if (fwd[base + i - 1] && line[i - 1] !== F) v = 1;
      else {
        const s = i - len;
        if (s >= 0 && emp[i] - emp[s] === 0) {
          if (j === 1) v = fwd[s] ? 1 : 0;
          else if (s >= 1 && line[s - 1] !== F && fwd[pb + s - 1]) v = 1;
        }
      }
      fwd[base + i] = v;
    }
  }
  if (!fwd[k * W1 + L]) return false;
  // bwd[j*(L+2)+i]: blocks j..k-1 fit inside [i, L).
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = fil[L] - fil[i] === 0 ? 1 : 0;
  for (let j = 0; j < k; j++) bwd[j * W2 + L] = 0; // blocks left but no cells left
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const nb = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let v = 0;
      if (line[i] !== F && bwd[base + i + 1]) v = 1;
      else {
        const e = i + len;
        if (e <= L && emp[e] - emp[i] === 0) {
          if (j === k - 1) v = bwd[k * W2 + e] ? 1 : 0;
          else if (e < L && line[e] !== F && bwd[nb + e + 1]) v = 1;
        }
      }
      bwd[base + i] = v;
    }
  }
  // A cell can be empty when some split of the blocks leaves it out.
  for (let c = 0; c < L; c++) {
    canE[c] = 0;
    if (line[c] === F) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] && bwd[j * W2 + c + 1]) { canE[c] = 1; break; }
    }
  }
  // A cell can be filled when some block placement covers it: mark the ranges.
  mark.fill(0, 0, L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (emp[s + len] - emp[s] !== 0) continue;
      let ok;
      if (j === 0) ok = fwd[s] === 1;
      else ok = s >= 1 && line[s - 1] !== F && fwd[j * W1 + s - 1] === 1;
      if (!ok) continue;
      const e = s + len;
      if (j === k - 1) ok = bwd[k * W2 + e] === 1;
      else ok = e < L && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!ok) continue;
      mark[s]++;
      mark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += mark[c];
    if (line[c] === F) { out[c] = F; continue; }
    const f = run > 0;
    const e = canE[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? U : f ? F : E;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Puzzle state: clues, scratch buffers, deterministic work budget.
// ---------------------------------------------------------------------------
function makeState(W, H, rows, cols, budget) {
  let maxK = 0;
  for (const c of rows) maxK = Math.max(maxK, c.length);
  for (const c of cols) maxK = Math.max(maxK, c.length);
  const maxL = Math.max(W, H);
  return {
    W, H, rows, cols,
    work: 0,
    nodes: 0,
    budget,
    nodeBudget: 0,
    big: false,
    belief: null,
    logB: null,
    log1B: null,
    emp: new Int32Array(maxL + 1),
    fil: new Int32Array(maxL + 1),
    fwd: new Uint8Array((maxK + 1) * (maxL + 1)),
    bwd: new Uint8Array((maxK + 1) * (maxL + 2)),
    canE: new Uint8Array(maxL),
    mark: new Int32Array(maxL + 1),
    cnt: new Int32Array((maxK + 1) * (maxL + 1)),
    rowBuf: new Int8Array(W),
    rowOut: new Int8Array(W),
    colBuf: new Int8Array(H),
    colOut: new Int8Array(H),
    tA: new Int8Array(W * H),
    tB: new Int8Array(W * H),
    chgA: [],
    chgB: [],
    wEw: new Float64Array(maxL),
    wFw: new Float64Array(maxL),
    wPp: new Float64Array(maxL + 1),
    wPe: new Float64Array(maxL + 1),
    wZc: new Int32Array(maxL + 1),
    wZe: new Int32Array(maxL + 1),
    wFwd: new Float64Array((maxK + 1) * (maxL + 1)),
    wBwd: new Float64Array((maxK + 1) * (maxL + 2)),
    wDiff: new Float64Array(maxL + 1),
  };
}

function verify(st, g) {
  const { W, H, rows, cols } = st;
  for (let y = 0; y < H; y++) {
    const runs = [];
    let n = 0;
    for (let x = 0; x < W; x++) {
      if (g[y * W + x] === F) n++;
      else if (n) { runs.push(n); n = 0; }
    }
    if (n) runs.push(n);
    const c = rows[y];
    if (runs.length !== c.length) return false;
    for (let i = 0; i < runs.length; i++) if (runs[i] !== c[i]) return false;
  }
  for (let x = 0; x < W; x++) {
    const runs = [];
    let n = 0;
    for (let y = 0; y < H; y++) {
      if (g[y * W + x] === F) n++;
      else if (n) { runs.push(n); n = 0; }
    }
    if (n) runs.push(n);
    const c = cols[x];
    if (runs.length !== c.length) return false;
    for (let i = 0; i < runs.length; i++) if (runs[i] !== c[i]) return false;
  }
  return true;
}

// Propagate to a fixed point. dr/dc seed the dirty lines (all when omitted).
// Returns 0 solved, 1 stuck, 2 contradiction, 3 work budget spent.
function propagate(st, g, dr, dc, chg) {
  const { W, H, rows, cols } = st;
  const rowDirty = dr ? dr.slice() : new Uint8Array(H).fill(1);
  const colDirty = dc ? dc.slice() : new Uint8Array(W).fill(1);
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) {
        st.rowBuf[x] = g[y * W + x];
        if (st.rowBuf[x] === U) unk++;
      }
      if (!unk) continue;
      if (++st.work > st.budget) return 3;
      if (!solveLine(st, st.rowBuf, rows[y], st.rowOut)) return 2;
      for (let x = 0; x < W; x++) {
        if (st.rowOut[x] !== st.rowBuf[x]) {
          g[y * W + x] = st.rowOut[x];
          if (chg) chg.push(y * W + x);
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) {
        st.colBuf[y] = g[y * W + x];
        if (st.colBuf[y] === U) unk++;
      }
      if (!unk) continue;
      if (++st.work > st.budget) return 3;
      if (!solveLine(st, st.colBuf, cols[x], st.colOut)) return 2;
      for (let y = 0; y < H; y++) {
        if (st.colOut[y] !== st.colBuf[y]) {
          g[y * W + x] = st.colOut[y];
          if (chg) chg.push(y * W + x);
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < g.length; i++) if (g[i] === U) return 1;
  return verify(st, g) ? 0 : 2;
}

// Number of placements of one line consistent with its known cells, capped
// at cap+1 (so "cap+1" means "more than cap").
function countPlacements(st, line, clue, cap) {
  const L = line.length;
  const k = clue.length;
  const W1 = L + 1;
  const { emp, fil, cnt } = st;
  for (let i = 0; i < L; i++) {
    emp[i + 1] = emp[i] + (line[i] === E ? 1 : 0);
    fil[i + 1] = fil[i] + (line[i] === F ? 1 : 0);
  }
  for (let i = 0; i <= L; i++) cnt[i] = fil[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) cnt[j * W1] = 0; // no block fits in an empty prefix
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const pb = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let v = 0;
      if (line[i - 1] !== F) v += cnt[base + i - 1];
      const s = i - len;
      if (s >= 0 && emp[i] - emp[s] === 0) {
        if (j === 1) v += cnt[s];
        else if (s >= 1 && line[s - 1] !== F) v += cnt[pb + s - 1];
      }
      cnt[base + i] = v > cap ? cap + 1 : v;
    }
  }
  return cnt[k * W1 + L];
}

// Placement enumeration for one line, for branching. Returns the list of
// placements (each an Int8Array of F/E) when there are at most `cap` of them,
// otherwise null ("too many to branch on").
function placements(st, line, clue, cap) {
  const L = line.length;
  const k = clue.length;
  const { emp, fil } = st;
  for (let i = 0; i < L; i++) {
    emp[i + 1] = emp[i] + (line[i] === E ? 1 : 0);
    fil[i + 1] = fil[i] + (line[i] === F ? 1 : 0);
  }
  const noE = (a, b) => emp[b] - emp[a] === 0;
  const noF = (a, b) => fil[b] - fil[a] === 0;
  const out = [];
  const cur = new Int8Array(L).fill(E);
  let over = false;
  const need = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) need[j] = need[j + 1] + clue[j] + (j + 1 < k ? 1 : 0);
  const rec = (j, pos) => {
    if (over) return;
    if (j > 0 && line[pos - 1] === F) return; // separator cell must stay empty
    if (j === k) {
      if (pos < L && !noF(pos, L)) return;
      out.push(cur.slice());
      if (out.length > cap) over = true;
      return;
    }
    const len = clue[j];
    for (let s = pos; s + len <= L - need[j + 1]; s++) {
      if (!noF(pos, s)) break;
      if (!noE(s, s + len)) continue;
      for (let i = s; i < s + len; i++) cur[i] = F;
      rec(j + 1, s + len + 1);
      for (let i = s; i < s + len; i++) cur[i] = E;
      if (over) return;
    }
  };
  rec(0, 0);
  return over ? null : out;
}

// Extract one line of the grid into a fresh array.
function getLine(st, g, isRow, idx) {
  const { W, H } = st;
  if (isRow) return g.slice(idx * W, (idx + 1) * W);
  const line = new Int8Array(H);
  for (let y = 0; y < H; y++) line[y] = g[y * W + idx];
  return line;
}

// The line with the fewest consistent placements (>1), for branching.
// Only lines with at most 12 unknown cells are counted (cheap); otherwise
// the line with the fewest unknowns is returned for a single-cell branch.
// Returns {isRow, idx, count, first} or null when no unknown cell is left.
function pickBranch(st, g) {
  const { W, H, rows, cols } = st;
  let best = null;
  let minUnk = null;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      st.rowBuf[x] = g[y * W + x];
      if (st.rowBuf[x] === U) { n++; if (first < 0) first = y * W + x; }
    }
    if (n === 0) continue;
    if (!minUnk || n < minUnk.n) minUnk = { isRow: true, idx: y, n, first };
    if (n === 1) return { isRow: true, idx: y, count: 2, first };
    if (n <= 12) {
      const c = countPlacements(st, st.rowBuf, rows[y], 12);
      if (c > 1 && (!best || c < best.count)) best = { isRow: true, idx: y, count: c, first };
      if (best && best.count === 2) return best;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      st.colBuf[y] = g[y * W + x];
      if (st.colBuf[y] === U) { n++; if (first < 0) first = y * W + x; }
    }
    if (n === 0) continue;
    if (!minUnk || n < minUnk.n) minUnk = { isRow: false, idx: x, n, first };
    if (n === 1) {
      if (!best || best.count > 2) return { isRow: false, idx: x, count: 2, first };
      return best;
    }
    if (n <= 12) {
      const c = countPlacements(st, st.colBuf, cols[x], 12);
      if (c > 1 && (!best || c < best.count)) best = { isRow: false, idx: x, count: c, first };
      if (best && best.count === 2) return best;
    }
  }
  if (best) return best;
  if (!minUnk) return null;
  return { isRow: minUnk.isRow, idx: minUnk.idx, count: 99, first: minUnk.first };
}

// Write a placement into a grid; returns dirty row/col flags for the cells
// that actually changed.
function applyPlacement(st, g, isRow, idx, pl) {
  const { W, H } = st;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  if (isRow) {
    dr[idx] = 1;
    for (let x = 0; x < W; x++) {
      if (g[idx * W + x] !== pl[x]) { g[idx * W + x] = pl[x]; dc[x] = 1; }
    }
  } else {
    dc[idx] = 1;
    for (let y = 0; y < H; y++) {
      if (g[y * W + idx] !== pl[y]) { g[y * W + idx] = pl[y]; dr[y] = 1; }
    }
  }
  return [dr, dc];
}

// Probing: try each unknown cell both ways under propagation. A value that
// contradicts is ruled out; cells both trials agree on are forced; a trial
// that solves is adopted. Repeats until a full pass moves nothing.
// Probe with a work cap: hitting the cap returns 1 (stuck, keep searching)
// instead of 3 (budget, give up), so an unproductive probe cannot eat the
// whole budget and starve the DFS. The cap is an absolute work count.
function probe(st, g, maxPasses, cap) {
  const { W, H, tA, tB, chgA, chgB } = st;
  for (let pass = 0; pass < maxPasses; pass++) {
    let moved = false;
    for (let cell = 0; cell < g.length; cell++) {
      if (g[cell] !== U) continue;
      if (st.work > cap) return 1;
      if (st.work > st.budget) return 3;
      const y = (cell / W) | 0;
      const x = cell % W;
      const dr = new Uint8Array(H);
      const dc = new Uint8Array(W);
      dr[y] = 1;
      dc[x] = 1;
      // Trial A: cell filled.
      tA.set(g);
      tA[cell] = F;
      chgA.length = 0;
      const ra = propagate(st, tA, dr, dc, chgA);
      if (ra === 0) { g.set(tA); return 0; }
      if (ra === 3) return 3;
      if (ra === 2) {
        g[cell] = E;
        const r2 = propagate(st, g, dr, dc);
        if (r2 === 0) return 0;
        if (r2 === 2) return 2;
        if (r2 === 3) return 3;
        moved = true;
        continue;
      }
      // Trial B: cell empty.
      tB.set(g);
      tB[cell] = E;
      chgB.length = 0;
      const rb = propagate(st, tB, dr, dc, chgB);
      if (rb === 0) { g.set(tB); return 0; }
      if (rb === 3) return 3;
      if (rb === 2) {
        g[cell] = F;
        const r2 = propagate(st, g, dr, dc);
        if (r2 === 0) return 0;
        if (r2 === 2) return 2;
        if (r2 === 3) return 3;
        moved = true;
        continue;
      }
      // Both stuck: cells both trials set to the same value are forced.
      let forced = false;
      const dr2 = new Uint8Array(H);
      const dc2 = new Uint8Array(W);
      for (const i of chgA) {
        if (g[i] === U && tB[i] === tA[i]) {
          g[i] = tA[i];
          dr2[(i / W) | 0] = 1;
          dc2[i % W] = 1;
          forced = true;
        }
      }
      if (forced) {
        const r2 = propagate(st, g, dr2, dc2);
        if (r2 === 0) return 0;
        if (r2 === 2) return 2;
        if (r2 === 3) return 3;
        moved = true;
      }
    }
    if (!moved) return 1;
    const r = propagate(st, g);
    if (r !== 1) return r;
  }
  return 1;
}

// ---------------------------------------------------------------------------
// Belief propagation: weighted per-line placement marginals.
// ---------------------------------------------------------------------------
// Posterior P(cell filled) for one line given its clue and per-cell priors p.
// Returns false when no placement fits (contradiction).
function wMarginals(st, line, clue, p, out) {
  const L = line.length;
  const k = clue.length;
  const W1 = L + 1;
  const W2 = L + 2;
  const { wEw, wFw, wPp, wPe, wZc, wZe, wFwd, wBwd, wDiff } = st;
  for (let c = 0; c < L; c++) {
    if (line[c] === F) { wEw[c] = 0; wFw[c] = 1; }
    else if (line[c] === E) { wEw[c] = 1; wFw[c] = 0; }
    else {
      const pc = p[c] < 0.02 ? 0.02 : p[c] > 0.98 ? 0.98 : p[c];
      wEw[c] = 1 - pc;
      wFw[c] = pc;
    }
  }
  wPp[0] = 1;
  wZc[0] = 0;
  wPe[0] = 1;
  wZe[0] = 0;
  for (let i = 0; i < L; i++) {
    wPp[i + 1] = wPp[i] * (wFw[i] === 0 ? 1 : wFw[i]);
    wZc[i + 1] = wZc[i] + (wFw[i] === 0 ? 1 : 0);
    wPe[i + 1] = wPe[i] * (wEw[i] === 0 ? 1 : wEw[i]);
    wZe[i + 1] = wZe[i] + (wEw[i] === 0 ? 1 : 0);
  }
  const blockProd = (s, e) => (wZc[e] - wZc[s] > 0 ? 0 : wPp[e] / wPp[s]);
  const emptyProd = (s, e) => (wZe[e] - wZe[s] > 0 ? 0 : wPe[e] / wPe[s]);
  // fwd[j][i]: total weight of placements of the first j blocks in [0, i).
  for (let i = 0; i <= L; i++) wFwd[i] = emptyProd(0, i);
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const pb = (j - 1) * W1;
    wFwd[base] = 0;
    for (let i = 1; i <= L; i++) {
      let v = wFwd[base + i - 1] * wEw[i - 1];
      const s = i - len;
      if (s >= 0) {
        const bp = blockProd(s, i);
        if (bp > 0) {
          if (j === 1) v += wFwd[s] * bp;
          else if (s >= 1) v += wFwd[pb + s - 1] * wEw[s - 1] * bp;
        }
      }
      wFwd[base + i] = v;
    }
  }
  const total = wFwd[k * W1 + L];
  if (total === 0 || !isFinite(total)) return false;
  // bwd[j][i]: total weight of placements of blocks j..k-1 in [i, L).
  for (let i = 0; i <= L; i++) wBwd[k * W2 + i] = emptyProd(i, L);
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const nb = (j + 1) * W2;
    wBwd[base + L] = 0;
    for (let i = L - 1; i >= 0; i--) {
      let v = wBwd[base + i + 1] * wEw[i];
      const e = i + len;
      if (e <= L) {
        const bp = blockProd(i, e);
        if (bp > 0) {
          if (j === k - 1) v += wBwd[k * W2 + e] * bp;
          else if (e < L) v += wBwd[nb + e + 1] * wEw[e] * bp;
        }
      }
      wBwd[base + i] = v;
    }
  }
  wDiff.fill(0, 0, L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      const bp = blockProd(s, s + len);
      if (bp === 0) continue;
      let pre;
      if (j === 0) pre = wFwd[s];
      else {
        if (s < 1) continue;
        pre = wFwd[j * W1 + s - 1] * wEw[s - 1];
      }
      if (pre === 0) continue;
      const e = s + len;
      let suf;
      if (j === k - 1) suf = wBwd[k * W2 + e];
      else {
        if (e >= L) continue;
        suf = wBwd[(j + 1) * W2 + e + 1] * wEw[e];
      }
      const w = pre * bp * suf;
      if (w === 0) continue;
      wDiff[s] += w;
      wDiff[e] -= w;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += wDiff[c];
    out[c] = run / total;
  }
  return true;
}

// Loopy belief propagation over the row/column constraints. Two-message
// updates (row messages from column priors and vice versa), damped, with the
// belief as the normalized product of the two messages. Returns the belief
// array (P(filled) per cell) or null on contradiction.
function computeBeliefs(st, g, iters) {
  const { W, H, rows, cols } = st;
  const n = W * H;
  const rowMsg = new Float64Array(n).fill(0.5);
  const colMsg = new Float64Array(n).fill(0.5);
  const belief = new Float64Array(n).fill(0.5);
  for (let i = 0; i < n; i++) {
    if (g[i] === F) { rowMsg[i] = 1; colMsg[i] = 1; belief[i] = 1; }
    else if (g[i] === E) { rowMsg[i] = 0; colMsg[i] = 0; belief[i] = 0; }
  }
  const rowP = new Float64Array(W);
  const colP = new Float64Array(H);
  const mOut = new Float64Array(Math.max(W, H));
  const clamp = (v) => (v < 0.02 ? 0.02 : v > 0.98 ? 0.98 : v);
  const damp = 0.3;
  for (let t = 0; t < iters; t++) {
    const newRow = new Float64Array(n);
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) rowP[x] = colMsg[y * W + x];
      if (!wMarginals(st, g.subarray(y * W, (y + 1) * W), rows[y], rowP, mOut)) return null;
      for (let x = 0; x < W; x++) newRow[y * W + x] = mOut[x];
    }
    const newCol = new Float64Array(n);
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) colP[y] = rowMsg[y * W + x];
      const line = st.colBuf;
      for (let y = 0; y < H; y++) line[y] = g[y * W + x];
      if (!wMarginals(st, line, cols[x], colP, mOut)) return null;
      for (let y = 0; y < H; y++) newCol[y * W + x] = mOut[y];
    }
    let md = 0;
    for (let i = 0; i < n; i++) {
      if (g[i] !== U) continue;
      const rm = clamp(newRow[i]);
      const cm = clamp(newCol[i]);
      const nr = damp * rowMsg[i] + (1 - damp) * rm;
      const nc = damp * colMsg[i] + (1 - damp) * cm;
      md = Math.max(md, Math.abs(nr - rowMsg[i]), Math.abs(nc - colMsg[i]));
      rowMsg[i] = nr;
      colMsg[i] = nc;
      const a = nr * nc;
      const b2 = (1 - nr) * (1 - nc);
      belief[i] = a / (a + b2);
    }
    if (md < 1e-3) break;
  }
  return belief;
}

// Log-likelihood of a line placement under the beliefs (higher = likelier).
function placementScore(st, isRow, idx, pl) {
  const { W, H, logB, log1B } = st;
  let s = 0;
  if (isRow) {
    const base = idx * W;
    for (let x = 0; x < W; x++) s += pl[x] === F ? logB[base + x] : log1B[base + x];
  } else {
    for (let y = 0; y < H; y++) {
      const i = y * W + idx;
      s += pl[y] === F ? logB[i] : log1B[i];
    }
  }
  return s;
}

// Depth-first search. dr/dc seed the propagation (all lines when omitted).
// Small puzzles probe at every node (capped at 25% of the remaining budget
// per node, so an unproductive probe cannot starve the DFS); large puzzles
// probe only when the remaining core is small (<= 400 cells) and otherwise
// use belief-ordered placement branches. Returns a solved grid or null.
function search(st, g, dr, dc) {
  if (++st.nodes > st.nodeBudget) return null;
  let r = propagate(st, g, dr, dc);
  if (r === 0) return g;
  if (r !== 1) return null;
  if (!st.big) {
    r = probe(st, g, 4, st.work + (st.budget - st.work) * 0.25);
    if (r === 0) return g;
    if (r !== 1) return null;
  } else {
    let unk = 0;
    for (let i = 0; i < g.length; i++) if (g[i] === U) unk++;
    if (unk <= 400) {
      r = probe(st, g, 4, st.work + (st.budget - st.work) * 0.25);
      if (r === 0) return g;
      if (r !== 1) return null;
    }
  }
  const b = pickBranch(st, g);
  if (!b) return null;
  const line = getLine(st, g, b.isRow, b.idx);
  const clue = b.isRow ? st.rows[b.idx] : st.cols[b.idx];
  const pls = b.count <= 12 ? placements(st, line, clue, 12) : null;
  if (pls && pls.length > 1) {
    if (st.belief) {
      // Most likely placement first under the beliefs.
      const scored = pls.map((pl) => [placementScore(st, b.isRow, b.idx, pl), pl]);
      scored.sort((a, c) => c[0] - a[0]);
      for (const [, pl] of scored) {
        const g2 = g.slice();
        const [dr2, dc2] = applyPlacement(st, g2, b.isRow, b.idx, pl);
        const sol = search(st, g2, dr2, dc2);
        if (sol) return sol;
        if (st.work > st.budget || st.nodes > st.nodeBudget) return null;
      }
    } else {
      for (const pl of pls) {
        const g2 = g.slice();
        const [dr2, dc2] = applyPlacement(st, g2, b.isRow, b.idx, pl);
        const sol = search(st, g2, dr2, dc2);
        if (sol) return sol;
        if (st.work > st.budget || st.nodes > st.nodeBudget) return null;
      }
    }
    return null;
  }
  // Single-cell branch: the most biased unknown cell of that line first.
  let cell = b.first;
  let cellVal = F;
  if (st.belief) {
    let bestD = -1;
    const { W } = st;
    if (b.isRow) {
      const base = b.idx * W;
      for (let x = 0; x < W; x++) {
        const i = base + x;
        if (g[i] !== U) continue;
        const d = Math.abs(st.belief[i] - 0.5);
        if (d > bestD) { bestD = d; cell = i; }
      }
    } else {
      for (let y = 0; y < st.H; y++) {
        const i = y * W + b.idx;
        if (g[i] !== U) continue;
        const d = Math.abs(st.belief[i] - 0.5);
        if (d > bestD) { bestD = d; cell = i; }
      }
    }
    cellVal = st.belief[cell] > 0.5 ? F : E;
  }
  for (const v of cellVal === F ? [F, E] : [E, F]) {
    const g2 = g.slice();
    g2[cell] = v;
    const dr2 = new Uint8Array(st.H);
    const dc2 = new Uint8Array(st.W);
    dr2[(cell / st.W) | 0] = 1;
    dc2[cell % st.W] = 1;
    const sol = search(st, g2, dr2, dc2);
    if (sol) return sol;
    if (st.work > st.budget || st.nodes > st.nodeBudget) return null;
  }
  return null;
}

function solvePuzzle(W, H, rows, cols) {
  const area = W * H;
  const big = area > 2500;
  // Big puzzles cannot be solved by this search (see README); cap their
  // budget so the whole 10-puzzle set still finishes well inside the 60 s
  // wall budget. Measured locally: ~38k line-solves/s on 60-70 puzzles,
  // so 100k work is ~2.6 s per big puzzle, ~12 s for the set.
  const budget = big ? 100000 : 60000 + 1500 * (W + H);
  const st = makeState(W, H, rows, cols, budget);
  st.big = big;
  st.nodeBudget = big ? 8000 : 200000;
  const g = new Int8Array(W * H);
  let r = propagate(st, g);
  if (r === 0) return g;
  if (r === 2 || r === 3) return null;
  if (!big) {
    // Root probe, up to 50 passes (it stops early when a pass moves
    // nothing), capped at half the budget. A productive probe collapses
    // the puzzle (practice 44x43: 1874 -> 26 unknowns in ~74k work);
    // an unproductive one hits the cap and leaves half the budget for
    // the DFS instead of starving it.
    r = probe(st, g, 50, st.budget * 0.5);
    if (r === 0) return g;
    if (r === 2 || r === 3) return null;
  } else {
    const belief = computeBeliefs(st, g, 15);
    if (belief) {
      st.belief = belief;
      const n = W * H;
      const logB = new Float64Array(n);
      const log1B = new Float64Array(n);
      for (let i = 0; i < n; i++) {
        const p = belief[i] < 0.02 ? 0.02 : belief[i] > 0.98 ? 0.98 : belief[i];
        logB[i] = Math.log(p);
        log1B[i] = Math.log(1 - p);
      }
      st.logB = logB;
      st.log1B = log1B;
    }
  }
  return search(st, g);
}

function gridText(g, W, H) {
  const lines = [];
  for (let y = 0; y < H; y++) {
    let s = '';
    for (let x = 0; x < W; x++) s += g[y * W + x] === F ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const txt = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
  const lines = txt.trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  const rows = lines.slice(1, 1 + H).map(clue);
  const cols = lines.slice(1 + H, 1 + H + W).map(clue);
  const sol = solvePuzzle(W, H, rows, cols);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(sol || new Int8Array(W * H), W, H));
}
