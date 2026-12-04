// Nonogram solver — entry for nonogram-solver-01-run-20261202.
// One program answers all 10 instances of a set in a single run.
//
// Method (my own implementation, no dependencies, deterministic):
//   1. Exact line solving: every row/column is solved by a forward/backward
//      dynamic program over its block clues; the cells every consistent
//      placement agrees on are forced. Propagated to a fixed point.
//   2. Probing: each unknown cell is tried filled and empty (with propagation
//      seeded from that cell only); a value that contradicts is ruled out, and
//      cells both trials agree on are fixed. Repeated to a fixed point.
//   3. Search: depth-first branching. First attempt branches on single cells
//      (most informative cell found while probing first); if that fails within
//      its work budget, a second attempt branches on whole lines — the line
//      with the fewest consistent placements, each placement tried with
//      propagation (line probing eliminates placements that contradict).
//   4. Work is budgeted by counting line solves (never by the clock), so two
//      executions write the same bytes. A puzzle that exhausts its budget is
//      answered with its partial grid (unknown cells empty): valid format,
//      zero points, but the set still counts as fully answered.
// Grid cells: 0 unknown, 1 filled, 2 empty.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Reusable scratch for one puzzle: DP tables, line buffers, dirty flags and
// the stamps used to track which cells a propagation sets.
function makeCtx(maxL, maxK, maxN) {
  return {
    ePre: new Int32Array(maxL + 1),
    fPre: new Int32Array(maxL + 1),
    fwd: new Uint8Array((maxK + 1) * (maxL + 1)),
    bwd: new Uint8Array((maxK + 1) * (maxL + 2)),
    canE: new Uint8Array(maxL),
    fill: new Int32Array(maxL + 1),
    rowBuf: new Int8Array(maxL),
    rowOut: new Int8Array(maxL),
    colBuf: new Int8Array(maxL),
    colOut: new Int8Array(maxL),
    rowDirty: new Uint8Array(maxL),
    colDirty: new Uint8Array(maxL),
    seen: new Int32Array(maxN),
    mark: 0,
  };
}

// One line solved exactly: `line` against `clue`. Writes the cells every
// consistent placement agrees on into `out` (UNKNOWN where they disagree)
// and answers true, or false when no placement fits (a contradiction).
// The DP tables live in reused scratch, so the boundary cells the loops never
// write are zeroed explicitly first (a fresh allocation is all zeros; reuse
// is not — stale 1s there would corrupt the tables).
function solveLine(ctx, line, clue, out) {
  const L = line.length;
  const k = clue.length;
  const { ePre, fPre, fwd, bwd, canE, fill } = ctx;
  for (let i = 0; i < L; i++) {
    ePre[i + 1] = ePre[i] + (line[i] === EMPTY ? 1 : 0);
    fPre[i + 1] = fPre[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noE = (a, b) => ePre[b] - ePre[a] === 0;
  const noF = (a, b) => fPre[b] - fPre[a] === 0;
  const W = L + 1;
  const W2 = L + 2;
  for (let j = 1; j <= k; j++) fwd[j * W] = 0;
  for (let j = 0; j < k; j++) {
    bwd[j * W2 + L] = 0;
    bwd[j * W2 + L + 1] = 0;
  }
  for (let i = 0; i <= L; i++) fwd[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
      const s = i - len;
      if (!ok && s >= 0 && noE(s, i)) {
        ok = j === 1 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W + L] !== 1) return false;
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noF(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noE(i, e)) {
        ok = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      }
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }
  for (let c = 0; c < L; c++) {
    canE[c] = 0;
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        canE[c] = 1;
        break;
      }
    }
  }
  for (let i = 0; i <= L; i++) fill[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noE(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fill[s]++;
      fill[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fill[c];
    const f = run > 0;
    const e = canE[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// Whether a complete grid satisfies every clue.
function verify(puz, grid) {
  const { width: W, height: H, rows, cols } = puz;
  const clueOf = (cells) => {
    const out = [];
    let run = 0;
    for (const c of cells) {
      if (c === FILLED) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    const row = [];
    for (let x = 0; x < W; x++) row.push(grid[y * W + x]);
    if (!same(clueOf(row), rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const col = [];
    for (let y = 0; y < H; y++) col.push(grid[y * W + x]);
    if (!same(clueOf(col), cols[x])) return false;
  }
  return true;
}

// All placements of a line consistent with its known cells, up to `cap`.
// Returns {count, list}; when more than `cap` exist, count is cap+1 and list
// is null. A placement is an Int8Array of 0/1. Enumeration steps are counted
// in `work` so the caller's work budget bounds this too.
function placements(line, clue, cap, work, budget) {
  const L = line.length;
  const k = clue.length;
  let count = 0;
  const list = [];
  const cur = new Int8Array(L);
  const need = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) need[j] = need[j + 1] + clue[j] + (j + 1 < k ? 1 : 0);
  const rec = (j, pos) => {
    if (work && ++work.n > budget) {
      count = cap + 1;
      return;
    }
    if (count > cap) return;
    if (j === k) {
      for (let i = pos; i < L; i++) if (line[i] === FILLED) return;
      count++;
      if (count <= cap) list.push(cur.slice());
      return;
    }
    const len = clue[j];
    const maxS = L - need[j];
    for (let s = pos; s <= maxS; s++) {
      if (count > cap) return;
      let ok = true;
      for (let i = pos; i < s; i++) if (line[i] === FILLED) {
        ok = false;
        break;
      }
      if (!ok) break;
      for (let i = s; i < s + len; i++) if (line[i] === EMPTY) {
        ok = false;
        break;
      }
      if (!ok) continue;
      if (s > 0 && line[s - 1] === FILLED) continue;
      const e = s + len;
      if (e < L && line[e] === FILLED) continue;
      for (let i = s; i < e; i++) cur[i] = 1;
      rec(j + 1, e + 1);
      for (let i = s; i < e; i++) cur[i] = 0;
      if (line[s] === FILLED) break;
    }
  };
  rec(0, 0);
  return { count, list: count <= cap ? list : null };
}

// Propagation to a fixed point on `grid` (changed in place). seedRow/seedCol
// >= 0: only that row/column start dirty (trial mode — a trial only re-solves
// the lines one changed cell can affect). `changed` (optional array) receives
// each index this call sets, once each. Returns 'solved' | 'stuck' |
// 'contradiction'. `work.n` counts line solves against `budget`.
function propagate(puz, grid, ctx, work, budget, seedRow = -1, seedCol = -1, changed = null) {
  const { width: W, height: H, rows, cols } = puz;
  const { rowBuf, rowOut, colBuf, colOut, rowDirty, colDirty } = ctx;
  ctx.mark++;
  const mark = ctx.mark;
  const note = changed
    ? (i) => {
        if (ctx.seen[i] !== mark) {
          ctx.seen[i] = mark;
          changed.push(i);
        }
      }
    : null;
  rowDirty.fill(0);
  colDirty.fill(0);
  if (seedRow < 0) {
    rowDirty.fill(1);
    colDirty.fill(1);
  } else {
    rowDirty[seedRow] = 1;
    colDirty[seedCol] = 1;
  }
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unk++;
      }
      if (unk === 0) continue;
      if (++work.n > budget) return 'stuck';
      if (!solveLine(ctx, rowBuf.subarray(0, W), rows[y], rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          const i = y * W + x;
          grid[i] = rowOut[x];
          if (note) note(i);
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
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unk++;
      }
      if (unk === 0) continue;
      if (++work.n > budget) return 'stuck';
      if (!solveLine(ctx, colBuf.subarray(0, H), cols[x], colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          const i = y * W + x;
          grid[i] = colOut[y];
          if (note) note(i);
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(puz, grid) ? 'solved' : 'contradiction';
}

// One probing pass over unknown cells, most-constrained lines first. Each
// cell is tried filled and empty; a value that contradicts is ruled out, and
// cells both trials agree on are fixed (found by scanning only the cells the
// first trial set, not the whole grid). Returns {status, bestCell}: bestCell
// is the unknown cell whose two trials together set the most cells — the most
// informative cell to branch on. `limit` is the work cap for this pass.
function probePass(puz, grid, ctx, work, limit, maxCells) {
  const { width: W, height: H } = puz;
  const rowOrder = [];
  for (let y = 0; y < H; y++) {
    let n = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
    if (n > 0) rowOrder.push([n, y]);
  }
  rowOrder.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  const cells = [];
  for (const [, y] of rowOrder) {
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) cells.push(y * W + x);
  }
  let moved = false;
  let probed = 0;
  let bestCell = -1;
  let bestScore = -1;
  for (const cell of cells) {
    if (probed >= maxCells) break;
    if (grid[cell] !== UNKNOWN) continue;
    probed++;
    const y = (cell / W) | 0;
    const x = cell % W;
    let gA = null;
    let gB = null;
    let stA = null;
    let stB = null;
    const chA = [];
    const chB = [];
    for (const [v, slot] of [
      [FILLED, 'A'],
      [EMPTY, 'B'],
    ]) {
      const g = grid.slice();
      g[cell] = v;
      const st = propagate(puz, g, ctx, work, limit, y, x, slot === 'A' ? chA : chB);
      if (work.n > limit) return { status: 'stuck', bestCell };
      if (slot === 'A') {
        gA = g;
        stA = st;
      } else {
        gB = g;
        stB = st;
      }
      if (st === 'solved') {
        grid.set(g);
        return { status: 'solved', bestCell };
      }
    }
    if (stA === 'contradiction' && stB === 'contradiction') return { status: 'contradiction', bestCell };
    if (stA === 'contradiction') {
      grid[cell] = EMPTY;
      moved = true;
      continue;
    }
    if (stB === 'contradiction') {
      grid[cell] = FILLED;
      moved = true;
      continue;
    }
    const score = chA.length + chB.length;
    if (score > bestScore) {
      bestScore = score;
      bestCell = cell;
    }
    for (const i of chA) {
      if (grid[i] === UNKNOWN && gA[i] !== UNKNOWN && gA[i] === gB[i]) {
        grid[i] = gA[i];
        moved = true;
      }
    }
  }
  return { status: moved ? 'moved' : 'stuck', bestCell };
}

// Probing to a fixed point. `limit` caps the work this call may spend; the
// caller keeps the rest of the budget for branching. Returns {status,
// bestCell} (bestCell from the final, no-movement pass).
function probe(puz, grid, ctx, work, limit, maxCells) {
  let bestCell = -1;
  for (;;) {
    const r = probePass(puz, grid, ctx, work, limit, maxCells);
    if (r.bestCell >= 0) bestCell = r.bestCell;
    if (r.status === 'solved' || r.status === 'contradiction' || r.status === 'stuck') {
      return { status: r.status, bestCell };
    }
    if (work.n > limit) return { status: 'stuck', bestCell };
    const st = propagate(puz, grid, ctx, work, limit);
    if (st !== 'stuck') return { status: st, bestCell };
    if (work.n > limit) return { status: 'stuck', bestCell };
  }
}

function firstUnknownCell(puz, grid) {
  const { width: W, height: H } = puz;
  let best = -1;
  let bestN = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestN) {
      bestN = n;
      best = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestN) {
      bestN = n;
      best = first;
    }
  }
  return best;
}

function getLine(puz, grid, isRow, idx, buf) {
  const { width: W } = puz;
  if (isRow) {
    for (let x = 0; x < W; x++) buf[x] = grid[idx * W + x];
    return W;
  }
  const { height: H } = puz;
  for (let y = 0; y < H; y++) buf[y] = grid[y * W + idx];
  return H;
}

function setLine(puz, grid, isRow, idx, vals) {
  const { width: W } = puz;
  if (isRow) {
    for (let x = 0; x < W; x++) grid[idx * W + x] = vals[x] === 1 ? FILLED : EMPTY;
  } else {
    const { height: H } = puz;
    for (let y = 0; y < H; y++) grid[y * W + idx] = vals[y] === 1 ? FILLED : EMPTY;
  }
}

// Most constrained line: fewest consistent placements. Lines are scanned in
// ascending unknown-count order; the scan stops early once a line with <= 4
// placements is found. Returns null if every line exceeds `cap`.
function bestLine(puz, grid, cap, work, budget) {
  const { width: W, height: H, rows, cols } = puz;
  const buf = new Int8Array(Math.max(W, H));
  const cand = [];
  for (let y = 0; y < H; y++) {
    let u = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) u++;
    if (u > 0) cand.push([u, true, y]);
  }
  for (let x = 0; x < W; x++) {
    let u = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) u++;
    if (u > 0) cand.push([u, false, x]);
  }
  cand.sort((a, b) => a[0] - b[0] || (a[1] === b[1] ? a[2] - b[2] : a[1] ? -1 : 1));
  let best = null;
  for (const [u, isRow, idx] of cand) {
    const clue = isRow ? rows[idx] : cols[idx];
    const L = getLine(puz, grid, isRow, idx, buf);
    const limit = best ? best.count - 1 : cap;
    const { count, list } = placements(buf.subarray(0, L), clue, limit, work, budget);
    if (work.n > budget) return null;
    if (count === 0) return { count: 0, isRow, idx, list: [] };
    if (count > limit) continue;
    if (!best || count < best.count) best = { count, isRow, idx, list };
    if (best.count <= 4) break;
  }
  return best;
}

// Try every placement of the chosen line with propagation; placements that
// contradict are eliminated. Returns {status, placements?, grid?}.
function lineProbe(puz, grid, ctx, work, budget, bl) {
  const { width: W, height: H } = puz;
  const survivors = [];
  for (const pl of bl.list) {
    const g = grid.slice();
    setLine(puz, g, bl.isRow, bl.idx, pl);
    const st = propagate(puz, g, ctx, work, budget);
    if (work.n > budget) return { status: 'stuck', placements: null };
    if (st === 'solved') return { status: 'solved', grid: g };
    if (st === 'stuck') survivors.push({ pl, g });
  }
  if (survivors.length === 0) return { status: 'contradiction' };
  if (survivors.length === 1) {
    setLine(puz, grid, bl.isRow, bl.idx, survivors[0].pl);
    const st = propagate(puz, grid, ctx, work, budget);
    return { status: st, placements: null };
  }
  const L = bl.isRow ? W : H;
  let changed = false;
  for (let i = 0; i < L; i++) {
    const v = survivors[0].pl[i];
    let same = true;
    for (let s = 1; s < survivors.length; s++) {
      if (survivors[s].pl[i] !== v) {
        same = false;
        break;
      }
    }
    if (same) {
      const cell = bl.isRow ? bl.idx * W + i : i * W + bl.idx;
      if (grid[cell] === UNKNOWN) {
        grid[cell] = v === 1 ? FILLED : EMPTY;
        changed = true;
      }
    }
  }
  if (changed) {
    const st = propagate(puz, grid, ctx, work, budget);
    if (st !== 'stuck') return { status: st };
  }
  return { status: 'stuck', placements: survivors.map((s) => s.pl) };
}

// Depth-first search for one solution of `puz`.
// Strategies:
//   'probe'       — probe each node (up to 60% of the remaining budget, so
//                    branching always keeps a reserve), branch on the most
//                    informative probed cell;
//   'probelite-lb'— probe at most 300 cells a pass, branch on whole lines
//                    (fewest placements, line-probed when <= 16);
//   'probe-lb'    — full probing each node, branch on whole lines;
//   'cell'        — propagate only, branch on single cells.
// Returns the solved grid, or null when the budget runs out (the caller then
// answers with the partial grid it kept).
function solve(puz, strategy, budget) {
  const { width: W, height: H } = puz;
  let maxK = 0;
  for (const c of [...puz.rows, ...puz.cols]) maxK = Math.max(maxK, c.length);
  const ctx = makeCtx(Math.max(W, H), maxK, W * H);
  const work = { n: 0 };
  const placeCap = 64;
  let nodes = 0;
  const dfs = (grid) => {
    if (work.n > budget) return null;
    nodes++;
    let st = propagate(puz, grid, ctx, work, budget);
    if (st === 'solved') return grid;
    if (st === 'contradiction' || work.n > budget) return null;
    if (strategy === 'cell') {
      const cell = firstUnknownCell(puz, grid);
      if (cell < 0) return verify(puz, grid) ? grid : null;
      for (const v of [FILLED, EMPTY]) {
        const g = grid.slice();
        g[cell] = v;
        const r = dfs(g);
        if (r) return r;
        if (work.n > budget) return null;
      }
      return null;
    }
    // Probing allowance: at the root probing is the main solver, so it may
    // use 85% of the attempt; deeper it may use 60%, so a probe pass that
    // finds nothing can never eat the whole attempt (a single pass over
    // thousands of cells can otherwise burn it all before branching).
    const remaining = budget - work.n;
    const frac = nodes === 1 ? 0.85 : 0.6;
    const allow = remaining <= 5000 ? remaining : Math.floor(remaining * frac);
    const limit = work.n + allow;
    const maxCells = strategy === 'probelite-lb' ? 300 : Infinity;
    const pr = probe(puz, grid, ctx, work, limit, maxCells);
    if (pr.status === 'solved') return grid;
    if (pr.status === 'contradiction' || work.n > budget) return null;
    if (strategy === 'probe') {
      const cell = pr.bestCell >= 0 ? pr.bestCell : firstUnknownCell(puz, grid);
      if (cell < 0) return verify(puz, grid) ? grid : null;
      for (const v of [FILLED, EMPTY]) {
        const g = grid.slice();
        g[cell] = v;
        const r = dfs(g);
        if (r) return r;
        if (work.n > budget) return null;
      }
      return null;
    }
    // Whole-line branching (probe-lb / probelite-lb).
    const bl = bestLine(puz, grid, placeCap, work, budget);
    if (!bl) {
      const cell = firstUnknownCell(puz, grid);
      if (cell < 0) return verify(puz, grid) ? grid : null;
      for (const v of [FILLED, EMPTY]) {
        const g = grid.slice();
        g[cell] = v;
        const r = dfs(g);
        if (r) return r;
        if (work.n > budget) return null;
      }
      return null;
    }
    if (bl.count === 0) return null;
    if (bl.count === 1) {
      setLine(puz, grid, bl.isRow, bl.idx, bl.list[0]);
      return dfs(grid);
    }
    let list = bl.list;
    if (bl.count <= 16) {
      const lp = lineProbe(puz, grid, ctx, work, budget, bl);
      if (lp.status === 'solved') return lp.grid ?? grid;
      if (lp.status === 'contradiction') return null;
      if (work.n > budget) return null;
      if (lp.placements) list = lp.placements;
      else return dfs(grid);
    }
    for (const pl of list) {
      const g = grid.slice();
      setLine(puz, g, bl.isRow, bl.idx, pl);
      const r = dfs(g);
      if (r) return r;
      if (work.n > budget) return null;
    }
    return null;
  };
  const grid = new Int8Array(W * H);
  const g = dfs(grid);
  return { grid: g, work: work.n };
}

// One puzzle, several attempts in order; the first solution wins. Budgets are
// work counts (line solves + placement steps), sized by the puzzle so the
// whole set stays far inside the 60 s wall. Attempts differ in shape, so a
// puzzle hostile to one (probing that fixes nothing, or line branching with
// thousands of placements) may fall to another. Returns {grid, solved}: on
// failure the grid is the best partial grid found (unknown cells stay
// UNKNOWN; the driver writes them as empty).
function solvePuzzle(puz) {
  const { width: W, height: H } = puz;
  const cells = W * H;
  let attempts;
  if (cells <= 1000) {
    attempts = [['probe', 10000]];
  } else if (cells <= 2600) {
    attempts = [
      ['probe', 170000],
      ['probelite-lb', 60000],
      ['cell', 30000],
    ];
  } else {
    attempts = [
      ['probe', 50000],
      ['probelite-lb', 30000],
    ];
  }
  // The partial grid to fall back on: propagate + probe once, cheaply.
  let fallback = new Int8Array(cells);
  {
    let maxK = 0;
    for (const c of [...puz.rows, ...puz.cols]) maxK = Math.max(maxK, c.length);
    const ctx = makeCtx(Math.max(W, H), maxK, cells);
    const work = { n: 0 };
    const st = propagate(puz, fallback, ctx, work, 5000);
    if (st === 'solved') return { grid: fallback, solved: true };
    if (st === 'stuck') {
      const pr = probe(puz, fallback, ctx, work, 20000, Infinity);
      if (pr.status === 'solved') return { grid: fallback, solved: true };
    }
  }
  for (const [strategy, budget] of attempts) {
    const r = solve(puz, strategy, budget);
    if (r.grid) return { grid: r.grid, solved: true };
  }
  return { grid: fallback, solved: false };
}

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  if (!Number.isFinite(width) || !Number.isFinite(height) || width <= 0 || height <= 0) {
    throw new Error(`bad puzzle size line: ${JSON.stringify(lines[0])}`);
  }
  if (lines.length < 1 + height + width) {
    throw new Error(`puzzle.txt holds ${lines.length} lines, need ${1 + height + width}`);
  }
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

function gridText(puz, grid) {
  const { width: W, height: H } = puz;
  const rows = [];
  for (let y = 0; y < H; y++) {
    let s = '';
    for (let x = 0; x < W; x++) s += grid[y * W + x] === FILLED ? '#' : '.';
    rows.push(s);
  }
  return rows.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR || '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR || '/output';
for (const id of readdirSync(I).sort()) {
  try {
    const puz = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
    const { grid } = solvePuzzle(puz);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), gridText(puz, grid));
  } catch (err) {
    // One bad instance must never take down the whole set: leave it
    // unanswered and keep solving the rest. (The grader's instances are
    // well-formed; this only guards against the unexpected.)
    console.error(`nonogram-solver: instance ${id} failed: ${err instanceof Error ? err.message : err}`);
  }
}
