// Deterministic nonogram solver for make.fun nonogram-solver-01-run-20261202.
// One run answers 10 instances (i001..i010) read from /input/<id>/puzzle.txt
// and writes /output/<id>/solution.txt for each.
//
// Method (written fresh in this build session):
//   * Exact line solving by dynamic programming: for every row/column, a
//     prefix table f (with a trailing-empty requirement), a plain prefix
//     table fp and a suffix table h over the clue blocks decide, for each
//     cell, whether some clue-consistent placement fills it and whether
//     some placement leaves it empty. Forced cells are fixed; a line with
//     no consistent placement is a contradiction. The same pass also counts
//     consistent placements (capped), which guides the search.
//   * Constraint propagation to a fixed point over all rows and columns.
//   * Depth-first search when propagation stalls: branch on the placements
//     of the most constrained line (fewest consistent placements), trying
//     each in turn with propagation after every step.
//   * The search is cut off by a deterministic work budget (counted line
//     solves), never by the wall clock, so two executions write identical
//     bytes. Unsolved puzzles still get a well-formed grid (unknown cells
//     written as '.').
// Only Node built-ins are used; no network, no clock reads, no environment.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Total deterministic work budget for the whole set of 10 puzzles.
// One unit is roughly one line solve; tuned on the practice set so the
// slowest run stays well inside the 60 s wall budget.
const TOTAL_BUDGET = 500000;
const COUNT_CAP = 128;

let work = 0; // work spent so far (deterministic counter)
let workLimit = TOTAL_BUDGET; // cap for the puzzle currently being solved

// Scratch buffers for the line DP tables, grown on demand and reused
// across calls (line solving is never re-entrant here).
let scrN = 0;
let scrK = 0;
let SF; // f, (n+1)*(k+1)
let SFP; // fp
let SH; // h
let SCNT; // placement counts, capped
let SEMPTY; // prefix sums of EMPTY cells, length n+1
let SFORCED; // forced-cell output, length n
let SFILL; // difference array for fillable cells, length n+1

function ensureScratch(n, k) {
  if (n <= scrN && k <= scrK) return;
  scrN = Math.max(n, scrN);
  scrK = Math.max(k, scrK);
  const size = (scrN + 1) * (scrK + 1);
  SF = new Uint8Array(size);
  SFP = new Uint8Array(size);
  SH = new Uint8Array(size);
  SCNT = new Uint16Array(size);
  SEMPTY = new Int32Array(scrN + 1);
  SFORCED = new Int8Array(scrN);
  SFILL = new Int32Array(scrN + 1);
}

function parsePuzzle(text) {
  const lines = text.split('\n');
  const dims = lines[0].trim().split(/\s+/).map(Number);
  const width = dims[0];
  const height = dims[1];
  const rows = [];
  const cols = [];
  for (let r = 0; r < height; r++) {
    const t = (lines[1 + r] || '0').trim();
    rows.push(t === '0' ? [] : t.split(/\s+/).map(Number));
  }
  for (let c = 0; c < width; c++) {
    const t = (lines[1 + height + c] || '0').trim();
    cols.push(t === '0' ? [] : t.split(/\s+/).map(Number));
  }
  // Slack per line: cells left over after the minimum-length placement.
  // Together with the unknown-cell count it picks the branching line
  // without any cached state (a shared placement-count cache goes stale
  // across sibling subtrees, which once caused false pruning).
  const slackOf = (clue, n) => {
    let s = n;
    for (let j = 0; j < clue.length; j++) s -= clue[j];
    return s - Math.max(0, clue.length - 1);
  };
  const rowSlack = rows.map((cl) => slackOf(cl, width));
  const colSlack = cols.map((cl) => slackOf(cl, height));
  const allRows = [];
  const allCols = [];
  for (let r = 0; r < height; r++) allRows.push(r);
  for (let c = 0; c < width; c++) allCols.push(c);
  return { width, height, rows, cols, rowSlack, colSlack, allRows, allCols };
}

// Solve one line exactly. cells: Int8Array length n, clue: number[].
// Returns null on contradiction; otherwise the number of consistent
// placements (capped at COUNT_CAP+1), and SFORCED[0..n) holds the forced
// cells (UNKNOWN where still free). Tables stay in scratch until the next
// lineSolve call.
function lineSolve(cells, n, clue) {
  work += 1;
  const k = clue.length;
  ensureScratch(n, k);
  const W = scrK + 1; // row stride in the flat tables
  const f = SF;
  const fp = SFP;
  const h = SH;
  const cnt = SCNT;
  const epre = SEMPTY;
  epre[0] = 0;
  for (let i = 0; i < n; i++) epre[i + 1] = epre[i] + (cells[i] === EMPTY ? 1 : 0);
  const blockFits = (s, L) => s + L <= n && epre[s + L] - epre[s] === 0;

  // Only the boundary entries need explicit zeroing: the recurrences write
  // every other cell, but f[0][j>0], h[n][j<k] and cnt[n][j<k] are only
  // ever read, so they must be 0 rather than stale data from a previous
  // line solve reusing the scratch buffers.
  for (let j = 0; j <= k; j++) { f[j] = 0; fp[j] = 0; h[n * W + j] = 0; cnt[n * W + j] = 0; }
  f[0] = 1;
  fp[0] = 1;
  for (let i = 1; i <= n; i++) {
    if (cells[i - 1] !== FILLED) {
      f[i * W] = f[(i - 1) * W];
      fp[i * W] = fp[(i - 1) * W];
    } else {
      f[i * W] = 0;
      fp[i * W] = 0;
    }
    for (let j = 1; j <= k; j++) {
      const L = clue[j - 1];
      let v = 0;
      if (cells[i - 1] !== FILLED && f[(i - 1) * W + j]) v = 1;
      if (!v && i - 1 >= L && cells[i - 1] !== FILLED) {
        const s = i - 1 - L;
        if (f[s * W + j - 1] && blockFits(s, L)) v = 1;
      }
      f[i * W + j] = v;
      let w = 0;
      if (cells[i - 1] !== FILLED && fp[(i - 1) * W + j]) w = 1;
      if (!w && i >= L) {
        const s = i - L;
        // The blocks before this one must end with cell s-1 empty (the
        // separator), so use f, not fp, for the prefix: fp would let the
        // previous block end exactly at s-1 and merge with this one.
        if ((s === 0 || cells[s - 1] !== FILLED) && f[s * W + j - 1] && blockFits(s, L)) w = 1;
      }
      fp[i * W + j] = w;
    }
  }
  // Suffix tables, bottom-up. cnt counts placements, capped at COUNT_CAP+1.
  h[n * W + k] = 1;
  cnt[n * W + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const row = i * W;
    const nxt = (i + 1) * W;
    if (cells[i] !== FILLED) {
      h[row + k] = h[nxt + k];
      cnt[row + k] = cnt[nxt + k];
    } else {
      h[row + k] = 0;
      cnt[row + k] = 0;
    }
    for (let j = k - 1; j >= 0; j--) {
      const L = clue[j];
      let v = 0;
      let c = 0;
      if (cells[i] !== FILLED) {
        v = h[nxt + j];
        c = cnt[nxt + j];
      }
      if (blockFits(i, L)) {
        if (i + L === n) {
          if (j + 1 === k) { v = 1; c += 1; }
        } else if (cells[i + L] !== FILLED && h[(i + L + 1) * W + j + 1]) {
          v = 1;
          c += cnt[(i + L + 1) * W + j + 1];
        }
      }
      h[row + j] = v;
      cnt[row + j] = c > COUNT_CAP ? COUNT_CAP + 1 : c;
    }
  }
  if (!h[0]) return null;
  const total = cnt[0];
  // Forced cells. First mark, per block, every cell covered by some
  // feasible start of that block (difference array, O(nk) total).
  const fillDiff = SFILL;
  for (let p = 0; p <= n; p++) fillDiff[p] = 0;
  for (let j = 0; j < k; j++) {
    const L = clue[j];
    for (let s = 0; s + L <= n; s++) {
      if (!f[s * W + j] || !blockFits(s, L)) continue;
      if (s + L === n) {
        if (j + 1 !== k) continue;
      } else if (cells[s + L] !== FILLED && h[(s + L + 1) * W + j + 1]) {
        // suffix fits
      } else {
        continue;
      }
      fillDiff[s] += 1;
      fillDiff[s + L] -= 1;
    }
  }
  let fillRun = 0;
  for (let p = 0; p < n; p++) {
    fillRun += fillDiff[p];
    const canFill = fillRun > 0 ? 1 : 0;
    let canEmpty = 0;
    if (cells[p] !== FILLED) {
      for (let j = 0; j <= k; j++) {
        if (fp[p * W + j] && h[(p + 1) * W + j]) { canEmpty = 1; break; }
      }
    }
    SFORCED[p] = canFill && !canEmpty ? FILLED : !canFill && canEmpty ? EMPTY : UNKNOWN;
  }
  return total;
}

// Enumerate all consistent placements of a line (arrays of block starts),
// or null when there are more than cap. Recomputes the DP tables.
function enumeratePlacements(cells, n, clue, cap) {
  const total = lineSolve(cells, n, clue);
  if (total === null || total > cap) return null;
  const k = clue.length;
  const W = scrK + 1;
  const f = SF;
  const h = SH;
  const epre = SEMPTY;
  const blockFits = (s, L) => s + L <= n && epre[s + L] - epre[s] === 0;
  const placements = [];
  const starts = new Array(k);
  const rec = (j, minS) => {
    if (j === k) {
      placements.push(starts.slice());
      return;
    }
    const L = clue[j];
    for (let s = minS; s + L <= n; s++) {
      if (!f[s * W + j] || !blockFits(s, L)) continue;
      if (s + L === n) {
        if (j + 1 !== k) continue;
      } else if (cells[s + L] !== FILLED && h[(s + L + 1) * W + j + 1]) {
        // ok
      } else {
        continue;
      }
      starts[j] = s;
      rec(j + 1, s + L + 1);
    }
  };
  rec(0, 0);
  return placements;
}

// Propagate line solving over the grid to a fixed point.
// Only the seeded lines are solved at first (seedR/seedC null = all
// lines); lines whose cells change mark the crossing lines dirty, so the
// fixed point is exact while a call after a small change only re-solves
// the lines that change can affect. Returns false on contradiction.
// puz.rowCnt/colCnt are refreshed for every line solved.
function propagate(puz, grid, seedR, seedC) {
  const { width, height, rows, cols } = puz;
  const rowDirty = new Uint8Array(height);
  const colDirty = new Uint8Array(width);
  if (seedR === null) {
    rowDirty.fill(1);
    colDirty.fill(1);
  } else {
    for (const r of seedR) rowDirty[r] = 1;
    for (const c of seedC) colDirty[c] = 1;
  }
  const line = new Int8Array(Math.max(width, height));
  let changed = true;
  while (changed) {
    changed = false;
    for (let r = 0; r < height; r++) {
      if (!rowDirty[r]) continue;
      rowDirty[r] = 0;
      for (let c = 0; c < width; c++) line[c] = grid[r * width + c];
      const res = lineSolve(line, width, rows[r]);
      if (res === null) return false;
      for (let c = 0; c < width; c++) {
        if (SFORCED[c] !== UNKNOWN && grid[r * width + c] === UNKNOWN) {
          grid[r * width + c] = SFORCED[c];
          colDirty[c] = 1;
          changed = true;
        }
      }
    }
    for (let c = 0; c < width; c++) {
      if (!colDirty[c]) continue;
      colDirty[c] = 0;
      for (let r = 0; r < height; r++) line[r] = grid[r * width + c];
      const res = lineSolve(line, height, cols[c]);
      if (res === null) return false;
      for (let r = 0; r < height; r++) {
        if (SFORCED[r] !== UNKNOWN && grid[r * width + c] === UNKNOWN) {
          grid[r * width + c] = SFORCED[r];
          rowDirty[r] = 1;
          changed = true;
        }
      }
    }
  }
  return true;
}

function isSolved(grid) {
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return false;
  return true;
}

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

const PROBE_MAX_DEPTH = 8; // only probe near the top of the search tree
const PROBE_CELLS = 24; // unknown cells of one line probed per round
const PROBE_ROUNDS = 3; // probe rounds per search node

let searchNodes = 0;

// Try setting cell (r, c) to v on a copy and propagate (only the cell's
// row and column can change at first). Returns the propagated grid, or
// null on contradiction.
function tryCell(puz, grid, r, c, v) {
  const g2 = grid.slice();
  g2[r * puz.width + c] = v;
  if (!propagate(puz, g2, [r], [c])) return null;
  return g2;
}

// The branching line: fewest unknown cells, ties broken by least slack.
// Computed fresh from the grid every time, so it can never go stale.
function pickBranchLine(puz, grid) {
  const { width, height, rowSlack, colSlack } = puz;
  let best = null;
  for (let r = 0; r < height; r++) {
    let unk = 0;
    for (let c = 0; c < width; c++) if (grid[r * width + c] === UNKNOWN) unk++;
    if (unk > 0 && (best === null || unk < best.unk ||
        (unk === best.unk && rowSlack[r] < best.slack))) {
      best = { isRow: true, idx: r, unk, slack: rowSlack[r] };
    }
  }
  for (let c = 0; c < width; c++) {
    let unk = 0;
    for (let r = 0; r < height; r++) if (grid[r * width + c] === UNKNOWN) unk++;
    if (unk > 0 && (best === null || unk < best.unk ||
        (unk === best.unk && colSlack[c] < best.slack))) {
      best = { isRow: false, idx: c, unk, slack: colSlack[c] };
    }
  }
  return best;
}

// Probing: for unknown cells of the most constrained line, try both values
// with propagation. A value that contradicts fixes the cell to the other
// value; cells both branches agree on are fixed too. Returns false when a
// probe proves the node dead, 'budget' when the work budget ran out, true
// otherwise (grid possibly more filled).
function probe(puz, grid) {
  const { width, height } = puz;
  for (let round = 0; round < PROBE_ROUNDS; round++) {
    const best = pickBranchLine(puz, grid);
    if (best === null) return true;
    const cands = [];
    if (best.isRow) {
      for (let c = 0; c < width && cands.length < PROBE_CELLS; c++) {
        if (grid[best.idx * width + c] === UNKNOWN) cands.push([best.idx, c]);
      }
    } else {
      for (let r = 0; r < height && cands.length < PROBE_CELLS; r++) {
        if (grid[r * width + best.idx] === UNKNOWN) cands.push([r, best.idx]);
      }
    }
    if (cands.length === 0) return true;
    let fixedAny = false;
    for (const [r, c] of cands) {
      if (grid[r * width + c] !== UNKNOWN) continue;
      if (work >= workLimit) return 'budget';
      const gF = tryCell(puz, grid, r, c, FILLED);
      if (gF === null) {
        grid[r * width + c] = EMPTY;
        if (!propagate(puz, grid, [r], [c])) return false;
        fixedAny = true;
        break;
      }
      if (work >= workLimit) return 'budget';
      const gE = tryCell(puz, grid, r, c, EMPTY);
      if (gE === null) {
        grid[r * width + c] = FILLED;
        if (!propagate(puz, grid, [r], [c])) return false;
        fixedAny = true;
        break;
      }
      // Cells both branches agree on are forced in every solution.
      let common = false;
      const chR = [];
      const chC = [];
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && gF[i] !== UNKNOWN && gF[i] === gE[i]) {
          grid[i] = gF[i];
          common = true;
        }
      }
      if (common) {
        // Seed the rows/columns that hold a newly fixed cell.
        const seenR = new Uint8Array(height);
        const seenC = new Uint8Array(width);
        for (let i = 0; i < grid.length; i++) {
          if (gF[i] !== UNKNOWN && gF[i] === gE[i]) {
            const rr = Math.floor(i / width);
            const cc = i % width;
            if (!seenR[rr]) { seenR[rr] = 1; chR.push(rr); }
            if (!seenC[cc]) { seenC[cc] = 1; chC.push(cc); }
          }
        }
        if (!propagate(puz, grid, chR, chC)) return false;
        fixedAny = true;
        break;
      }
    }
    if (!fixedAny) return true;
    if (isSolved(grid)) return true;
  }
  return true;
}

// Depth-first search with propagation. seedR/seedC are the lines that may
// have changed since the parent's fixed point (null = all lines, for the
// root call). Returns a solved grid or null.
function search(puz, grid, depth, seedR, seedC) {
  searchNodes++;
  if (!propagate(puz, grid, seedR, seedC)) return null;
  if (isSolved(grid)) return grid;
  if (work >= workLimit) return null;
  if (depth <= PROBE_MAX_DEPTH) {
    const pr = probe(puz, grid);
    if (pr === false) return null;
    if (isSolved(grid)) return grid;
    if (work >= workLimit) return null;
  }
  const { width, height, rows, cols, allRows, allCols } = puz;
  // Branch on the most constrained line (fewest unknowns, least slack).
  const best = pickBranchLine(puz, grid);
  if (best === null) return null; // no unknown cells but not solved: unreachable
  const bn = best.isRow ? width : height;
  const bclue = best.isRow ? rows[best.idx] : cols[best.idx];
  let cells;
  if (best.isRow) {
    cells = new Int8Array(width);
    for (let c = 0; c < width; c++) cells[c] = grid[best.idx * width + c];
  } else {
    cells = new Int8Array(height);
    for (let r = 0; r < height; r++) cells[r] = grid[r * width + best.idx];
  }
  const placements = enumeratePlacements(cells, bn, bclue, COUNT_CAP);
  if (placements !== null) {
    // Branch on the placements of the line.
    for (const starts of placements) {
      if (work >= workLimit) return null;
      work += 1;
      const g2 = grid.slice();
      const clue = bclue;
      let sR;
      let sC;
      if (best.isRow) {
        const r = best.idx;
        for (let c = 0; c < width; c++) g2[r * width + c] = EMPTY;
        for (let j = 0; j < clue.length; j++) {
          for (let p = starts[j]; p < starts[j] + clue[j]; p++) g2[r * width + p] = FILLED;
        }
        // The row changed: it and every column must be re-solved.
        sR = [r];
        sC = allCols;
      } else {
        const c = best.idx;
        for (let r = 0; r < height; r++) g2[r * width + c] = EMPTY;
        for (let j = 0; j < clue.length; j++) {
          for (let p = starts[j]; p < starts[j] + clue[j]; p++) g2[p * width + c] = FILLED;
        }
        sR = allRows;
        sC = [c];
      }
      const solved = search(puz, g2, depth + 1, sR, sC);
      if (solved !== null) return solved;
    }
    return null;
  }
  // Too many placements to enumerate: branch on one unknown cell of the
  // line instead (filled first). Never prune here: the line is feasible.
  const target = best;
  if (target === null) return null;
  let br = -1;
  let bc = -1;
  if (target.isRow) {
    for (let c = 0; c < width; c++) {
      if (grid[target.idx * width + c] === UNKNOWN) { br = target.idx; bc = c; break; }
    }
  } else {
    for (let r = 0; r < height; r++) {
      if (grid[r * width + target.idx] === UNKNOWN) { br = r; bc = target.idx; break; }
    }
  }
  if (br < 0) return null;
  for (const v of [FILLED, EMPTY]) {
    if (work >= workLimit) return null;
    work += 1;
    const g2 = grid.slice();
    g2[br * width + bc] = v;
    const solved = search(puz, g2, depth + 1, [br], [bc]);
    if (solved !== null) return solved;
  }
  return null;
}

function solvePuzzle(puz) {
  const grid = new Int8Array(puz.width * puz.height);
  const solved = search(puz, grid, 0, null, null);
  return solved !== null ? solved : grid;
}

function gridText(puz, grid) {
  const out = [];
  for (let r = 0; r < puz.height; r++) {
    let s = '';
    for (let c = 0; c < puz.width; c++) {
      s += grid[r * puz.width + c] === FILLED ? '#' : '.';
    }
    out.push(s);
  }
  return out.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
let remaining = TOTAL_BUDGET;
for (let i = 0; i < ids.length; i++) {
  const id = ids[i];
  const puz = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const left = ids.length - i;
  // This puzzle may use up to 2.5x an equal share of what is left.
  workLimit = work + Math.floor((remaining / left) * 2.5);
  const before = work;
  searchNodes = 0;
  const solved = solvePuzzle(puz);
  remaining = TOTAL_BUDGET - work;
  if (process.env.MAKEFUN_DEBUG) {
    console.error(id, puz.width + 'x' + puz.height, 'work', work - before,
      'nodes', searchNodes, 'unknown', countUnknown(solved));
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puz, solved));
}
