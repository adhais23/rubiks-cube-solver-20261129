// Rubik's Cube solver: Herbert Kociemba's two-phase algorithm, written from scratch
// in plain Node 22 JavaScript (standard library only, no dependencies, no network).
// Deterministic: node budgets only, never the wall clock, so two runs agree byte
// for byte on every solution file.
//
// One run answers a whole set: it reads /input/<id>/cube.txt (a 54-letter facelet
// string per instance), searches for a short solution in the half-turn metric with
// deterministic node budgets (never the wall clock, so two runs write identical
// bytes), and writes /output/<id>/solution.txt per instance.
//
// Phase 1 drives the cube into the subgroup G1 (corners and edges oriented, the
// four middle-slice edges in their slice) with an IDA* search over the twist (3^7),
// flip (2^11) and slice (C(12,4)) coordinates, pruned by the combined pair
// tables (twist,slice) and (flip,slice). Phase 2 finishes inside G1 with the ten
// G1 moves over the corner-permutation (8!), UD-edge-permutation (8!) and
// middle-edge-permutation (4!) coordinates, pruned by the combined pair tables
// (corner-perm,middle-perm) and (UD-edge-perm,middle-perm). The driver first
// secures a solution of at most 22 moves, then keeps searching for strictly
// shorter ones while its node budget lasts.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

const FACES = 'URFDLB';
const MOVE_NAMES = [];
for (let f = 0; f < 6; f++) for (const p of ['', '2', "'"]) MOVE_NAMES.push(FACES[f] + p);

// The six face turns as cubie permutations and orientation deltas, in U R F D L B
// order. Applying a move m to a cube c gives cp'[to] = c.cp[m.cp[to]] and
// co'[to] = (c.co[m.cp[to]] + m.co[to]) % 3, and likewise for the edges.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// Facelet positions (54-letter string, faces U R F D L B, nine facelets each).
// Corner slots URF UFL ULB UBR DFR DLF DBL DRB, edge slots UR UF UL UB DR DF DL
// DB FR FL BL BR; each entry lists the facelet indices of one cubie's stickers.
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

/** The cubie state a 54-letter facelet string names, or null when it names none. */
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    cp[i] = j;
    co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    ep[i] = j;
    eo[i] = o;
  }
  return { cp, co, ep, eo };
}

const TMP = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };

/** Applies move m (0..17) to a cubie state in place. */
function applyMove(c, m) {
  const b = BASIC[(m / 3) | 0];
  const n = (m % 3) + 1;
  for (let k = 0; k < n; k++) {
    for (let to = 0; to < 8; to++) { const f = b.cp[to]; TMP.cp[to] = c.cp[f]; TMP.co[to] = (c.co[f] + b.co[to]) % 3; }
    for (let to = 0; to < 12; to++) { const f = b.ep[to]; TMP.ep[to] = c.ep[f]; TMP.eo[to] = (c.eo[f] + b.eo[to]) % 2; }
    for (let i = 0; i < 8; i++) { c.cp[i] = TMP.cp[i]; c.co[i] = TMP.co[i]; }
    for (let i = 0; i < 12; i++) { c.ep[i] = TMP.ep[i]; c.eo[i] = TMP.eo[i]; }
  }
  return c;
}

function cloneCube(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}

/** The facelet string of a cubie state. */
function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}

function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// ------------------------------------------------------------------ coordinates
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function cnk(n, k) {
  if (n < k || k < 0) return 0;
  if (k > n / 2) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i > n - k; i--, j++) { s = (s * i) / j; }
  return s;
}

function twistOf(c) {
  let idx = 0;
  for (let i = 6; i >= 0; i--) idx = idx * 3 + c.co[i];
  return idx;
}
function flipOf(c) {
  let idx = 0;
  for (let i = 10; i >= 0; i--) idx = idx * 2 + c.eo[i];
  return idx;
}
// Rank of the four middle-slice edges (ep values 8..11) among the twelve slots,
// colex order: sum over the chosen positions p (0-based, ascending) of C(p, j+1).
// Flipped (494 - rank) so the solved cube, whose middle edges sit at the last
// four slots, has coordinate 0, the root of the pruning table.
function sliceOf(c) {
  let idx = 0, j = 0;
  for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) { idx += cnk(i, j + 1); j++; }
  return 494 - idx;
}
// Lehmer code of an 8-permutation (0..40319).
function perm8Of(p) {
  let idx = 0;
  for (let i = 0; i < 8; i++) {
    let smaller = 0;
    for (let j = i + 1; j < 8; j++) if (p[j] < p[i]) smaller++;
    idx += smaller * FACT[7 - i];
  }
  return idx;
}
function perm4Of(p) {
  let idx = 0;
  for (let i = 0; i < 4; i++) {
    let smaller = 0;
    for (let j = i + 1; j < 4; j++) if (p[j] < p[i]) smaller++;
    idx += smaller * FACT[3 - i];
  }
  return idx;
}

// ------------------------------------------------------------------ set from coordinate
function setTwist(c, idx) {
  let s = 0;
  for (let i = 0; i < 7; i++) { c.co[i] = idx % 3; s += c.co[i]; idx = (idx / 3) | 0; }
  c.co[7] = (3 - (s % 3)) % 3;
  for (let i = 0; i < 8; i++) c.cp[i] = i;
  for (let i = 0; i < 12; i++) { c.ep[i] = i; c.eo[i] = 0; }
}
function setFlip(c, idx) {
  let s = 0;
  for (let i = 0; i < 11; i++) { c.eo[i] = idx % 2; s += c.eo[i]; idx = (idx / 2) | 0; }
  c.eo[11] = s % 2;
  for (let i = 0; i < 8; i++) { c.cp[i] = i; c.co[i] = 0; }
  for (let i = 0; i < 12; i++) c.ep[i] = i;
}
function setSlice(c, idx) {
  idx = 494 - idx;
  const pos = [-1, -1, -1, -1];
  for (let j = 3; j >= 0; j--) {
    let p = j;
    while (cnk(p + 1, j + 1) <= idx) p++;
    idx -= cnk(p, j + 1);
    pos[j] = p;
  }
  let mid = 8, ud = 0;
  for (let i = 0; i < 12; i++) c.ep[i] = pos.includes(i) ? mid++ : ud++;
  for (let i = 0; i < 8; i++) { c.cp[i] = i; c.co[i] = 0; }
  for (let i = 0; i < 12; i++) c.eo[i] = 0;
}
function unrankPerm(avail, idx, out) {
  for (let i = 0; i < out.length; i++) {
    const f = FACT[out.length - 1 - i];
    const d = (idx / f) | 0;
    idx %= f;
    out[i] = avail.splice(d, 1)[0];
  }
}
function setCP(c, idx) {
  unrankPerm([0, 1, 2, 3, 4, 5, 6, 7], idx, c.cp);
  for (let i = 0; i < 8; i++) c.co[i] = 0;
  for (let i = 0; i < 12; i++) { c.ep[i] = i; c.eo[i] = 0; }
}
function setEP8(c, idx) {
  const p = new Array(8);
  unrankPerm([0, 1, 2, 3, 4, 5, 6, 7], idx, p);
  for (let i = 0; i < 8; i++) c.ep[i] = p[i];
  for (let i = 8; i < 12; i++) c.ep[i] = i;
  for (let i = 0; i < 8; i++) { c.cp[i] = i; c.co[i] = 0; }
  for (let i = 0; i < 12; i++) c.eo[i] = 0;
}
function setMP(c, idx) {
  const p = new Array(4);
  unrankPerm([0, 1, 2, 3], idx, p);
  for (let i = 0; i < 8; i++) { c.ep[i] = i; c.cp[i] = i; c.co[i] = 0; }
  for (let i = 0; i < 4; i++) c.ep[8 + i] = 8 + p[i];
  for (let i = 0; i < 12; i++) c.eo[i] = 0;
}

// ------------------------------------------------------------------ tables
// The ten moves of G1: U U2 U' D D2 D' R2 L2 F2 B2.
const G1_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const ALL_MOVES = [];
for (let m = 0; m < 18; m++) ALL_MOVES.push(m);
const IS_G1 = new Uint8Array(18);
for (const m of G1_MOVES) IS_G1[m] = 1;

// The moves allowed after a move of face f (no face twice running, opposite
// faces only in the order U D, R L, F B); last = 6 means "no previous move".
// NEXT1 holds move numbers, NEXT2 holds positions into G1_MOVES.
const NEXT1 = [];
const NEXT2 = [];
for (let last = 0; last <= 6; last++) {
  const n1 = [], n2 = [];
  for (let f = 0; f < 6; f++) {
    if (last !== 6 && (f === last || f === last - 3)) continue;
    for (let p = 0; p < 3; p++) n1.push(f * 3 + p);
  }
  for (let gi = 0; gi < 10; gi++) {
    const f = (G1_MOVES[gi] / 3) | 0;
    if (last !== 6 && (f === last || f === last - 3)) continue;
    n2.push(gi);
  }
  NEXT1.push(n1);
  NEXT2.push(n2);
}

let twistMove, flipMove, sliceMove, cpMove, epMove, mpMove;
let twistSlicePrune, flipSlicePrune, cpMpPrune, epMpPrune;

function buildMoveTable(nCoord, setFn, getFn, moves) {
  const table = new Uint16Array(nCoord * moves.length);
  const c = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
  for (let v = 0; v < nCoord; v++) {
    for (let mi = 0; mi < moves.length; mi++) {
      setFn(c, v);
      applyMove(c, moves[mi]);
      table[v * moves.length + mi] = getFn(c);
    }
  }
  return table;
}

function buildPrune(moveTable, nCoord, nMoves) {
  const dist = new Uint8Array(nCoord).fill(255);
  dist[0] = 0;
  const queue = [0];
  for (let head = 0; head < queue.length; head++) {
    const s = queue[head];
    const d = dist[s] + 1;
    for (let m = 0; m < nMoves; m++) {
      const ns = moveTable[s * nMoves + m];
      if (dist[ns] === 255) { dist[ns] = d; queue.push(ns); }
    }
  }
  return dist;
}

/**
 * A pruning table over a pair of coordinates: state i = a*sizeB + b, moved by
 * the two coordinates' move tables together. A pair distance is a far stronger
 * lower bound than the max of the two single distances.
 */
function buildCombinedPrune(moveA, sizeA, moveB, sizeB, nMoves) {
  const n = sizeA * sizeB;
  const dist = new Uint8Array(n).fill(255);
  dist[0] = 0;
  const queue = [0];
  for (let head = 0; head < queue.length; head++) {
    const s = queue[head];
    const a = (s / sizeB) | 0, b = s % sizeB;
    const d = dist[s] + 1;
    for (let mi = 0; mi < nMoves; mi++) {
      const ns = moveA[a * nMoves + mi] * sizeB + moveB[b * nMoves + mi];
      if (dist[ns] === 255) { dist[ns] = d; queue.push(ns); }
    }
  }
  return dist;
}

function initTables() {
  twistMove = buildMoveTable(2187, setTwist, twistOf, ALL_MOVES);
  flipMove = buildMoveTable(2048, setFlip, flipOf, ALL_MOVES);
  sliceMove = buildMoveTable(495, setSlice, sliceOf, ALL_MOVES);
  cpMove = buildMoveTable(40320, setCP, (c) => perm8Of(c.cp), G1_MOVES);
  epMove = buildMoveTable(40320, setEP8, (c) => perm8Of(c.ep.slice(0, 8)), G1_MOVES);
  mpMove = buildMoveTable(24, setMP, (c) => perm4Of([c.ep[8] - 8, c.ep[9] - 8, c.ep[10] - 8, c.ep[11] - 8]), G1_MOVES);
  twistSlicePrune = buildCombinedPrune(twistMove, 2187, sliceMove, 495, 18);
  flipSlicePrune = buildCombinedPrune(flipMove, 2048, sliceMove, 495, 18);
  cpMpPrune = buildCombinedPrune(cpMove, 40320, mpMove, 24, 10);
  epMpPrune = buildCombinedPrune(epMove, 40320, mpMove, 24, 10);
}

// ------------------------------------------------------------------ search
// Lower bounds: the max of the two combined pair-distances in each phase.
const h1 = (tw, fl, sl) => Math.max(twistSlicePrune[tw * 495 + sl], flipSlicePrune[fl * 495 + sl]);
const h2 = (cp, ep, mp) => Math.max(cpMpPrune[cp * 24 + mp], epMpPrune[ep * 24 + mp]);

let nodes = 0;
let nodeLimit = 0;
let stop = false;
let best = null;
let bestLen = 23;
let startCube = null;
const p1 = new Array(12);
const p2 = new Array(22);

function phase2DFS(cpi, epi, mpi, depth, limit, lastFace) {
  if (++nodes > nodeLimit) { stop = true; return null; }
  const h = h2(cpi, epi, mpi);
  if (depth === limit) return h === 0 ? p2.slice(0, depth) : null;
  if (depth + h > limit) return null;
  const next = NEXT2[lastFace];
  for (let k = 0; k < next.length; k++) {
    const gi = next[k];
    p2[depth] = G1_MOVES[gi];
    const r = phase2DFS(cpMove[cpi * 10 + gi], epMove[epi * 10 + gi], mpMove[mpi * 10 + gi], depth + 1, limit, (G1_MOVES[gi] / 3) | 0);
    if (r !== null) return r;
    if (stop) return null;
  }
  return null;
}

/** Tries every phase-2 depth from the lower bound up while the total stays
 * under bestLen, and keeps the first (shortest) completion it finds. */
function startPhase2(d1) {
  const c = cloneCube(startCube);
  for (let i = 0; i < d1; i++) applyMove(c, p1[i]);
  const cpi = perm8Of(c.cp);
  const epi = perm8Of(c.ep.slice(0, 8));
  const mpi = perm4Of([c.ep[8] - 8, c.ep[9] - 8, c.ep[10] - 8, c.ep[11] - 8]);
  const lastFace = d1 === 0 ? 6 : (p1[d1 - 1] / 3) | 0;
  const d2min = h2(cpi, epi, mpi);
  for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
    const sol = phase2DFS(cpi, epi, mpi, 0, d2, lastFace);
    if (sol !== null) {
      best = p1.slice(0, d1).concat(sol);
      bestLen = d1 + d2;
      return;
    }
    if (stop) return;
  }
}

function phase1(depth, togo, tw, fl, sl, lastFace) {
  if (++nodes > nodeLimit) { stop = true; return; }
  if (togo === 0) {
    // A phase-1 path ending in a G1 move is skipped: the same solution is
    // reached from the one-shorter prefix with that move opening phase 2.
    if (h1(tw, fl, sl) === 0 && (depth === 0 || !IS_G1[p1[depth - 1]])) startPhase2(depth);
    return;
  }
  if (h1(tw, fl, sl) > togo) return;
  const next = NEXT1[lastFace];
  for (let k = 0; k < next.length; k++) {
    const m = next[k];
    p1[depth] = m;
    phase1(depth + 1, togo - 1, twistMove[tw * 18 + m], flipMove[fl * 18 + m], sliceMove[sl * 18 + m], (m / 3) | 0);
    if (stop) return;
  }
}

/**
 * Solves one cube within a node share: phase 1 by iterative deepening over
 * its exact depth, phase 2 by iterative deepening over its depth, keeping
 * the shortest solution found until the share is spent or the target length
 * is reached. Returns {moves, spent}; moves is null when no solution of at
 * most 22 moves was found in the share, and prevBest when an earlier pass
 * already found one and nothing shorter turned up.
 */
function solveCube(start, share, targetLen, prevBest) {
  nodes = 0;
  nodeLimit = share;
  stop = false;
  best = prevBest ?? null;
  bestLen = best === null ? 23 : best.length;
  startCube = start;
  const tw0 = twistOf(start), fl0 = flipOf(start), sl0 = sliceOf(start);
  for (let d1 = 0; d1 < bestLen && bestLen > targetLen && !stop; d1++) {
    phase1(0, d1, tw0, fl0, sl0, 6);
  }
  return { moves: best, spent: nodes };
}

// ------------------------------------------------------------------ driver
export { fromFacelets, toFacelets, applyMove, cloneCube, isSolved, initTables, solveCube, twistOf, flipOf, sliceOf, setTwist, setFlip, setSlice, setCP, setEP8, setMP, perm8Of, perm4Of };
export const tables = () => ({ twistMove, flipMove, sliceMove, cpMove, epMove, mpMove, twistSlicePrune, flipSlicePrune, cpMpPrune, epMpPrune });
export const nodesUsed = () => nodes;

const isMain = process.argv[1] !== undefined && import.meta.url === pathToFileURL(process.argv[1]).href;
if (isMain) {
  const TOTAL_NODE_BUDGET = 250000000;

  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

  initTables();
  const ids = readdirSync(I).sort();
  const bests = new Array(ids.length).fill(null);
  let remaining = TOTAL_NODE_BUDGET;

  // Pass 1: every cube to at most 16 moves (or its share of the budget).
  for (let i = 0; i < ids.length; i++) {
    const id = ids[i];
    try {
      const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
      if (cube === null) throw new Error('no cube');
      if (isSolved(cube)) { bests[i] = []; continue; }
      const share = Math.floor(remaining / (ids.length - i));
      const r = solveCube(cube, share, 16, null);
      bests[i] = r.moves;
      remaining -= r.spent;
    } catch {
      bests[i] = null;
    }
  }
  // Pass 2: leftover budget pushes cubes above 15 moves one step shorter.
  if (remaining >= 400000) {
    for (let i = 0; i < ids.length; i++) {
      if (remaining < 200000) break;
      if (bests[i] === null || bests[i].length <= 15) continue;
      try {
        const cube = fromFacelets(readFileSync(join(I, ids[i], 'cube.txt'), 'utf8').trim());
        if (cube === null) throw new Error('no cube');
        const share = Math.floor(remaining / 2);
        const r = solveCube(cube, share, 15, bests[i]);
        if (r.moves !== null) bests[i] = r.moves;
        remaining -= r.spent;
      } catch {
        // keep the pass-1 solution
      }
    }
  }
  for (let i = 0; i < ids.length; i++) {
    const moves = bests[i] ?? [];
    mkdirSync(join(O, ids[i]), { recursive: true });
    writeFileSync(join(O, ids[i], 'solution.txt'), moves.map((m) => MOVE_NAMES[m]).join(' ') + '\n');
  }
}
