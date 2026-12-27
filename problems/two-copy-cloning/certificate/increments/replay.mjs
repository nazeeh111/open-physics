// Independent integer replay. Expand both projections on every pair of input
// rows. Multiply raw Pauli matrices before using any symmetry of the moments.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { gunzipSync } from "node:zlib";
import { createHash } from "node:crypto";

const sha = (data) => createHash("sha256").update(data).digest("hex");
function file(name, digest) {
  const f = readFileSync(new URL(name, import.meta.url));
  assert.equal(sha(f), digest);
  return gunzipSync(f);
}
// Read long integers as strings so that BigInt always sees every digit.
const read = (buf) =>
  JSON.parse(buf.toString("ascii").replace(/-?\d{16,}/g, '"$&"'));
function section(buf, start) {
  assert.equal(buf[start], 91);
  let depth = 0;
  for (let i = start; i < buf.length; ++i) {
    if (buf[i] === 91) ++depth;
    if (buf[i] === 93 && --depth === 0) return read(buf.subarray(start, i + 1));
  }
  throw new Error("incomplete array");
}
function factors() {
  const data = file(
    "../expanded/factors.json.gz",
    "2ea1064b685eb6e89856f42e2a2cdea6c3de9eb9c846f95ee0f7fb46579cd3d4",
  );
  function find(name) {
    const p = data.indexOf('"' + name + '":[');
    assert(p > 0);
    return p + name.length + 3;
  }
  const joint = section(data, find("joint"));
  const old = section(data, find("variations"));
  const desc = [];
  let p = find("squares");
  for (const n of [1784, 2166, 2362]) {
    p = data.indexOf("[[[[", p + 1);
    assert(p > 0);
    const rows = section(data, p + 1);
    assert.equal(rows.length, n);
    desc.push(rows.filter(([[x, a, b]]) => a.length + b.length < 2));
  }
  return { joint, old, desc };
}
const { joint, old, desc } = factors();
const d = read(
  file(
    "steps.json.gz",
    "434ac9f9bdaf85616b3bd20f5aa96a040ee11b5c25bed42119dd11d6418eb61b",
  ),
);
const shift = read(
  file(
    "../expanded/projection.json.gz",
    "40e4472afde122445b8d4782b0bb468c1bd70358314196adf9a5b8f42e0666f7",
  ),
);
const unit = 10n ** 12n,
  beta = 2301300000000n,
  kappa = BigInt(shift.at);
const gap = BigInt(d.gap),
  target = kappa - gap,
  M = 16n * 10n ** 34n;
assert.equal(kappa, 2299558953600n);
assert.equal(gap, 7200n);
const four = [0, 1, 2, 3];
const scale = (16n * M) / unit;
const abs = (x) => (x < 0n ? -x : x);
function dot(u, v) {
  assert.equal(u.length, v.length);
  let total = 0n;
  for (let i = 0; i < u.length; i++) total += u[i] * v[i];
  return total;
}
// Words contain local Pauli letters, with bit 6 selecting Bob.
const ops = (a, b) => a.concat(b.map((k) => k + 64));
const rev = (w) => w.slice().reverse();
const flip = (t) => ((t & 1) << 1) | (t >> 1);
const masks = [15, 12, 3, 0];
const axes4 = Array.from({ length: 16 }, (_, i) => i);
const bell = (x, k) => {
  const a = k & masks[x],
    b = k ^ a;
  return (a ? [x * 16 + a] : []).concat(b ? [64 + x * 16 + b] : []);
};
const maskOf = (w) => w.reduce((a, b) => a ^ (b & 15), 0);
// Exponents of i, ordered I, X, Y, Z.
const phase = [
  [0, 0, 0, 0],
  [0, 0, 1, 3],
  [0, 3, 0, 1],
  [0, 1, 3, 0],
];
const ph = axes4.map((i) =>
  axes4.map((j) => phase[i >> 2][j >> 2] + phase[i & 3][j & 3]),
);
const sign = (n) => {
  assert.equal(n & 1, 0);
  return n & 2 ? -1n : 1n;
};
const canonicalCache = new Map();
function canonical(x, y, A, B) {
  const rk = String.fromCharCode(x + 1, y + 1, ...A, 0, ...B);
  const memo = canonicalCache.get(rk);
  if (memo !== undefined) return memo;
  let best = "",
    parity = 0;
  // A factor i^p outside the real-part functional can matter for odd p.
  // Use the phase of the unrelabeled product as the initial convention.
  const basePhase = rawPhase(A.concat(B));
  for (const turn of [0, 1])
    for (const exchange of [0, 1])
      for (const swap of [0, 1]) {
        let i = turn ? y : x,
          j = turn ? x : y;
        if (exchange) {
          i = 3 - i;
          j = 3 - j;
        }
        if (swap) {
          i = flip(i);
          j = flip(j);
        }
        const L = exchange ? B : A,
          R = exchange ? A : B;
        const left = turn ? rev(L) : L,
          right = turn ? rev(R) : R;
        const h = (turn ? -1 : 1) * rawPhase(left.concat(right));
        const s = Number(sign(basePhase - h));
        const map = [[0], [0]];
        function relabel(k) {
          let q = k >> 4,
            p = k & 15;
          if (exchange) q = 3 - q;
          if (swap) {
            q = flip(q);
            p = (p >> 2) + ((p & 3) << 2);
          }
          function axis(b, t) {
            if (!map[b].includes(t)) map[b].push(t);
            return map[b].indexOf(t);
          }
          return 16 * q + 4 * axis(0, p >> 2) + axis(1, p & 3);
        }
        const key = String.fromCharCode(
          i + 1,
          j + 1,
          ...left.map(relabel),
          0,
          ...right.map(relabel),
        );
        if (!best || key < best) {
          best = key;
          parity = s;
        } else if (key === best && parity !== s) parity = 0;
      }
  const result = [best, BigInt(parity), basePhase];
  canonicalCache.set(rk, result);
  return result;
}
function rawPhase(w) {
  let p = 0,
    e = 0;
  for (const k of w) {
    const r = k & 15;
    e -= ph[p][r];
    p ^= r;
  }
  return e;
}
function classify(x, y, items) {
  const parts = [[], []];
  let ref = 0,
    e = 0;
  for (const op of items) {
    const w = parts[op >> 6],
      k = op & 63,
      p = k & 15;
    e -= ph[ref][p];
    ref ^= p;
    if (w.length && w[w.length - 1] >> 4 === k >> 4) {
      const a = w.pop() & 15;
      e += ph[a][p];
      if (a !== p) w.push(k - p + (a ^ p));
    } else w.push(k);
  }
  for (const w of [parts[1], parts[0]])
    if (w.length && w[0] >> 4 === x) {
      const p = w.shift() & 15;
      e -= ph[p][ref];
      ref ^= p;
    }
  for (const w of parts)
    if (w.length && w[w.length - 1] >> 4 === y) {
      const p = w.pop() & 15;
      e -= ph[ref][p];
      ref ^= p;
    }
  if (
    x === y &&
    ((!parts[0].length && ref & masks[x]) ||
      (!parts[1].length && ref & (15 ^ masks[x])))
  )
    return ["", 0n];
  const [key, s, f] = canonical(x, y, parts[0], parts[1]);
  return [key, s * sign(e - f)];
}
const ledger = new Map();
function plus(dst, key, t) {
  if (t !== 0n) dst.set(key, (dst.get(key) ?? 0n) + t);
}
function add(x, y, w, t, dst = ledger) {
  if (!t) return;
  const [key, s] = classify(x, y, w);
  plus(dst, key, t * s);
}
function original([x, y, a, b], t) {
  add(x, y, ops(a, b), t);
}
function express(h, x, [j, a, b], project = true) {
  const word = ops(a, b);
  if (!project) return [j, [[word, 16n]]];
  return [
    j,
    axes4.map((k) => [bell(x, k).concat(word), sign(ph[h][k] - ph[k][h])]),
  ];
}
function product([x, E], [y, F], t) {
  if (!t) return;
  for (const [u, p] of E) {
    const v = rev(u);
    for (const [w, q] of F) add(x, y, v.concat(w), t * p * q);
  }
}
const blocks = joint.concat(
  old.map(([h, g, f]) => [h, "bob", g.map(([x, w]) => [1, x, w]), [], f]),
);
const grid = [];
assert.equal(blocks.length, d.step.length);
for (const [l, [h, mode, g, inputs, f0]] of blocks.entries()) {
  const f = f0.map((r) => r.map(BigInt));
  const oldZ = inputs.map(([x, j, a, b], i) => [
    x,
    express(h, x, [j, a, b]),
    f[g.length + i],
  ]);
  if (l < 3)
    for (const x of four)
      grid.push(oldZ.filter((r) => r[0] === x).map((r) => r[1]));
  const [rows, t] = d.step[l];
  const delta = rows.map(([x, r], i) => {
    assert.equal(x, r[0]);
    const w = ops(r[1], r[2]);
    assert(
      w.length === 0 ||
        (w.length === 1 && ((x === 0 && w[0] > 64) || (x === 3 && w[0] < 64))),
    );
    assert.equal(maskOf(w), h);
    return [x, express(h, x, r, false), t[i].map(BigInt)];
  });
  // Q of the original list minus Q of the extended list. The new rows
  // have coefficients -T. The gate-only part cancels column by column.
  for (const [x, u, p] of oldZ)
    for (const [y, v, q] of oldZ) {
      if (x === y) product(u, v, (beta - kappa) * dot(p, q));
    }
  for (const [x, u, p] of delta) {
    for (const [y, v, q] of oldZ)
      product(u, v, 2n * dot(p, q) * (x === y ? kappa - unit : -unit));
    for (const [y, v, q] of delta)
      product(u, v, dot(p, q) * (x === y ? unit - kappa : unit));
    for (const [i, [party, y, a]] of g.entries()) {
      const w = a.map((j) => 64 * party + j);
      const v = 2n * unit * dot(p, f[i]);
      for (const j of four) {
        const factor = (x === y ? 1n : 0n) - (j === y ? 1n : 0n);
        product(u, [j, [[w, 16n]]], v * factor);
      }
    }
  }
  console.log("variation", l, ledger.size);
}
grid.push(d.rows.map((r) => express(0, 0, r, false)));
for (const [i, f] of d.factors) {
  const Y = f.map((r) => r.map(BigInt));
  assert.equal(grid[i].length, Y.length);
  for (const [a, v] of grid[i].entries())
    for (const [b, w] of grid[i].entries())
      product(v, w, -(10n ** 10n) * dot(Y[a], Y[b]));
}
console.log("positive matrices", ledger.size);
const perms = [];
for (const a of [1, 2, 3])
  for (const b of [1, 2, 3]) if (a !== b) perms.push([0, a, b, 6 - a - b]);
function weight(j, p) {
  return [
    1,
    3 * Number(p[1] === 1) - 1,
    Number(p[2] === 1) - Number(p[3] === 1),
    p[2] === 1 + (p[1] % 3) ? 1 : -1,
  ][j];
}
for (const [l, rows] of desc.entries()) {
  const matrix = shift.blocks[l][1].map((r) => r.map(BigInt));
  const terms = new Map();
  for (const [p, [[x, a, b], u, v]] of rows.entries()) {
    for (const f of perms)
      for (const g of perms) {
        const t = BigInt(weight(u, f) * weight(v, g));
        if (!t) continue;
        const r = ops(a, b).map(
          (k) => (k & 112) + 4 * f[(k >> 2) & 3] + g[k & 3],
        );
        const key = JSON.stringify([x, r]);
        if (!terms.has(key))
          terms.set(key, [x, r, Array(matrix.length).fill(0n)]);
        const a0 = terms.get(key)[2];
        for (const [j, n] of matrix[p].entries()) a0[j] += t * n;
      }
  }
  for (const [x, u, p] of terms.values())
    for (const [y, v, q] of terms.values())
      add(x, y, rev(u).concat(v), 64n * unit * dot(p, q));
}
for (const [key, orient, v] of shift.eigen)
  original(key, -1024n * 10n ** 10n * gap * BigInt(v));
console.log("pressures", ledger.size);
function half([x, y, a, b], side, v) {
  const seq = ops(a, b);
  for (const j of four)
    for (const p of axes4) {
      if (side === 1) add(x, j, seq.concat(bell(y, p)), v);
      else {
        assert.equal(side, -1);
        add(j, y, bell(x, p).concat(seq), v);
      }
    }
}
function rotations([x, y, a, b]) {
  const w = ops(a, b),
    relations = [];
  for (const slot of [4, 1])
    for (let j = -1; j < w.length; j++) {
      const parent = [maskOf(w), ...w];
      const axis = (u) => Math.floor(u / slot) & 3;
      const movable = (u) => [1, 2].includes(axis(u));
      if (!movable(parent[j + 1])) continue;
      const z = new Map();
      parent[j + 1] ^= 3 * slot;
      let h;
      for (const [i, p] of parent.entries())
        if (movable(p)) {
          const child = parent.slice();
          child[i] ^= 3 * slot;
          const op = child.slice(1);
          assert.equal(maskOf(op), child[0]);
          const temp = rawPhase(op.map(axis));
          if (h === undefined) h = temp;
          add(x, y, op, (axis(p) === 1 ? 1n : -1n) * sign(temp - h), z);
        }
      if ([...z.values()].some((t) => t !== 0n)) relations.push(z);
    }
  return relations;
}
let slope = 0n;
for (const [[op, key, r, b], weight0] of d.eq) {
  const weight = BigInt(weight0),
    v = weight * scale;
  if (op === "trial") {
    half(key, r, v / 16n);
    original(key, (-v / unit) * target);
    slope += abs(weight);
  } else if (op === "eig") {
    half(key, 1, 4n * v);
    half(key, -1, -4n * v);
  } else if (op === "diff") {
    for (const [t, a] of rotations(key)[r]) plus(ledger, t, v * a);
  } else {
    assert.equal(op, "skew");
    const w = ops(r, b);
    assert(!r.length || !b.length);
    assert.equal(maskOf(w), 0);
    for (const x of four) {
      add(key, x, w, 4n * v);
      add(key, x, rev(w), -4n * v);
    }
  }
}
const terms = [
  [0, 0],
  [1, 1],
  [0, 1],
  [0, 3],
  [1, 2],
];
const mass = [
  [9, -7],
  [-16, 16],
  [4, 0, 0, -16],
  [0, 8, 0, 0, -16],
  [4, 4, -16],
];
for (const [i, w] of d.linear.entries()) {
  assert(w >= 0);
  for (const [j, z] of mass[i].entries())
    add(...terms[j], [], (-scale / 16n) * BigInt(w) * BigInt(z));
}
const list = [];
let a = 0n,
  b = 0n;
function tuple(q) {
  return "(" + q.join(", ") + (q.length === 1 ? "," : "") + ")";
}
for (const [key, value] of ledger) {
  if (!value) continue;
  assert.equal(value % 16n, 0n);
  const v = value / 16n;
  const [p, q, ...w] = [...key].map((u) => u.charCodeAt(0));
  const i = p - 1,
    j = q - 1,
    r = w.indexOf(0);
  assert(r >= 0);
  list.push([
    key,
    "(" +
      i +
      ", " +
      j +
      ", " +
      tuple(w.slice(0, r)) +
      ", " +
      tuple(w.slice(r + 1)) +
      ") " +
      v +
      "\n",
  ]);
  if (!r && w.length === 1 && i === j) {
    if (i === 0) a += 4n * v;
    else {
      assert.equal(i, 1);
      b += 4n * v;
    }
  } else {
    const [u, l] = {
      "00": [4n, 0n],
      "01": [1n, 1n],
      "03": [1n, 0n],
      11: [0n, 4n],
      12: [0n, 2n],
    }["" + i + j];
    a -= u * abs(v);
    b -= l * abs(v);
  }
}
list.sort((r, s) => (r[0] < s[0] ? -1 : r[0] > s[0] ? 1 : 0));
const digest = sha(list.map((r) => r[1]).join(""));
const lo = 7n * a + 9n * b,
  hi = 8n * (a + b);
const value = lo < hi ? lo : hi;
console.log("ledger", list.length, digest);
console.log("slope", slope.toString(), "numerator", value.toString());
assert.equal(list.length, 642);
assert.equal(
  digest,
  "0e4f594541136a5636c07dd45f881816a236375beffade6c7dfefae7e852bdee",
);
assert(value * 400000n > (gap * 10n - 3999n) * 128n * M);
assert(4n * 9n * slope * 1000n < 32n * unit * 10n ** 8n);

// The earlier signed table, in the order 00, 01, 03, 11, 12.
// The cross term is bounded by (17a/15 + 15b/17)/4.
const d0 = 4599117811150727247005869062633302153754892677851235139991296n;
const d1 = 4599117811107059884713008233263318255930420998330539250658432n;
const [aa, ab, ae, bb, bm] = [
  73086705021075689623210451478582712285303539807189504n,
  24061898004488611636088234725135424570856866647499776n,
  2991159116157440262197629836403946344563991739626880n,
  94888989317660535681880559519047798243009627988757248n,
  12936817746097168477919518467419293487390819079346176n,
];
const left = 255n * (4n * (d0 + aa) + ae) + 289n * ab;
const right = 255n * (4n * (d1 + bb) + 2n * bm) + 225n * ab;
assert(left < right);
const costN = 4379n * left + 5621n * right,
  costD = 4n * 255n * 20000n * 10n ** 60n;
assert(costN * 10n * unit < (10n * kappa - 3999n) * costD);
// Write U=(cost - correction + trial * radius)/(4*(1+radius)).
const correctionN = 4n * value,
  correctionD = 128n * M * 10n ** 8n;
const rD = 32n * unit * 10n ** 8n,
  rN = 11n * (rD / 250n) + 4n * 9n * slope;
const num =
  (costN * correctionD - costD * correctionN) * unit * rD +
  target * rN * costD * correctionD;
const den = 4n * unit * costD * correctionD * (rD + rN);
function gcd(x, y) {
  while (y) [x, y] = [y, x % y];
  return x;
}
const g = gcd(num, den),
  u = num / g,
  z = den / g;
assert(2299558n * z < 4n * u * 10n ** 6n && 4n * u * unit < target * z);
assert.equal(
  u,
  382619709127575284183301380125578659557093966180735951816201504147n,
);
assert.equal(
  z,
  665553209199896252110781250000000000000000000000000000000000000000n,
);
console.log("upper", u.toString() + "/" + z.toString());
console.log("pass under the original signed comparison");
