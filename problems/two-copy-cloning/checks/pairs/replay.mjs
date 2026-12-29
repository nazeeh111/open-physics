// Verify the two-copy comparison with two movable labels independently using dyadic intervals.
// No numerical eigenvalues are used. Run with a recent Node.js.
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import assert from "node:assert/strict";

const range = (n) => Array.from({ length: n }, (_, i) => i);
function lines(file, hash) {
  const raw = readFileSync(new URL(file, import.meta.url));
  assert.equal(createHash("sha256").update(raw).digest("hex"), hash);
  return raw
    .toString("ascii")
    .trim()
    .split("\n")
    .map((s) => s.split(" ").map(BigInt));
}

const mode = process.argv[2];
assert(["joint", "separate"].includes(mode));
const joint = mode === "joint";
const nulls = lines(
  mode + "-kernel.txt",
  joint
    ? "8f16a39d416ef4f31326c30aba70012846e9b9c5de05892ad00286399306e721"
    : "8e20048c0bf1375695291dfbf72710cf2a617f288b08f471e91216ba356be2d0",
);
const coeff = lines(
  mode + "-multipliers.txt",
  joint
    ? "a3b22b47e39043fd2e908924eb8db2cce954ee6ad2c22e8532f5dfd79397816d"
    : "c41dd349115c0cfbcf4c3d718cea07db93b583ca20b31525f65a752550dd5a71",
);
const penalty = [1n, 100000n];
const eps2 = joint ? [67n ** 2n, 250n ** 2n] : [1n ** 2n, 10n ** 2n];
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const lcm = (a, b) => (a / gcd(a, b)) * b;
const den = coeff.reduce(
  (s, a) => lcm(s, a.at(-1) * eps2[1]),
  lcm(32n, penalty[1]),
);
const zero = [0n, 0n, 0n];
const one = [1n, 0n, 0n];
const T = [0n, 1n, 0n];
const sum = (a, b) => a.map((x, k) => x + b[k]);
const times = (a, n) => a.map((x) => x * n);
function prod(a, b) {
  const c = [0n, 0n, 0n, 0n, 0n];
  for (let i of range(3)) for (let j of range(3)) c[i + j] += a[i] * b[j];
  for (let k of [4, 3]) {
    c[k - 1] += 17n * c[k];
    c[k - 2] += 4n * c[k];
    c[k - 3] -= 4n * c[k];
  }
  return c.slice(0, 3);
}
const scaled = (a, d = 1n) => {
  assert(d > 0n && den % d === 0n);
  return times(a, den / d);
};

const n = joint ? 1548 : 1148,
  H = range(n).map(() => new Map());
function add(i, j, v) {
  assert(i >= 0 && i < n && j >= 0 && j < n);
  const row = H[i],
    w = sum(row.get(j) ?? zero, v);
  if (w.every((t) => t === 0n)) row.delete(j);
  else row.set(j, w);
}

// Use the explicit physical row tables for each case.
const bit = range(2),
  four = range(4),
  eight = range(8);
const nx = joint ? 18 : 14,
  nz = joint ? 16 : 14,
  dimension = nx * nx + 4 * nz * nz,
  pk = 2 * nx + 4 * nz;
assert.equal(n, dimension + 2 * pk);
function x(a, b) {
  return a < 0 || b < 0 ? -1 : nx * a + b;
}
function z(i, j, k, l) {
  return nx * nx + ((2 * i + j) * nz + k) * nz + l;
}
const exchange = range(dimension).map((i) => {
  if (i < nx * nx) return x(i % nx, Math.floor(i / nx));
  const ix = i - nx * nx;
  const col = ix % nz,
    row = Math.floor(ix / nz) % nz,
    sector = Math.floor(ix / (nz * nz));
  return z(sector % 2, Math.floor(sector / 2), col, row);
});
for (let i of range(dimension)) assert.equal(exchange[exchange[i]], i);
const original = joint
  ? [
      [0, 3, 5, 6],
      [4, 7, 2, 1],
    ]
  : [
      [0, 3, 5, 1],
      [4, 7, 2, 6],
    ];
const physical = joint
  ? [
      [0, 15, 14, 1, -1, 4, 5, -1],
      [-1, 17, 16, -1, 12, 8, 9, 13],
    ]
  : [
      [0, 6, 11, 4, -1, 10, 7, -1],
      [-1, 8, 13, -1, 5, 12, 9, 1],
    ];
const second = joint
  ? [0, 15, 14, 3, 12, 8, 9, 13]
  : [0, 10, 13, 8, 9, 12, 11, 7];
function insert(i, j, a, b) {
  const r = x(physical[i][a], physical[j][b]);
  const t = z(i, j, second[a], second[b]);
  return r < 0 ? [t] : [r, t];
}
const s4 = scaled([4n, 17n, -1n], 8n);
for (let i of bit)
  for (let j of bit) {
    for (let a of four)
      for (let b of four) {
        const r = x(a, b),
          t = z(i, j, original[i][a], original[j][b]);
        add(r, r, s4);
        add(r, t, scaled(times(one, -1n)));
        add(t, r, scaled(times(one, -1n)));
      }
    for (let a of eight)
      for (let b of eight) {
        const t = z(i, j, a, b);
        add(t, t, s4);
      }
  }
// Diagonal and mixed terms of the exact inverse of the endpoint matrix.
const self = scaled([0n, -17n, 1n], 32n),
  cross = scaled([-1n, 1n, 0n], 16n);
for (let a of bit)
  for (let b of bit)
    for (let r of bit)
      for (let h of bit) {
        const L = [],
          R = [];
        for (let i of bit)
          for (let j of bit) {
            L.push(...insert(i, j, 4 * i + 2 * j + r, 4 * b + 2 * a + h));
            R.push(...insert(i, j, 4 * a + 2 * b + r, 4 * j + 2 * i + h));
          }
        for (let Y of [L, R]) for (let a of Y) for (let b of Y) add(a, b, self);
        for (let a of L)
          for (let b of R) {
            add(a, b, cross);
            add(b, a, cross);
          }
      }
const minus = scaled(times(one, -penalty[0]), penalty[1]);
for (let a of four)
  for (let b of four)
    if (a !== b && (a >= 2 || b >= 2)) add(x(a, b), x(a, b), minus);

for (let [a, b] of joint
  ? [
      [2, 6],
      [2, 7],
      [2, 8],
      [2, 9],
      [3, 6],
      [3, 7],
      [3, 8],
      [3, 9],
    ]
  : [
      [2, 11],
      [2, 12],
      [3, 6],
      [3, 9],
    ]) {
  for (let u of [x(a, b), x(b, a)]) add(u, u, minus);
}
const groups = joint
  ? { 4: [4], 7: [7], 21: [10, 11], 5621: [5, 6, 2, 1] }
  : { 3: [3], 4: [4], 16: [1, 6], 52: [5, 2] };
const rotation = joint ? 5621 : 52;
const width = joint ? 2 : 1;
function pair(id, a) {
  const D = groups[id],
    n0 = (D.length === 1 ? 1 : 2) * nx;
  if (a < n0) {
    const b = a % nx,
      i = Math.floor(a / nx);
    if (id === 3) return [[x(1, b)], [x(4, b)]];
    if (id === 4) return [[x(0, b)], [x(joint ? 12 : 5, b)]];
    if (id === 7) return [[x(1, b)], [x(13, b)]];
    if (id === 21)
      return [
        [x(6 + 4 * i, b), x(7 + 4 * i, b)],
        [x(14 + 2 * i, b), x(15 + 2 * i, b)],
      ];
    if (id === 5621)
      return [
        i === 0 ? [x(2, b), x(3, b), -1, -1] : [-1, -1, x(2, b), x(3, b)],
        four.map((k) => x(4 + 4 * i + k, b)),
      ];
    const r = id === 16 ? 6 : 10,
      d = id === 16 ? 3 : 2;
    return [
      i === 0 ? [x(d, b), -1] : [-1, x(d, b)],
      [x(r + 2 * i, b), x(r + 2 * i + 1, b)],
    ];
  }
  const y = a - n0,
    i = Math.floor(y / (nz * 2)),
    j = Math.floor(y / nz) % 2,
    b = y % nz;
  assert(i < 2);
  const dest =
    id === 5621
      ? [8, 9, 10, 11]
      : id === 21
        ? [14, 15]
        : D.map((k) => second[k]);
  return [D.map((k) => z(i, j, k, b)), dest.map((k) => z(i, j, k, b))];
}
const seen = new Set(),
  families = new Map();
for (const row of coeff) {
  const [u, v, w, d] = row.slice(-4),
    weight = scaled([u, v, w], d);
  const key = row.slice(0, -4).map(Number),
    label = key.join("/");
  const type = key[0],
    kind = type === 0 ? type + "-" + key[1] : String(type);
  assert(!seen.has(label));
  seen.add(label);
  families.set(kind, (families.get(kind) ?? 0) + 1);
  function both(a, b, q) {
    if (a < 0 || b < 0) return;
    for (let [l, r] of [
      [a, b],
      [exchange[a], exchange[b]],
    ]) {
      add(l, r, q);
      add(r, l, q);
    }
  }
  const neg = times(weight, -1n);
  if (type === 1) {
    const [, a, b] = key;
    assert(key.length === 3 && a >= 0 && a < 2 * nz && b >= a && b < 4 * nz);
    for (let l of eight) {
      both(z(0, 0, a, l), z(0, 0, b, l), weight);
      if (b < 2 * nz) both(z(1, 0, a, l), z(1, 0, b, l), neg);
    }
    continue;
  }
  const [, id, a, b] = key;
  assert(
    key.length === 4 &&
      groups[id] &&
      a >= 0 &&
      b >= a &&
      (type === 0 || id === rotation),
  );
  const [p, r] = pair(id, a),
    [q, s] = pair(id, b);
  if (type === 0) {
    for (let i of range(p.length)) {
      both(p[i], q[i], weight);
      both(r[i], s[i], neg);
    }
  } else if (type === 2) {
    for (let l of range(width)) {
      const j = l + width;
      both(p[l], s[l], weight);
      both(r[j], q[j], weight);
      both(p[j], s[j], neg);
      both(r[l], q[l], neg);
    }
  } else {
    const arm = type - 3;
    assert(arm === 0 || arm === 1);
    const index = dimension + pk * arm;
    add(index + a, index + b, weight);
    add(index + b, index + a, weight);
    const t = scaled(times([u, v, w], -eps2[0]), d * eps2[1]);
    for (let i of range(width)) {
      const h = arm * width + i,
        j = (1 - arm) * width + i;
      both(p[h], q[h], weight);
      both(r[h], s[h], weight);
      both(p[h], s[h], neg);
      both(r[h], q[h], neg);
      for (let l of [p[j], r[j]]) for (let m of [q[j], s[j]]) both(l, m, t);
    }
  }
}
console.log("Terms by group", Object.fromEntries(families));
const covered = new Set(),
  holes = new Set();
for (const items of nulls) {
  assert(items.length > 0);
  const q = range(n).map(() => zero);
  for (let t of items) {
    const i = Math.abs(Number(t)) - 1;
    assert(i >= 0 && i < n && !covered.has(i));
    covered.add(i);
    q[i] = t > 0n ? one : T;
  }
  holes.add(Math.abs(Number(items.at(-1))) - 1);
  for (let row of H) {
    let w = zero;
    for (let [j, a] of row) w = sum(w, prod(a, q[j]));
    assert.deepEqual(w, zero);
  }
}
assert.equal(holes.size, joint ? 20 : 16);
console.log("Number of disjoint null vectors", holes.size);
for (let i of range(n))
  for (let [j, v] of H[i]) assert.deepEqual(v, H[j].get(i));
const scale = 1n << 192n;
const poly = (u) =>
  u ** 3n - 17n * u ** 2n * scale - 4n * u * scale ** 2n + 4n * scale ** 3n;
let left = 0n,
  right = scale;
while (right - left > 1n) {
  let u = (left + right) >> 1n;
  if (poly(u) > 0n) left = u;
  else right = u;
}
assert(
  100n * left > 38n * scale &&
    100n * right < 39n * scale &&
    poly(left) > 0n &&
    poly(right) < 0n,
);
const floorDiv = (x, y) => (x < 0n ? -((-x + y - 1n) / y) : x / y);
const ceilDiv = (x, y) => -floorDiv(-x, y);
const low = (b) => (b < 0n ? right : left);
const high = (b) => (b < 0n ? left : right);
function box([a, b, c]) {
  const val = (sel) => a * scale ** 2n + b * scale * sel(b) + c * sel(c) ** 2n;
  return [floorDiv(val(low), den * scale), ceilDiv(val(high), den * scale)];
}
function remove(q, r, s, p) {
  const ns = [r[0] * s[0], r[0] * s[1], r[1] * s[0], r[1] * s[1]];
  let lo = ns.reduce((a, b) => (a < b ? a : b));
  let hi = ns.reduce((a, b) => (a > b ? a : b));
  return [
    q[0] - ceilDiv(hi, hi < 0n ? p[1] : p[0]),
    q[1] - floorDiv(lo, lo < 0n ? p[0] : p[1]),
  ];
}

const M = range(n).map(() => new Map());
for (let k of range(n))
  if (!holes.has(k))
    for (let [j, v] of H[k]) if (j <= k && !holes.has(j)) M[k].set(j, box(v));
let num = 0,
  lower = scale;
for (let k = n - 1; k >= 0; k--)
  if (!holes.has(k)) {
    const d = M[k].get(k);
    assert(d && d[0] > 0n, "reverse pivot " + k);
    if (d[0] < lower) lower = d[0];
    num++;
    M[k].delete(k);
    for (let [i, u] of M[k])
      for (let [j, v] of M[k])
        if (j <= i) M[i].set(j, remove(M[i].get(j) ?? [0n, 0n], u, v, d));
  }
assert.equal(num, joint ? 1528 : 1132);
console.log(
  "Positive reverse pivots",
  num,
  "lower bound for the minimum",
  String((1000000000n * lower) / scale),
  "/ 1000000000",
);
