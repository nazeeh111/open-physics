// Verify the two-copy comparison for arbitrary fourth-label completions independently using dyadic intervals.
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
const nulls = lines(
  "kernel.txt",
  "5175a3fea65a77713d6aa727e8574bdd3a723f1c9a03e0e8c450d063e9f8bcb0",
);
const coeff = lines(
  "multipliers.txt",
  "0022578b7cf97c555db571914d93c32836cb3ce61a670b4f717052304e229693",
);
const penalty = [1n, 20n];
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const lcm = (a, b) => (a / gcd(a, b)) * b;
const den = coeff.reduce((s, a) => lcm(s, a.at(-1)), lcm(32n, penalty[1]));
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

const n = 676,
  H = range(n).map(() => new Map());
function add(i, j, v) {
  assert(i >= 0 && i < n && j >= 0 && j < n);
  const row = H[i],
    w = sum(row.get(j) ?? zero, v);
  if (w.every((t) => t === 0n)) row.delete(j);
  else row.set(j, w);
}
const exchange = range(n).map((u) => {
  if (u < 100) return (u % 10) * 10 + Math.floor(u / 10);
  let v = u - 100,
    xy = Math.floor(v / 144);
  return (
    100 + 144 * [0, 2, 1, 3][xy] + 12 * (v % 12) + (Math.floor(v / 12) % 12)
  );
});
for (let i of range(n)) assert.equal(exchange[exchange[i]], i);
const bit = range(2),
  small = range(4),
  eight = range(8),
  ten = range(10),
  dozen = range(12);
const address = (i, a) =>
  a === 0
    ? 4 * i
    : a === 1
      ? 4 * i + 3
      : a === 2
        ? 4 * (1 - i) + 2 * i + (1 - i)
        : 6 * i + (1 - i);
const z = (i, j, k, l) => 100 + 288 * i + 144 * j + 12 * k + l;
const offset = [0, 10, 2, 8, 9, 5, 11, 7];
const pos = [
  [0, 6, -1, 4, -1, 2, 7, -1],
  [-1, 8, 2, -1, 5, -1, 9, 1],
];
const s4 = scaled([4n, 17n, -1n], 8n);
const minusG4 = scaled([-2n, -15n, 1n], 32n);
const sub = scaled(times(one, -penalty[0]), penalty[1]);
function insertion(i, j, k, l) {
  const a = pos[i][k],
    b = pos[j][l],
    r = [z(i, j, offset[k], offset[l])];
  if (a >= 0 && b >= 0) r.push(10 * a + b);
  return r;
}
for (let i of bit)
  for (let j of bit) {
    for (let a of small)
      for (let b of small) {
        let x = 10 * a + b,
          y = z(i, j, address(i, a), address(j, b));
        add(x, x, s4);
        add(x, y, scaled([-1n, 0n, 0n]));
        add(y, x, scaled([-1n, 0n, 0n]));
      }
    for (let k of eight)
      for (let l of eight) {
        let r = z(i, j, k, l);
        add(r, r, s4);
      }
  }
for (let h of bit)
  for (let m of eight) {
    let labels = [];
    for (let i of bit)
      for (let j of bit) labels.push(...insertion(i, j, 4 * i + 2 * j + h, m));
    for (let u of labels)
      for (let v of labels) {
        add(u, v, minusG4);
        add(exchange[u], exchange[v], minusG4);
      }
  }
for (let slot of [2, 3, 12, 13, 20, 21, 23, 30, 31, 32, 36, 39, 63, 93])
  add(slot, slot, sub);

function packet(name, i) {
  const group = { 3: [3], 4: [4], 16: [1, 6] }[name];
  assert(group);
  let initial = name === 16 ? 20 : 10;
  if (i < initial) {
    const y = i % 10;
    switch (name) {
      case 3:
        return [[10 + y], [40 + y]];
      case 4:
        return [[y], [50 + y]];
      case 16:
        return i < 10
          ? [
              [30 + y, -1],
              [60 + y, 70 + y],
            ]
          : [
              [-1, 30 + y],
              [80 + y, 90 + y],
            ];
    }
  }
  const r = i - initial;
  assert(r >= 0 && r < 48);
  const root = 100 + 144 * Math.floor(r / 12) + (r % 12);
  return [
    group.map((h) => root + 12 * h),
    group.map((h) => root + 12 * offset[h]),
  ];
}
const count = new Map(),
  seen = new Set();
for (let line of coeff) {
  const key = line.slice(0, -4).map(Number),
    id = key.join(",");
  assert(!seen.has(id));
  seen.add(id);
  const [X, Y, Z, m] = line.slice(-4),
    value = scaled([X, Y, Z], m);
  function both(a, b, q) {
    if (a < 0 || b < 0) return;
    const v = times(value, q);
    for (let [x, y] of [
      [a, b],
      [exchange[a], exchange[b]],
    ]) {
      add(x, y, v);
      add(y, x, v);
    }
  }
  if (key[0] === 0) {
    const [, g, b, c] = key;
    assert(key.length === 4 && b >= 0 && b <= c);
    count.set(g, (count.get(g) ?? 0) + 1);
    const A = packet(g, b),
      B = packet(g, c);
    for (let h of bit)
      for (let l of range(A[h].length))
        both(A[h][l], B[h][l], h === 0 ? 1n : -1n);
  } else {
    const [, a, b] = key;
    assert(
      key[0] === 1 && key.length === 3 && 0 <= a && a < 24 && a <= b && b < 48,
    );
    count.set(0, (count.get(0) ?? 0) + 1);
    for (let k of eight) {
      both(z(0, 0, a, k), z(0, 0, b, k), 1n);
      if (b < 24) both(z(1, 0, a, k), z(1, 0, b, k), -1n);
    }
  }
}
console.log("Rows", coeff.length, "by family", Object.fromEntries(count));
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
assert.equal(holes.size, 14);
console.log("Number of disjoint null vectors", holes.size);
for (let i of range(n))
  for (let [j, v] of H[i]) assert.deepEqual(v, H[j].get(i));
const scale = 1n << 160n;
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
assert.equal(num, 662);
console.log(
  "Positive reverse pivots",
  num,
  "lower bound for the minimum",
  String((1000000000n * lower) / scale),
  "/ 1000000000",
);
