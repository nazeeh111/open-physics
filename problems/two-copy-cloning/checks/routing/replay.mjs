// Independent replay using integer triples and dyadic Schur complements.
// Run with Node.js. All comparisons below are exact.
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import assert from "node:assert/strict";

for (const [name, hash, split] of [
  [
    "total.txt",
    "7389dda8d833987f26b94ae85738335de913670bbceddc0033dcca6ac07d05d3",
    false,
  ],
  [
    "split.txt",
    "396f1f0a309b028633bddb8000292f3b07b6094488f3ee1b711171dc32350837",
    true,
  ],
])
  replay(name, hash, split);

function replay(name, hash, split) {
  console.log("Checking", name);
  const input = readFileSync(new URL(name, import.meta.url));
  assert.equal(createHash("sha256").update(input).digest("hex"), hash);
  const tab = input
    .toString()
    .trim()
    .split("\n")
    .map((s) => s.split(/\s+/).map(BigInt));
  assert.equal(tab.length, 588);
  const range = (n) => Array.from({ length: n }, (_, j) => j);
  const lcm = (a, b) => {
    let c = a,
      d = b;
    while (d) [c, d] = [d, c % d];
    return (a / c) * b;
  };
  const den = tab.reduce(
    (l, r) => lcm(l, r[7]),
    lcm(800n, 360n * 125n * 160n ** 2n),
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
  const H = [272, 305].map((n) => range(n).map(() => new Map()));
  function put(f, i, j, a) {
    const row = H[f][i];
    const entry = sum(row.get(j) ?? zero, a);
    if (entry.every((v) => v === 0n)) row.delete(j);
    else row.set(j, entry);
  }
  const bit = range(2),
    four = range(4),
    eight = range(8);
  const words = [
    [0, 3, 5, 1],
    [4, 7, 2, 6],
  ];
  const swapped = [0, 1, 4, 5, 2, 3, 6, 7];
  const slots = [
    [0, 2, 4, 5],
    [1, 3, 4, 6],
  ];
  const label = [0, 0, 1, 1, 2, 3, 3];
  const place = [0, 4, 3, 7, 5, 1, 6];
  const rot = [0, 0, 0, 3, 4, 0, 6, 0];
  const index = (i, j, k, l) => ((2 * i + j) * 8 + k) * 8 + l;
  const ex = [range(272), range(305)];
  const map = [],
    tags = [];
  const kernel = H.map((A) => A.map(() => zero));
  const x = [one, one, T, zero];
  const pRow = new Map();
  const hits = range(32).map(() => []);
  const measures = range(256).map(() => []);
  const allowed = [];
  for (let a of four) {
    kernel[0][5 * a] = x[a];
    for (let b of four) ex[0][a * 4 + b] = 4 * b + a;
  }
  for (let a of range(7))
    for (let b of range(7)) {
      const r = 7 * a + b;
      ex[1][r] = 7 * b + a;
      const v = 4 * label[a] + label[b];
      map[r] = v;
      tags[r] = 10 * rot[place[a]] + rot[place[b]];
      kernel[1][r] = kernel[0][v];
    }
  const s4 = scaled([4n, 17n, -1n], 8n);
  const g32 = [2n, 15n, -1n];
  for (let i of bit)
    for (let j of bit) {
      for (let a of four) {
        const r = index(i, j, swapped[words[j][a]], swapped[words[i][a]]);
        kernel[0][16 + r] = kernel[1][49 + r] = x[a];
        for (let b of four) {
          const k = words[i][a],
            l = words[j][b],
            d = index(i, j, k, l);
          const m = 7 * slots[i][a] + slots[j][b];
          assert(!pRow.has(d));
          pRow.set(d, m);
          put(0, 4 * a + b, 16 + d, scaled([-1n, 0n, 0n]));
          put(0, 16 + d, 4 * a + b, scaled([-1n, 0n, 0n]));
          put(1, m, m, s4);
        }
      }
      for (let k of eight)
        for (let l of eight) {
          const d = index(i, j, k, l);
          ex[0][16 + d] = 16 + index(j, i, l, k);
          ex[1][49 + d] = 49 + index(j, i, l, k);
          tags[49 + d] = 10 * rot[k] + rot[l];
          map[49 + d] = 16 + d;
          put(1, 49 + d, 49 + d, s4);
          if (
            ([1, 6].includes(k) && [1, 6, ...words[j]].includes(l)) ||
            ([1, 6].includes(l) && words[i].includes(k))
          )
            allowed.push(d);
        }
      for (let h of bit)
        for (let l of eight) {
          hits[8 * h + l].push(index(i, j, 2 * (2 * i + j) + h, l));
          hits[16 + 8 * h + l].push(index(i, j, l, 2 * (2 * j + i) + h));
        }
    }
  assert.equal(allowed.length, 64);
  assert.equal(pRow.size, 64);
  const entries = (d) => (pRow.has(d) ? [49 + d, pRow.get(d)] : [49 + d]);
  for (let h of range(32)) {
    assert.equal(hits[h].length, 4);
    for (let r of hits[h]) measures[r].push(h);
    const y = hits[h].flatMap(entries);
    for (let a of y)
      for (let b of y) put(1, a, b, scaled(times(g32, -1n), 32n));
  }
  // 160 times each row of Y-6X/5. No floating-point evaluation of t.
  for (let d of allowed) {
    const row = new Map([[49 + d, times(one, 160n)]]);
    if (pRow.has(d)) {
      let u = pRow.get(d);
      put(
        1,
        u,
        u,
        split ? scaled(times(one, -19n), 160n) : scaled(times(one, -81n), 800n),
      );
      row.set(u, times(one, -192n));
    }
    for (let h of measures[d])
      for (let k of hits[h])
        for (let r of entries(k)) {
          row.set(r, sum(row.get(r) ?? zero, times(g32, 5n)));
        }
    const [num, recip] = split
      ? pRow.has(d)
        ? [-1n, 360n]
        : [-9n, 125n]
      : [-1n, 18n];
    for (let [i, v] of row)
      for (let [j, w] of row)
        put(1, i, j, scaled(times(prod(v, w), num), recip * 160n ** 2n));
  }
  const seen = new Set(),
    counts = [0, 0, 0, 0];
  function sym(f, i, j, x) {
    put(f, i, j, x);
    if (i !== j) put(f, j, i, x);
  }
  for (const line of tab) {
    assert.equal(line.length, 8);
    let [type, a, b, c] = line.slice(0, 4).map(Number);
    const key = [type, a, b, c].join(",");
    assert(!seen.has(key));
    seen.add(key);
    assert([0, 1, 2, 3].includes(type));
    counts[type]++;
    const q = scaled(line.slice(4, 7), line[7]);
    if (type === 0) {
      assert(a === 0 && b >= 0 && b <= c && c < 305 && tags[b] === tags[c]);
      const pairs = new Set([
        305 * b + c,
        305 * c + b,
        305 * ex[1][b] + ex[1][c],
        305 * ex[1][c] + ex[1][b],
      ]);
      assert.equal(Math.min(...pairs), 305 * b + c);
      for (let r of pairs) {
        let v = Math.floor(r / 305),
          w = r % 305;
        put(0, map[v], map[w], q);
        put(1, v, w, times(q, -1n));
      }
    } else if (type === 1) {
      assert([0, 1, 3].includes(a) && 0 <= c && c <= b && b < 7);
      for (let h of bit) {
        const d = slots[h][a],
          x = h ? times(q, -1n) : q;
        sym(1, 7 * d + b, 7 * d + c, x);
        sym(1, 7 * b + d, 7 * c + d, x);
      }
    } else {
      const f = type - 2,
        offset = [16, 49][f];
      assert(a === 0 && b >= 0 && b < 16 && b <= c && c < 32);
      for (let h of c < 16 ? bit : [0])
        for (let w of eight) {
          const x = h ? times(q, -1n) : q;
          let i = offset + 8 * (b + 16 * h) + w,
            j = offset + 8 * (c + 16 * h) + w;
          sym(f, i, j, x);
          sym(f, ex[f][i], ex[f][j], x);
        }
    }
  }
  assert.deepEqual(counts, [484, 27, 41, 36]);

  // Fixed-denominator interval Schur complements, with descending pivots.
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
    const val = (sel) =>
      a * scale ** 2n + b * scale * sel(b) + c * sel(c) ** 2n;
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
  for (let f of [0, 1]) {
    const a = H[f],
      n = a.length;
    const holes = new Set([n - 256 + 99, n - 256 + 156]);
    assert.deepEqual(
      [...holes],
      [n - 256 + index(0, 1, 4, 3), n - 256 + index(1, 0, 3, 4)],
    );
    assert.deepEqual(kernel[f][0], one);
    for (let i of range(n)) {
      let z = zero;
      for (let [j, v] of a[i]) {
        assert.deepEqual(v, a[j].get(i));
        if (holes.has(i) || holes.has(j)) assert.deepEqual(v, zero);
        z = sum(z, prod(v, kernel[f][j]));
      }
      assert.deepEqual(z, zero);
    }
    holes.add(0);
    let M = range(n).map(() => new Map());
    for (let k of range(n))
      if (!holes.has(k))
        for (let [j, v] of a[k]) {
          if (j <= k && !holes.has(j)) M[k].set(j, box(v));
        }
    let count = 0,
      lower = scale;
    for (let k = n - 1; k >= 0; k--)
      if (!holes.has(k)) {
        const d = M[k].get(k);
        assert(d && d[0] > 0n);
        if (d[0] < lower) lower = d[0];
        count++;
        M[k].delete(k);
        for (let [i, u] of M[k])
          for (let [j, v] of M[k])
            if (j <= i) M[i].set(j, remove(M[i].get(j) ?? [0n, 0n], u, v, d));
      }
    assert.equal(count, n - 3);
    console.log(
      "Order",
      n,
      "checked 3 null vectors and",
      count,
      "positive reverse pivots, each at least",
      String((1000000000n * lower) / scale),
      "/ 1000000000.",
    );
  }
  console.log("Both independent interval tests passed.");
}
