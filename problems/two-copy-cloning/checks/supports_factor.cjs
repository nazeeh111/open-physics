// Independent verifier for the address restrictions. Run with Node.js 20 or later.
// Written by a separate Codex reviewer using the manuscript and coefficient files.
// The finite integer calculations use BigInt. Small basis entries, coordinates
// and polarization weights are exact integers. The printed decimal minima are
// for reference only. No additional packages are needed.
// Exact polynomial coefficients for the four sectors, Bernstein controls by polarization,
// and a positive lower bound checked by diagonal dominance of the integer residual.
const fs = require("node:fs"),
  path = require("node:path"),
  crypto = require("node:crypto");
const hashes = {
  supports: "f52dc34849be4f38012a7267bd9b2cb89ffa402ff7d6cfef3bcf58b0df075f4d",
  overlap: "159a9f703c62de256227a9d91806d5163dbb1eeca28883eb78a33ca6161efd7c",
};
function load(file) {
  const raw = fs.readFileSync(path.join(__dirname, file + ".json"));
  if (crypto.createHash("sha256").update(raw).digest("hex") !== hashes[file])
    throw new Error("input changed");
  return JSON.parse(raw);
}
function independent(mode) {
  const assert = (x, extra = "") => {
    if (!x) throw Error("check failed " + mode + " " + extra);
  };
  const indices = (n, fn) => Array.from({ length: n }, (_, i) => fn(i));
  const sum = (a) => a.reduce((s, v) => s + v, 0);
  const dot = (a, b) => sum(a.map((x, i) => x * b[i]));
  const add = (a, b) => a.map((x, i) => x + b[i]);
  const times = (a, c) => a.map((x) => c * x);
  const transpose = (M) => indices(M[0].length, (j) => M.map((row) => row[j]));
  const mv = (M, v) => M.map((a) => dot(a, v));
  const mult = (M, N) => M.map((a) => mv(transpose(N), a));
  const outer = (a, b) => a.map((x) => times(b, x));
  const plus = (A, B) => A.map((a, i) => add(a, B[i]));
  const mul = (A, k) => A.map((a) => times(a, k));
  const diag = (...v) => v.map((x, i) => v.map((_, j) => (i === j ? x : 0)));
  const I = diag(1, 1, 1, 1),
    [a, b, c, d] = I,
    V = diag(0, 1, 0, 1);
  const frames = [
    [a, b],
    [c, d],
    [a, c],
    [b, d],
  ].flatMap(([x, y]) => [add(x, y), add(x, times(y, -1))]);
  const [, , , , f, g] = frames;
  const basis = [
    I,
    I,
    I,
    I,
    ...{
      M: [
        [f, b, d],
        [g, b, d],
      ],
      P: [[f, b, d], [g]],
      S: [I],
      D: [[f, b], [g], [d], [d]],
    }[mode],
  ];
  const coords = basis.flatMap((rows, i) =>
    rows.flatMap((l) => (mode === "D" ? rows : I).map((r) => [i, l, r])),
  );
  const metric = coords.map(([i, l, r]) => dot(l, l) * dot(r, r));
  const N = coords.length;
  const spec =
    mode === "M"
      ? load("overlap")
      : load("supports")[mode === "D" ? "four" : "binary"];
  const den = BigInt(spec.denominator);
  const section = mode === "M" ? spec : spec.sectors[mode === "S" ? 1 : 0];
  const r = spec.degree;
  const margin = spec.margin;
  assert(
    den > 0n &&
      r === (mode === "D" ? 2 : 3) &&
      margin === (mode === "D" ? 16 : 125),
  );
  assert(
    spec.range.toString() === "-2,1" && spec.variable.toString() === "200,77",
  );
  const sparsify = (values) => values.flatMap((v, i) => (v ? [[i, v]] : []));
  const fill = (n, m, fn) => indices(n, (i) => indices(m, (j) => fn(i, j)));
  const matrix = (n) => indices(r + 1, (h) => fill(n, n, () => 0n));
  const term = (H, p, q, cs, factor = 1n) => {
    for (let k = 0; k < cs.length; k++) H[k][p][q] += cs[k] * factor;
  };
  const scaled = (x) => [...x].map((v) => BigInt(v) * den);
  const data = (name, section, size) => {
    let seen = new Set();
    return section[name].map((row) => {
      const idx = row.slice(0, size),
        poly = row.slice(size).map(BigInt);
      assert(
        idx.every(Number.isInteger) &&
          poly.length === r + 1 &&
          !seen.has(idx.toString()),
      );
      seen.add(idx.toString());
      return [idx, poly];
    });
  };
  const K = data("charges", section, 5);
  if (["P", "S"].includes(mode)) {
    const [p, s] = spec.sectors;
    for (let name of ["charges", "joint"]) {
      const subset = (sec) =>
        sec[name].filter((row) => name === "joint" || row[0] === 1);
      assert(JSON.stringify(subset(p)) === JSON.stringify(subset(s)));
    }
  }
  const H = matrix(N),
    scalar = 200n ** 2n;
  // Scaled coefficient matrices use denominator den*200^2.
  const record = (i, M) => indices(8, (j) => (i === j ? M : diag(0, 0, 0, 0)));
  const pure = coords.map(([i, l, r]) => record(i, outer(l, r)));
  const endpoint = (Z) =>
    Z.flatMap((A, i) => [mv(transpose(A), frames[i]), mv(A, frames[i])])
      .reduce(
        (C, row, i) => {
          const k = i % 2;
          C[k] = add(C[k], row);
          return C;
        },
        [
          [0, 0, 0, 0],
          [0, 0, 0, 0],
        ],
      )
      .flat();
  const E = pure.map(endpoint);
  const signs = frames
    .slice(0, 4)
    .map((e) => frames.slice(4).map((f) => dot(e, f)));
  assert(signs.flat().every((x) => x * x === 1));
  const gram = scaled([16 * 40000]);
  const cross = scaled([-16 * 200 * 77, -16 * 200]);
  const penalty = scaled([-(2 * 40000 - 200 * 77 - 77 ** 2), 200 + 2 * 77, 1]);
  for (let i = 0; i < N; i++) {
    term(H, i, i, gram, BigInt(metric[i]));
    for (let j = 0; j < N; j++) {
      const [l, u, v] = coords[i],
        [h, w, x] = coords[j];
      term(H, i, j, penalty, BigInt(dot(E[i], E[j])));
      if (l < 4 !== h < 4)
        term(
          H,
          i,
          j,
          cross,
          BigInt(
            signs[Math.min(l, h)][Math.max(l, h) - 4] * dot(u, w) * dot(v, x),
          ),
        );
    }
  }
  for (const [[side, i, j, u, v], poly] of K) {
    assert(
      [0, 1].includes(side) &&
        i >= 0 &&
        j < 8 &&
        i < j &&
        i >> 2 === j >> 2 &&
        u >= 0 &&
        v >= 0 &&
        u < 4 &&
        v < 4,
    );
    const oriented = (Z, h) => (side ? transpose(Z[h]) : Z[h]);
    const x = pure
      .map((Z, p) => [p, oriented(Z, i)[u]])
      .filter(([p, a]) => a.some(Boolean));
    const y = pure
      .map((Z, p) => [p, oriented(Z, j)[v]])
      .filter(([p, a]) => a.some(Boolean));
    for (const [p, a] of x)
      for (const [q, b] of y) {
        let scale = BigInt(dot(a, b)) * scalar;
        term(H, p, q, poly, scale);
        term(H, q, p, poly, scale);
      }
  }
  const tests = [{ H, G: metric, K: [], m: margin, name: "main" }];
  const skew = plus(outer(a, c), mul(outer(c, a), -1));
  const swap = plus(outer(a, c), outer(c, a));
  const maps =
    mode === "D"
      ? []
      : mode === "M"
        ? [
            [
              I,
              diag(1, -1, 1, -1),
              swap,
              diag(1, 1, -1, -1),
              skew,
              diag(1, -1, -1, 1),
            ],
            [V, diag(0, 1, 0, -1), outer(b, a), outer(d, c)],
          ]
        : [[I, swap, diag(1, 1, -1, -1)]];
  const routines = [];
  for (let side = 0; side < maps.length; side++) {
    const M = maps[side];
    const n = 16 * M.length;
    const B = mode === "M" ? spec[side ? "left" : "right"] : section;
    const count = mode === "M" ? [4, 4] : mode === "S" ? [4, 0] : [3, 1];
    const total = n + sum(count);
    function W(Z) {
      const X = side ? Z.map(transpose) : Z;
      const rows = M.flatMap((map) =>
        X.slice(0, 4).flatMap((x) => mult(x, transpose(map))),
      );
      if (mode === "M")
        return [
          ...rows,
          ...X.slice(4, 6).flatMap((y) => mult(y, side ? V : I)),
        ];
      if (mode === "P") return [...rows, X[4][0], X[4][1], X[4][3], X[5][0]];
      return [...rows, ...X[4]];
    }
    const columns = pure.map(W);
    const sparse = indices(total, (i) =>
      columns.map((col, p) => [p, col[i]]).filter(([_, a]) => a.some(Boolean)),
    );
    const pairs = data("pairs", B, 2);
    const joint = data("joint", B, 2);
    for (const [[i, j], poly] of pairs) {
      assert(
        0 <= i &&
          i <= j &&
          j < total &&
          !(n <= i && i < n + count[0] && n + count[0] <= j),
      );
      for (const [p, x] of sparse[i])
        for (const [q, y] of sparse[j]) {
          const coeff = -scalar * BigInt(dot(x, y));
          term(H, p, q, poly, coeff);
          if (i !== j) term(H, q, p, poly, coeff);
        }
    }
    for (let flag = 0; flag < 2; flag++) {
      const offset = n + (flag ? count[0] : 0);
      const Y =
        mode === "M" && !side
          ? basis[4 + flag]
          : indices(count[flag], (i) => I[i]);
      const dim = n + Y.length;
      const J = matrix(dim);
      const channel = indices(total, (i) =>
        i < n
          ? [[i, 1]]
          : i < offset || i >= offset + count[flag]
            ? []
            : Y.flatMap((row, k) =>
                row[i - offset] ? [[n + k, row[i - offset]]] : [],
              ),
      );
      for (const [[i, j], poly] of pairs) {
        for (const [p, a0] of channel[i])
          for (const [q, b0] of channel[j]) {
            const coeff = scalar * BigInt(a0 * b0);
            term(J, p, q, poly, coeff);
            if (i !== j) term(J, q, p, poly, coeff);
          }
      }
      const sign = mode === "M" ? 1 - 2 * flag : flag;
      for (const [[i, j], poly] of joint) {
        assert(0 <= i && i < j && j < n / 4 && i % 4 !== j % 4);
        for (let h = 0; h < 4; h++) {
          const p = 4 * i + h,
            q = 4 * j + h;
          term(J, p, q, poly, scalar * BigInt(sign));
          term(J, q, p, poly, scalar * BigInt(sign));
        }
      }
      const test = {
        H: J,
        G: indices(dim, () => 1),
        K: [],
        m: 100000,
        name: (side ? "left" : "right") + flag,
      };
      tests.push(test);
      routines.push((Z, k, y) => {
        const dirs =
          mode === "P"
            ? flag
              ? [g, k === 0 ? d : b]
              : [f, b, d]
            : [
                ...(side ? [a, c] : [frames[4 + flag]]),
                k === 0 ? d : b,
                ...(flag === y ? [k === 0 ? b : d] : []),
              ];
        for (const v of dirs) {
          const vector = Z.map((T) => {
            const w = mv(W(T), v);
            const tail = w.slice(offset, offset + count[flag]);
            return [
              ...w.slice(0, n),
              ...Y.map(
                (row) => dot(row.slice(0, count[flag]), tail) / dot(row, row),
              ),
            ];
          });
          assert(vector.flat().every(Number.isInteger));
          if (vector.flat().some(Boolean)) test.K.push(vector);
        }
      });
    }
  }
  const scaledPattern = (k, x, y) => {
    const cols = indices(2, (h) => {
      const records = indices(8, (i) => diag(0, 0, 0, 0));
      if (!h)
        for (let i of [2 * k, 2 * k + 1, 4, 5])
          records[i] = mul(
            outer(frames[i], frames[i]),
            k === 1 && i === 5 ? -200 : 200,
          );
      const t = h === 0 ? 77 : 1;
      records[2 * k + x][k ? 0 : 2][k ? 0 : 2] += 2 * t;
      records[4 + y][k ? 3 : 1][k ? 3 : 1] += 2 * t * (k && y ? -1 : 1);
      return records;
    });
    const local = cols.map((Z) =>
      coords.map(([i, l, r], p) => dot(l, mv(Z[i], r)) / metric[p]),
    );
    assert(local.flat().every(Number.isInteger));
    for (let h = 0; h < 2; h++) {
      const observed = local[h].flatMap((v, p) => [v * v * metric[p]]);
      assert(sum(observed) === sum(cols[h].flat(2).map((x) => x * x)));
    }
    tests[0].K.push(local);
    routines.forEach((fn) => fn(cols, k, y));
  };
  if (mode !== "S")
    for (const k of mode === "D" ? [0] : [0, 1])
      for (const x of [0, 1])
        for (const y of mode === "M" ? [0, 1] : [0]) scaledPattern(k, x, y);
  const report = [];
  for (const { H, G, K, m, name } of tests) {
    const n = G.length;
    for (const A of H) {
      assert(
        A.every((row, i) => row.every((v, j) => A[j][i] === v)),
        "symmetry",
      );
    }
    for (const v of K) {
      for (let h = 0; h <= r + 1; h++) {
        for (let i = 0; i < n; i++) {
          let val = 0n;
          for (let j = 0; j < n; j++) {
            if (h > 0 && v[1][j]) val += H[h - 1][i][j] * BigInt(v[1][j]);
            if (h <= r && v[0][j]) val += H[h][i][j] * BigInt(v[0][j]);
          }
          assert(
            val === 0n,
            "null " + name + " h=" + h + " row=" + i + " val=" + val,
          );
        }
      }
    }
    for (const v of K) {
      for (let p = 0; p <= 1; p++)
        for (let q = 0; q <= 1; q++) {
          for (const [i, l] of sparsify(v[p]))
            for (const [j, b] of sparsify(v[q]))
              H[p + q][i][j] += BigInt(l * G[i] * b * G[j]) * den;
        }
    }
    const common = BigInt(m) * den * scalar;
    H.forEach((A) =>
      A.forEach((row) => row.forEach((v, j) => (row[j] = v * BigInt(m)))),
    );
    G.forEach((g, i) => (H[0][i][i] -= BigInt(g) * den * scalar));
    // Matrix Bernstein controls by polarization, multiplying all by r! * 2^r.
    let lowest = Infinity,
      checks = 0;
    for (const [l, u] of [
      [-4, -1],
      [-1, 2],
    ])
      for (let k = 0; k <= r; k++) {
        let polynomial = [1];
        for (let t = 0; t < r; t++) {
          const color = t < k ? u : l;
          const old = polynomial;
          polynomial = indices(
            old.length + 1,
            (i) => (old[i] ?? 0) + color * (old[i - 1] ?? 0),
          );
        }
        const fac = (i) => [1, 1, 2, 6][i];
        const w = polynomial.map((v, i) =>
          BigInt(v * fac(i) * fac(r - i) * 2 ** (r - i)),
        );
        const C = fill(n, n, (p, q) =>
          w.reduce((acc, c, i) => acc + c * H[i][p][q], 0n),
        );
        const D = common * w[0];
        assert(D > 0n);
        const check = positivity(C, D);
        lowest = Math.min(lowest, check);
        checks++;
      }
    report.push({ name, n, k: K.length, checks, pivots: checks * n, lowest });
  }
  return report;
}
function positivity(A, D) {
  // Find an integer L with (2^110 A - D LL^T) strictly diagonally dominant and positive.
  const S = 1n << 110n;
  const slack = 1n << (110n - 28n);
  const n = A.length;
  const L = Array.from({ length: n }, () => []);
  const gaps = Array(n).fill(0n);
  const isqrt = (x) => {
    if (x <= 0n) throw new Error("nonpositive candidate");
    let y = 1n << BigInt(Math.ceil(x.toString(2).length / 2));
    while (true) {
      let z = (y + x / y) >> 1n;
      if (z >= y) return y;
      y = z;
    }
  };
  for (let i = 0; i < n; i++)
    for (let j = 0; j <= i; j++) {
      let val = S * A[i][j];
      let sum = 0n;
      for (let t = 0; t < j; t++) sum += L[i][t] * L[j][t];
      val -= sum * D;
      let chosen = i === j ? isqrt(val / D - slack) : val / D / L[j][j];
      L[i].push(chosen);
      const error = val - D * chosen * L[j][j];
      if (i === j) gaps[i] += error;
      else {
        const absolute = error < 0n ? -error : error;
        gaps[i] -= absolute;
        gaps[j] -= absolute;
      }
    }
  if (gaps.some((g) => g <= D << 81n))
    throw Error("strict residual margin 2^-29 failed");
  return Math.min(...gaps.map((g) => Number(g) / Number(S * D)));
}
const orders = {
  M: [88, 99, 99, 68, 68],
  P: [80, 51, 49],
  S: [80, 52, 48],
  D: [71],
};
let total = 0,
  q = 0;
for (const mode of ["D", "P", "S", "M"]) {
  const out = independent(mode);
  if (
    JSON.stringify(out.map((item) => item.n)) !== JSON.stringify(orders[mode])
  )
    throw Error("wrong orders");
  console.log(mode, JSON.stringify(out));
  for (const item of out) {
    total += item.checks;
    q += item.pivots;
  }
}
if (total !== 94 || q !== 6682) throw new Error("incorrect test count");
console.log(
  "PASS",
  total,
  "Bernstein controls, total order",
  q,
  "every exact residual margin exceeds 2^-29",
);
