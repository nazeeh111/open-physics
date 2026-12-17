"""Separate replay by the monomial formula, a Fourier transform and a Gram factor."""

from pathlib import Path
import json
from math import isqrt
from hashlib import sha256

from identities import (
    B,
    DEG,
    K,
    P,
    U,
    O,
    plus,
    minus,
    inv,
    mul,
    times,
    radical,
    rat,
    angular,
    quadrature,
    heights,
    filter_table,
    factors,
)

HERE = Path(__file__).resolve().parent
SCALE = 10**24
UNIT = 10**15
LS = {m: tuple(k for k in DEG if k >= m) for m in range(22)}


def load(filename):
    return json.loads((HERE / filename).read_text())


def lower(u):
    a, b = u
    n = a * SCALE // B
    assert n * B <= a * SCALE <= b * SCALE <= (n + 2) * B
    return n


def grams(mus, scale, hints):
    rule = list(heights(hints))
    assert len(rule) == 208 and len(hints) == 208
    sample = [factors(z, r) for z, r, w in rule]
    sample.extend(
        [
            {i: times(x, (-1) ** (i[0] + 1)) for i, x in row.items()}
            for row in sample[::-1]
        ]
    )
    matrices = {m: [[0 for k in d] for l in d] for m, d in LS.items()}
    weights = [O] * 416
    plan = load("plan.json")
    coeff = [angular(m) for m in range(22)]
    den = {l: inv(mus[l]) for l in DEG}
    assert len(plan) == K // 2
    count = 0
    for row, (z, r, w) in zip(plan, quadrature(), strict=True):
        c, j, *p = row
        assert 0 < c <= UNIT and sum(p) == UNIT and 1 <= len(p) <= 3 and min(p) > 0
        assert j >= 0 and j + len(p) <= 416
        for s, a in enumerate(p, j):
            weights[s] = plus(weights[s], times(w, a, UNIT))
        data = factors(z, r)
        # c^(m^2) by successive factors c, c^3, c^5, ...
        u = rat(c, UNIT)
        base = u
        step = mul(u, u)
        cos_m = U
        sw = radical(w)
        for m, d in LS.items():
            rho, variance = coeff[m]
            s2 = radical(mul(w, variance))
            left, right = [], []
            for l in d:
                avg = O
                for i, a in enumerate(p, j):
                    avg = plus(avg, times(sample[i][m, l], a, UNIT))
                avg = mul(avg, cos_m)
                v = minus(mul(avg, rho), mul(data[m, l], scale[l]))
                left.append(lower(mul(mul(v, den[l]), sw)))
                right.append(lower(mul(mul(avg, den[l]), s2)))
            cos_m = mul(cos_m, base)
            base = mul(base, step)
            block = matrices[m]
            for i, (a, b) in enumerate(zip(left, right)):
                for t in range(i + 1):
                    block[i][t] += a * left[t] + b * right[t]
        count += 1
        if count % 512 == 0:
            print("Completed", count, "of", K // 2, flush=True)
    assert count == K // 2
    err = 0
    for j, (_, _, w) in enumerate(rule):
        diff = minus(plus(weights[j], weights[-1 - j]), w)
        err += max(abs(x) for x in diff)
    print("Ring discrepancy rounded up in 10^-15 units", -(-UNIT * err // B))
    assert 10**12 * err < B
    return matrices


def check(blocks, limit):
    w, header, *entries = load("matrix.json")
    assert len(w) == len(entries) == 142 and sum(w) == 10**12 and min(w) > 0
    assert all(len(e) == 257 for e in entries)
    assert sum(1 + isqrt(sum(a * a for a in row[4:])) for row in entries) < 4 * UNIT
    # Accumulate separate contributions of zonal, cosine and sine columns.
    idx = {}
    for sign in (1, -1):
        for k in DEG:
            for m in range(int(sign < 0), k + 1):
                idx[sign * m, k] = len(idx) + 4
    assert len(idx) == 253
    n = len(w)
    d = (limit * UNIT) ** 2
    assert d % 10**12 == 0
    h = [[0] * n for _ in w]
    for i, v in enumerate(w):
        h[i][i] = v * (d // 10**12)
    for m in range(-21, 22):
        deg = LS[abs(m)]
        blk = blocks[abs(m)]
        cols = [idx[m, k] for k in deg]
        p = [[r[j] for j in cols] for r in entries]
        for i, x in enumerate(p):
            y = [0] * len(cols)
            for j in range(len(cols)):
                for t in range(j):
                    y[j] += x[t] * blk[j][t]
                    y[t] += x[j] * blk[j][t]
                y[j] += x[j] * blk[j][j]
            for j in range(i + 1):
                h[i][j] -= sum(a * b for a, b in zip(p[j], y))
    # Propose a triangular Gram factor with integer entries.
    L = []
    for i in range(n):
        row = []
        for j in range(i):
            v = h[i][j] - sum(a * b for a, b in zip(row, L[j]))
            row.append(v // L[j][j])
        t = h[i][i] - sum(x * x for x in row) - d // 10**15
        assert t > 0
        L.append(row + [isqrt(t)])
    # Verify the exact residual, independent of how L was obtained.
    margins = [0] * n
    for i in range(n):
        for j in range(i + 1):
            t = h[i][j] - sum(a * b for a, b in zip(L[i], L[j]))
            if i == j:
                margins[i] += t
            else:
                margins[i] -= abs(t)
                margins[j] -= abs(t)
    assert min(margins) > 0
    print("Diagonal dominance proved for", limit, "in 10^-24 units", flush=True)


def main():
    h = load("roots.json")
    assert len(h) == 210 and 2 * 91 * 16 * 4 * UNIT < SCALE
    mu = filter_table(406, h[0])
    tau = filter_table(4086, h[1])
    a = times(mul(P, P), 1, 2 * 832**2)
    g = {l: minus(U, times(a, l * (l + 1))) for l in DEG}
    nu = {l: mul(g[l], mul(tau[l], inv(mu[l]))) for l in DEG}
    print(
        "Multiplier floors in 10^-12 units", [x * 10**12 // B for x, y in nu.values()]
    )
    from axes import FLOORS

    assert all(
        f * B <= a * 10**12 <= b * 10**12 <= (f + 1) * B
        for f, (a, b) in zip(FLOORS, nu.values(), strict=True)
    )
    assert all(B < x <= y < B * 1001 // 1000 for x, y in nu.values())
    assert nu[1][0] * 10**10 > 10000030680 * B
    diag = {
        m: [[lower(minus(nu[k], U)) ** 2 if l == k else 0 for k in d] for l in d]
        for m, d in LS.items()
    }
    check(diag, 26 * 10**18)
    matrices = grams(mu, g, h[2:])
    code = sha256(str(list(matrices.values())).encode("ascii")).hexdigest()
    print("Rounded Gram blocks", code)
    check(matrices, 640 * 10**15)
    print("Second transfer calculation passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    main()
