"""Compare both radial bases with the original Bell kernel by exact interpolation."""

import json
import sys
from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "violation"
DIGEST = "6d7572c1fad9b3d6e7aa46321c8adf355763aba590a8df5550c3e08a7bf9ead6"
MULTIPLIERS = (100000000, -67987023, 49052272, -25632610, 9223060, -1777802)


def inputs(gram):
    # Check the files that provide the representations to be tested.
    raw = (ROOT / "SHA256SUMS").read_bytes()
    assert sha256(raw).hexdigest() == DIGEST
    expected = {name: h for h, name in map(str.split, raw.decode().splitlines())}
    files = ["alternate.py", "geometry.py", "moments.py", "spectral.py"]
    if gram:
        files.append("laws.json")
    for name in files:
        assert sha256((ROOT / name).read_bytes()).hexdigest() == expected[name]
    sys.path.insert(0, str(ROOT))


def dot(row, col):
    return sum(a * b for a, b in zip(row, col, strict=True))


def transpose(a):
    return list(zip(*a, strict=True))


def product(a, b):
    cols = transpose(b)
    return [[dot(row, col) for col in cols] for row in a]


def evaluate(coeff, x):
    y = 0
    for a in reversed(coeff):
        y = y * x + a
    return y


def derivative(p):
    return [i * a for i, a in enumerate(p) if i]


def legendre(n):
    # Expand sum_b binom(n,b) binom(n+b,b) ((x-1)/2)^b.
    return [
        sum(
            F(comb(n, b) * comb(n + b, b) * comb(b, j) * (-1) ** (b - j), 2**b)
            for b in range(j, n + 1)
        )
        for j in range(n + 1)
    ]


def radial_bases():
    polynomials = [legendre(n) for n in range(1, 12, 2)]
    change = [[], []]
    kernel = [F(0)] * 12
    for p, v in zip(polynomials, MULTIPLIERS, strict=True):
        n = len(p) - 1
        for j, a in enumerate(p):
            kernel[j] += a * F((2 * n + 1) * v, 10**8)
        for parity, h in enumerate((p, [-a / n for a in derivative(p)])):
            assert not any(h[parity::2])
            row = h[1 - parity :: 2]
            assert row[-1]
            change[parity].append(row + [0] * (6 - len(row)))
    return change, kernel


def compare_bases(change):
    import alternate
    import geometry
    import spectral

    a, field = alternate.table()
    b = geometry.channels()
    assert len(a) == len(b) == 12
    for m, (u, v, k) in enumerate(zip(a, b, spectral.kernel(), strict=True)):
        t = change[m % 2]
        assert u == product(product(transpose(t), v), t)
        assert k == [
            [0 if j >= 6 and i >= 6 else v[i % 6][j % 6] for j in range(12)]
            for i in range(12)
        ]
    assert field == geometry.FIELD[1::2] and not any(geometry.FIELD[::2])
    return a


def grid_test(modes, kernel):
    # z=2t/(1+t^2), r=(1-t^2)/(1+t^2). Clear both denominators
    # to power 11. The degrees are at most 22, 22 and 11 respectively.
    points = []
    for j in range(23):
        t = F(j, 23)
        z = 2 * t / (1 + t * t)
        r = (1 - t * t) / (1 + t * t)
        assert z * z + r * r == 1 and r > 0
        points.append((z, r))
    assert len(set(points)) == 23
    angles = []
    for j in range(12):
        h = F(2 * j - 11, 11)  # cosine of the longitude difference
        a = [1, h]
        for _ in range(10):
            a.append(2 * h * a[-1] - a[-2])
        angles.append((h, [1] + [2 * q for q in a[1:]]))
    assert len({h for h, _ in angles}) == 12

    values = []
    gradients = []
    for m, form in enumerate(modes):
        basis = []
        rates = []
        for z, r in points:
            # Apply r d/dz to each radial factor. On the circle this
            # sends z to r and r to -z, preserving polynomial degree.
            if m % 2:
                basis.append([r * z ** (2 * k) for k in range(6)])
                rates.append([
                    (2 * k * r * r * z ** (2 * k - 1) if k else 0) - z ** (2 * k + 1)
                    for k in range(6)
                ])
            else:
                basis.append([z ** (2 * k + 1) for k in range(6)])
                rates.append([r * (2 * k + 1) * z ** (2 * k) for k in range(6)])
        assert form == list(map(list, transpose(form)))
        w = product(form, transpose(basis))
        values.append(product(basis, w))
        gradients.append(product(rates, w))

    dp = derivative(kernel)
    count = 0
    for i, (z, r) in enumerate(points):
        for j, (w, s) in enumerate(points):
            f = [u[i][j] for u in values]
            g = [u[i][j] for u in gradients]
            h = [u[j][i] for u in gradients]
            for x, c in angles:
                a = z * w + r * s * x
                b = evaluate(dp, a)
                assert dot(c, f) == evaluate(kernel, a)
                assert dot(c, g) == (r * w - z * s * x) * b
                assert dot(c, h) == (s * z - w * r * x) * b
                count += 1
    assert count == 6348
    print("Kernel and both derivatives agree on a determining grid of", count, "points.")


def compare_grams(change):
    # The two upper Grams have different rounding allowances. Comparing
    # them checks consistency and does not itself prove either inequality.
    import alternate
    import geometry
    import moments

    worst = F(0)
    count = 0
    for group in json.loads((ROOT / "laws.json").read_bytes()):
        for law in group["certificates"]:
            first = geometry.Chart(law["knots"])
            second = alternate.Grid(law)
            assert first.ends == second.ends
            assert first.r == second.r and first.z == second.z
            g, p = moments.gram(law, first)
            h, q = alternate.projection(law, second)
            for m, u in enumerate(change):
                # The first ten components are the same radial splines.
                # The last twelve are q and (Vq)' with the pole removed.
                t = [[int(i == j) for j in range(22)] for i in range(22)]
                for n in (10, 16):
                    for j, row in enumerate(u):
                        t[n + j][n : n + 6] = row
                assert [dot(a[10:], q[m]) for a in t[10:]] == p[m]
                back = product(product(t, h[m]), transpose(t))
                error = max(
                    abs(F(x, alternate.SCALE) - F(y, moments.D))
                    for r, s in zip(back, g[m], strict=True)
                    for x, y in zip(r, s, strict=True)
                )
                assert error < F(1, 10**21)
                worst = max(worst, error)
                count += 1
            print("Checked both parities for node", count // 2, flush=True)
    assert count == 64
    print("Maximum entry discrepancy in units of 1e-31, rounded up", -(-worst * 10**31 // 1))


def main():
    if not __debug__:
        raise SystemExit("Keep Python assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--grams", action="store_true", help="also compare all upper Gram matrices")
    args = parser.parse_args()
    inputs(args.grams)
    change, kernel = radial_bases()
    modes = compare_bases(change)
    print("Both representations agree in all twelve orders.", flush=True)
    grid_test(modes, kernel)
    if args.grams:
        compare_grams(change)


if __name__ == "__main__":
    main()
