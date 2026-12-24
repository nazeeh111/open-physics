"""Uncentered polynomial controls for a representative of B, U and T."""

if not __debug__:
    raise RuntimeError("Run these tests without Python optimization")

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from direct import (
    I,
    M,
    A,
    aplus,
    scale,
    prod,
    tr,
    setup,
    orbit_samples,
    functionals,
    prepare,
    total,
    mul,
    Q,
    cmb,
    product,
    json,
    gzip,
)


def multipliers(bounded):
    # A fixed invariant trace times any two multipliers in the same orbit
    # yields the same averaged polynomial. Distinct counts give exactly
    # the number of centering columns, without the packet's trace expansion.
    seen = set()
    for axis in (0, 1):
        for n in (1, 2, 3):
            for w in cmb(range(6), n):
                if not bounded and sum(k < 3 for k in w) + (axis == 0) > 2:
                    continue
                for i, j in cmb(range(9), 2):
                    if (i + j + sum(k for k in w if k < 3)) % 3:
                        continue
                    if (i // 3 + j // 3 + sum(k for k in w if k >= 3)) % 3:
                        continue
                    if (axis, i, j, w) in seen:
                        continue
                    for u, v in product((1, -1), repeat=2):
                        h, k = sorted(
                            (x % 3 * u) % 3 + 3 * ((x // 3 * v) % 3) for x in (i, j)
                        )
                        ids = tuple(
                            sorted((x * u) % 3 if x < 3 else 3 + (x * v) % 3 for x in w)
                        )
                        seen.add((axis, h, k, ids))
                    yield axis, i, j, w


def test():
    T, U, V, e, L = setup(False)
    U = aplus(U, scale(1373, I))
    V = aplus(V, scale(-1793, I))
    traces = [tr(prod(T, T, C)) for C in (U, V)]
    assert all(traces)
    transforms = list(orbit_samples(T, U, V))
    for k in "BUT":
        g = json.loads(gzip.decompress((A / (k + "01.gz")).read_bytes()))
        b = k == "B"
        fn, _ = functionals(T, U, V, e, L, b)
        bases, forms = prepare(g, transforms, L, b)
        a, c, w = g["scales"]
        lhs = (
            sum(
                val * Q(a, L * M) ** n * Q(c, L * M) ** m * z
                for (val, n, m), z in zip(fn, g["coefficients"])
            )
            / g["common"]
        )
        gram = 0
        for j, (basis, H) in enumerate(g["forms"]):
            H = [v for row in H for v in row]
            for lam, q in forms[j].items():
                num = sum(xx * yy for xx, yy in zip(H, q))
                if lam is None:
                    factor = [1, 2, 2, 4][j]
                else:
                    axis = (j - 4) // 3 if b else 1
                    d = Q(g["bounds"][axis if b else 0], M)
                    s = Q(g["bounds"][2] if b else 0, M)
                    x = Q((a, c)[axis] * lam, L * M)
                    factor = Q(w, M) * ((1 + s) ** 2 - (x + d) ** 2)
                gram += num * factor
        gram /= 36 * g["den"] * L**4
        vals = []
        for axis, i, j, ids in multipliers(b):

            def get(t, s):
                y = mul(t[i], t[j])
                for k in ids:
                    y = mul(y, s[k])
                return y

            u, v = total(get(t, s) for t, s, eigs in transforms)
            assert v == 0
            vals.append(Q(u * traces[axis], 36 * g["den"] * L ** (1 + len(ids))))
        assert len(vals) == len(g["center"]) == (362 if b else 264)
        correction = sum(u * v for u, v in zip(vals, g["center"]))
        wrong = sum(u * v for u, v in zip(vals, reversed(g["center"])))
        assert (
            lhs == gram + correction and correction and lhs != gram + wrong and vals[0]
        )
        print(
            g["id"],
            len(vals),
            "center multipliers checked; dropping or reversing centers disagrees",
        )


if __name__ == "__main__":
    test()
