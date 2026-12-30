"""Verify fixed and retuned two-factor purity windows and an analytic serial comparison."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from math import factorial
from pathlib import Path

from packet_planes_check import verify
from packet_reference import side, tuned
from packet_split import identical
from solve import save
from verify import read, require

NAME = "2-1048576-1024-1-1"
N = 1 << 21
M = 1024
H = N - M - 1
B = 102
CUT = 24000
ACCURACY = Q(1, 50_000)


def half_peaks(sites, row):
    c = Q(sites[0][0])
    h, m, l = row
    lo, hi = side(1 + c, m, l, h, 160)
    a, b = side(1 - c, l, m, h, 160)
    return [lo - b, hi - a]


def certificate(base, build=False):
    spec = read(base / "prices" / (NAME + ".types.json"))
    data = spec["types"]
    proof = read(base / "lines" / (NAME + ".json"))
    full = [H, M, 1]
    require(
        identical(spec, {"k": 2, "types": [[data[0][0], 0, H], [-1, 0, M], [1, 0, 1]]}),
        "prescribed window",
    )
    tuned(spec, B)
    report = verify(spec, proof, True)
    u = proof["row"]
    v = [a - b for a, b in zip(full, u, strict=True)]
    require(report["trials"] == [2596350] * 2, "trial count")
    c = Q(data[0][0])
    ct = c - Q(4, N)
    require(0 < ct < c < Q(1, 200), "site bounds")
    retuned = [[str(ct), 0, H], *data[1:]]
    target = {"k": 2, "types": retuned}
    shifted = base / "shifted.json"
    if build and not shifted.exists():
        from packet_planes import proposed

        new = proposed(target)
        verify(target, new, True)
        save(new, shifted)
    other = read(shifted)
    price = verify(target, other, True)
    require(other["row"] in [u, v], "shift changed allocation")
    require(price["trials"] == [1180484] * 2, "shifted trials")
    cases = []
    rates = []
    for sites in (data, retuned):
        balance = [half_peaks(sites, row) for row in (full, u, v)]
        x = Q(sites[0][0])
        mu = H / (1 - x) + Q(M, 2)
        rates.append(mu)
        require(2_090_000 < mu < 2_110_000, "window scale")
        # Every contrast is log2(left/right) in units 2^-160.
        cases.append({"sites": sites, "scale": str(mu), "contrasts": balance})
    require(
        all(hi < 0 for lo, hi in cases[1]["contrasts"]),
        "a shifted maximum lies on the left",
    )
    require(
        max(map(abs, cases[0]["contrasts"][0])) * 10**20 < 1 << 160,
        "unequal original peaks",
    )
    # The profile derivative with respect to log scale is bounded by four.
    require(
        0 < rates[0] - rates[1] < 5
        and 4 * Q(rates[0] - rates[1], rates[1]) + Q(7, H) < ACCURACY,
        "bias",
    )
    require(H >= 1000 and 9 * 2_110_000**2 * H < 3**1000, "left tail")
    # cosh(t)-1 <= t^2/(2*(1-t^2/12)) using successive ratios.
    t = Q(1, 200)
    growth = 2 * rates[0] * t * t / (2 * (1 - t * t / 12))
    require(growth < 53 and CUT * t == 120, "exponential bound")
    # e^67 from below, e^2 from above by 9.
    lower = sum(Q(67**i, factorial(i)) for i in range(101))
    require(8 * 9 * rates[0] ** 2 * (1 << 40) < lower, "Chebyshev tail")
    # Hoeffding coefficient, upper rounding included. log(40) < 3.689.
    require(
        sum(Q(3689, 1000) ** i / factorial(i) for i in range(22)) > 40,
        "tail coefficient",
    )
    return {
        "format": "pqsp-window-1",
        "degree": 2 * N,
        "rows": [u, v],
        "cases": cases,
        "scale_bits": 160,
        "fixed_trials": report["trials"][1],
        "shifted_trials": price["trials"][1],
        "shifted_K": price["K"],
        "serial_degree": CUT + 3,
        "serial_trials": 73780,
        "bias": str(ACCURACY),
    }


if __name__ == "__main__":
    a = ArgumentParser(description=__doc__)
    a.add_argument("base", type=Path)
    a.add_argument("--build", action="store_true")
    args = a.parse_args()
    exp = certificate(args.base, args.build)
    key = args.base / "window.json"
    if args.build and not key.exists():
        save(exp, key)
    require(identical(read(key), exp), "window changed")
    print(
        [
            exp[k]
            for k in (
                "fixed_trials",
                "shifted_trials",
                "serial_degree",
                "serial_trials",
                "bias",
            )
        ]
    )
