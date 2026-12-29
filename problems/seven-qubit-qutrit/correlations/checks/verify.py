"""Verify a polynomial inequality for seven-qubit qutrit codes over the integers."""

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from moments import (
    N,
    UNIT,
    SINGLE,
    PAIR,
    TRIANGLE,
    ZERO,
    at,
    equations,
    form,
    lin,
    mass,
    require,
    vanishes,
)

THIRD = mass(3)
SIGNED_DET = at((0, 0, 0, 2), 126)
CROSS = at((0, 1, 2, 0), 2835)
JORDAN = lin((1, at((1, 1, 2, 0), 34020)), (1, at((0, 0, 1, 2), 11340)))


def row(key, *data):
    """Coefficients in powers 0, 1, 2 of the interpolation parameter."""
    if isinstance(key, list):
        left, right = data
        require(key[0] in ("a", "b"), "operator")
        probe = tuple(key)
        if left:
            cross = lin((1, form(probe, left, right)), (1, form(probe, right, left)))
            return form(probe, left, left), cross, form(probe, right, right)
        diagonal = form(probe, right, right)
        return ZERO, diagonal, lin((-1, diagonal))
    require(all(type(i) is int for i in data), "integer parameters")
    if key == "U":
        p, q = data
        return (
            ZERO,
            lin((14 * p * q, CROSS)),
            lin((15 * p * p, SINGLE), (7 * q * q, THIRD)),
        )
    if key == "T":
        (sign,) = data
        require(sign in (-1, 1), "Jordan sign")
        return ZERO, lin((6 * sign, JORDAN)), lin((17, THIRD))
    require(key == "D", "unknown test")
    sign, factor = data
    require(sign in (-1, 1) and factor in (0, 1, 2), "triangle parameters")
    h = lin((-8, TRIANGLE), (-6 * sign, SIGNED_DET))
    k = lin((3, PAIR))
    return ((h, k, ZERO), (ZERO, h, k), (h, lin((1, k), (-1, h)), lin((-1, k))))[factor]


def check(c):
    require(set(c) == {"coefficients", "tests"}, "fields")
    g, h, k = c["coefficients"]
    require(all(type(x) is int and x > 0 for x in (g, h, k)), "target signs")
    require(3333 * h == 10000 * (g + k), "coefficient comparison")
    rows = [lin((-g, PAIR)), lin((h, SINGLE)), lin((-k, UNIT))]
    for weight, key, *data in c["tests"]:
        require(type(weight) is int and weight > 0, "positive integer multiplier")
        for i, v in enumerate(row(key, *data)):
            rows[i] = lin((1, rows[i]), (weight, v))
    for i, v in enumerate(rows):
        vanishes(v, "power " + str(i))
    return len(c["tests"])


def main():
    from math import gcd

    data = json.loads((HERE / "proof.json").read_bytes())
    n = check(data)
    g, h, k = data["coefficients"]
    d = gcd(g + k, h)
    print(N, "moments,", len(equations()), "independent detection equations")
    print(n, "positive multipliers. All three coefficient identities verified.")
    print(
        "sqrt(A2) >= %d/%d times A1, including the zero case." % (h // d, (g + k) // d)
    )


if __name__ == "__main__":
    main()
