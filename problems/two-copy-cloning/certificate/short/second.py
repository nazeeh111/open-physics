"""Endpoint replay of the extra identities, independent of vlin and half.

The word canonicalization and the ordering of derivative equations are
shared with the earlier proof. Projection insertions use the raw left or
right products. No slope vector is needed here.
"""

from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

old = run_path(str(Path(__file__).resolve().parent.parent / "verify.py"))
require = old["check"]
E = 10**12


def emit(out, x, y, a, b, weight):
    k, s = old["moment"](x, y, a, b)
    if s:
        out[k] += weight * s


def insert(out, label, side, weight):
    x, y, a, b = label
    mask = (15, 12, 3, 0)[y if side == 1 else x]
    for value in range(16):
        u, v = value & mask, value & (15 ^ mask)
        if side == 1:
            # W P_y moves Alice's factor of P_y left through Bob's part of W.
            sign = old["sign"](old["charge"](b), u)
            l = old["join"](a, (16*y+u,) if u else ())
            r = old["join"](b, (16*y+v,) if v else ())
            for j in range(4):
                emit(out, x, j, l, r, sign * weight)
        else:
            require(side == -1, "side")
            # P_x W moves Bob's factor of P_x right through Alice's part of W.
            sign = old["sign"](v, old["charge"](a))
            l = old["join"]((16*x+u,) if u else (), a)
            r = old["join"]((16*x+v,) if v else (), b)
            for j in range(4):
                emit(out, j, y, l, r, sign * weight)


def weights(rules, z):
    """Return 16 E times the sum of the weighted, unscaled equations at z."""
    out = Counter()
    for (kind, *body), y in rules:
        require(type(y) is int, "multiplier")
        if kind == "diff":
            key, idx = body
            series = list(old["derivatives"](old["checked_key"](key)))
            require(type(idx) is int and 0 <= idx < len(series), "derivative index")
            for k, t in series[idx].items():
                out[k] += 16 * y * t
        elif kind == "skew":
            x, a, b = old["checked_row"](body)
            require((not a or not b) and old["charge"](a+b) == 0, "locality")
            for j in range(4):
                emit(out, x, j, a, b, 64*y)
                # Real part of the adjoint pairing, with the boundaries swapped.
                emit(out, j, x, a, b, -64*y)
        elif kind == "eig":
            key, = body
            label = old["checked_key"](key)
            insert(out, label, 1, 64*y)
            insert(out, label, -1, -64*y)
        else:
            require(kind == "trial", "equation")
            key, side = body
            label = old["checked_key"](key)
            insert(out, label, side, y)
            out[label] -= 16 * y * z
    return out


def compare(rules, z, base, short, values, factor):
    """Compare every signed coefficient in probability-independent units."""
    extra = weights(rules, z)
    scale = base["SCALE"]
    for k in set(base["fixed"]) | set(short) | set(extra) | set(values):
        y = Q(base["fixed"].get(k, 0), scale)
        y += Q(extra.get(k, 0), 16*E)
        diff = Q(short.get(k, 0), 10**60) - 4*y/10**8
        require(diff*factor == values.get(k, 0), "endpoint coefficient")
