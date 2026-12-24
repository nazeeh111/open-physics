"""An extra proof that all amplitude/phase triples lie in certified charts.

No verifier imports. Do not approximate the polar coordinates of the centres
for any *accepted* bound. Instead use one rational rotation for every point of
a rectangular solid, and test the physical Cartesian distance on its corners.
See Sections 2 and 5 of the accompanying paper and the proof in README.md.
Integer arithmetic and rational Taylor bounds determine every acceptance.
"""

import time
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import atan2, factorial, isqrt, lcm
from pathlib import Path

if not __debug__:
    raise SystemExit("Keep Python assertions enabled.")
W = Path(__file__).resolve().parents[1] / "violation"
U = 10**9  # Cartesian coordinates and radii
T = 10**12  # angles in radians
R = 10**19  # trigonometric enclosures
Q = 523598775599


def reciprocal_angle(d):
    x = sum(F((-1) ** k, (2 * k + 1) * d ** (2 * k + 1)) for k in range(20))
    return x, x + F(1, 41 * d**41)


assert (16 * reciprocal_angle(5)[1] - 4 * reciprocal_angle(239)[0]) * T < 6 * Q
# Upper bound on the possible excess computed separately for each of the eight open cases.
rule = [
    (0, 62000, 18500),
    (62000, 70000, 19500),
    (70000, 74000, 20400),
    (74000, 78000, 20900),
    (78000, 82000, 21600),
    (82000, 86000, 22600),
    (86000, 90000, 23500),
    (90000, 100000, 24500),
]


def need(x, X, y, Y):
    # If a case intersects the solid, s >= lo and s < d+(X^2+Y^2)/4.
    # Also delta <= hi-(x^2+y^2)/4. All bounds below are rounded up.
    high2 = X * X + Y * Y
    low = 10**6 * (x * x + y * y) // (4 * U * U)
    return max(
        min(d, hi - low) for lo, hi, d in rule if (lo - d) * 4 * U**2 < high2 * 10**6
    )


# Reconstruct all constant terms by counting walks in two indeterminates and their inverses.
scale = 4 * factorial(14) * lcm(*range(1, 15)) * (8 * U) ** 14


def kernel():
    current = {(0, 0, 0): 1}
    data = []
    for k in range(1, 15):
        out = Counter()
        for (a, b, i), v in current.items():
            for j in (1, -1):
                out[a + j, b, i + 1] += v
                out[a, b + j, i] += v
        current = out
        if k % 2 == 0:
            j = k // 2
            c = scale // ((k - 1) * (8 * U) ** k) * (-1) ** j * 5**k
            data.extend(
                (i, k - i, w * c) for (a, b, i), w in current.items() if a == b == 0
            )
    return data


coefs = kernel()


@lru_cache(maxsize=100000)
def outside(x, y):
    s = x * x + y * y
    if 5 * s >= 2 * U * U:
        return True
    if 100 * s < 28 * U * U:
        return False
    p = 5 * s * (scale // (4 * U * U))
    return 5 * (p + sum(a * x**i * y**j for i, j, a in coefs)) >= scale


D = factorial(16) * T**15
E = D // factorial(16)
# Both Taylor polynomials through degree fifteen have remainder <= 1/16! for |u|<=1.
ev = [(-1) ** j * (D // (factorial(2 * j) * T ** (2 * j))) for j in range(8)]
od = [(-1) ** j * (D // (factorial(2 * j + 1) * T ** (2 * j + 1))) for j in range(8)]


@lru_cache(maxsize=100000)
def trig(t):
    assert abs(t) <= T
    v = t * t
    co = ev[-1]
    si = od[-1]
    for k in range(6, -1, -1):
        co = co * v + ev[k]
        si = si * v + od[k]
    si *= t
    return (co - E) * R // D, (si - E) * R // D, -(((-si - E) * R) // D)


def lower(c, d, t):
    co, si, su = trig(t)
    return c * co + d * (si if d >= 0 else su)


def verify(z, x, X, y, Y, q, Q, psi):
    k, a, c, d, r, b, goal, angle = z
    if 3 * abs(psi) > T or 5 * max(abs(q + 5 * psi), abs(Q + 5 * psi)) > 4 * T:
        return -1
    # At |t|<=4/5 the cosine is >=17/25 and the absolute sine <=4/5.
    # Because |d|<=3c/5 this gives c cos(t)+d sin(t)>=c/5.
    # The negative second derivative implies the minimum is at an endpoint.
    u = a * trig(3 * psi)[0]
    v = min(lower(c, d, q + 5 * psi), lower(c, d, Q + 5 * psi))
    lhs = (
        R * (a * a + c * c + d * d)
        + max(x * (x * R - 2 * u), X * (X * R - 2 * u))
        + max(y * (y * R - 2 * v), Y * (Y * R - 2 * v))
    )
    return r * r * R - lhs


def records():
    f = W / "charts.bin"
    assert (
        sha256(f.read_bytes()).hexdigest()
        == "da1358bf2826569ac191d7a5cc79f463e37346d28fc5151a93bff5d7a78429f6"
    )
    acc = []
    with f.open("rb") as s:
        assert s.readline() == b"KG3-CHARTS-1\n" and int(s.readline()) == 654
        for i in range(654):
            p, n, *_ = map(int, s.readline().split())
            a, c, d, r, band, *_ = map(int, s.readline().split())
            assert a >= 0 and c >= 0 and 5 * abs(d) <= 3 * c and r > 0
            for _ in range(7):
                s.readline()
            s.seek(8 * p * n, 1)
            # Polar angle is purely heuristic, all accepted comparisons use a,c,d.
            acc.append(
                (
                    i,
                    a,
                    c,
                    d,
                    r * 1000,
                    isqrt(c * c + d * d),
                    band,
                    round(T * atan2(d, c)),
                )
            )
        assert s.tell() == f.stat().st_size
    return acc


def run():
    start = time.monotonic()
    A = records()
    stack = [(0, 640000000, 0, 640000000, 0, Q, A, 0)]
    count = closed = excl = peak = 0
    least = 10**60
    cover = Counter()
    while stack:
        x, X, y, Y, q, t, records0, depth = stack.pop()
        count += 1
        peak = max(peak, depth)
        if count % 100000 == 0:
            print(
                "visited",
                count,
                closed,
                excl,
                peak,
                len(cover),
                round(time.monotonic() - start, 1),
                flush=True,
            )
        assert count <= 2500000 and depth < 92, (count, depth, x, X, y, Y, q, t)
        if outside(x, y):
            excl += 1
            continue
        target = need(x, X, y, Y)
        near = []
        guess = []
        for z in records0:
            i, a, c, d, r, b, band, angle = z
            if x > a + r or X < a - r or y > b + r + 1 or Y < b - r:
                continue
            near.append(z)
            if band < target:
                continue
            left = (
                r * r
                - max(abs(x - a), abs(X - a)) ** 2
                - max(0, abs(y - b) - 1, abs(Y - b) - 1) ** 2
            )
            if left < 0:
                continue
            w = angle - (q + t) * 0.5
            # Restrict proposal generation and order candidates only.
            A0 = 9 * a * X
            B0 = b * Y
            psi = round(w * 5 * B0 / (A0 + 25 * B0)) if A0 + 25 * B0 else 0
            top = (
                left - (A0 * psi**2 + B0 * (abs(5 * psi - w) + (t - q) / 2) ** 2) / T**2
            )
            if top >= -0.01 * r * r:
                guess.append((-top, i, psi, z))
        for _, i, psi, z in sorted(guess):
            margin = verify(z, x, X, y, Y, q, t, psi)
            if margin < 0:
                continue
            assert z[6] >= target
            cover[i] += 1
            least = min(least, margin)
            closed += 1
            break
        else:
            assert near, ("no candidates", x, X, y, Y, q, t)
            opt = [(X - x) * T, (Y - y) * T, Y * (t - q)]
            k = opt.index(max(opt))
            coords = [x, X, y, Y, q, t]
            j = 2 * k
            if coords[j + 1] - coords[j] <= 1:
                if t - q > 1:
                    k = 2
                    j = 4
                else:
                    raise ArithmeticError((x, X, y, Y, q, t))
            mid = (coords[j] + coords[j + 1]) // 2
            for side in [0, 1]:
                ch = coords[:]
                ch[j + side] = mid
                stack.append((*ch, near, depth + 1))
    assert 2 * (closed + excl) == count + 1 and least > 0
    print(
        "Cartesian cover passed.",
        count,
        "nodes,",
        closed,
        "covered boxes,",
        excl,
        "excluded,",
        peak,
        "maximum depth,",
        len(cover),
        "regions used.",
    )
    print("Least certified squared radius minus squared distance", F(least, R * U * U))


if __name__ == "__main__":
    run()
