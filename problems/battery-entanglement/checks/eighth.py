"""Integer interval certificate for <1/8 bit from the same-parity rotation.

Arguments and proof in Appendix B of the paper. Python 3.11+.
Run with python3 -B eighth.py. All decisions use integers.
"""

from collections import Counter
from functools import cache, lru_cache
from math import isqrt

N = 4096  # 1/N angular mesh, theta=(pi/4)*y
Q = 1 << 36  # fixed scale for lower and upper bounds
MAX = 5  # maximum rotation depth


def ceilroot(a):
    return 0 if a == 0 else isqrt(a - 1) + 1


@cache
def cosine(j):
    """Outward Q-scaled bounds on cos(pi*j/(4*N)) from half angles."""
    if not 0 <= j <= 2 * N:
        raise ArithmeticError("angle outside first quadrant")
    if j == 0:
        return Q, Q
    if j == 2 * N:
        return 0, 0
    if j <= N:
        x, y = cosine(2 * j)
    else:
        a, b = cosine(4 * N - 2 * j)
        x, y = -b, -a
    return isqrt(Q * (Q + x) // 2), ceilroot(Q * (Q + y) // 2)


@cache
def gap(i, j):
    """Forced open gap y in (i/N,j/N), represented by inward cosines."""
    if i >= j:
        return ()
    return ((cosine(2 * i)[0], cosine(2 * j)[1]),)


def central(x, y):
    """cos(a_left)>=x/Q and cos(a_right)<=y/Q."""
    if 2 * x * x <= Q * Q or 2 * y * y >= Q * Q:
        return Q
    # cos^2(a-pi/4)=1/2 + cos a sin a, largest at the closest endpoint
    return min(
        Q,
        ceilroot(
            Q * Q // 2 + max(x * ceilroot(Q * Q - x * x), y * ceilroot(Q * Q - y * y))
        ),
    )


@lru_cache(maxsize=65536)
def rotate(gaps, depth):
    value = min((central(x, y) for x, y in gaps), default=Q)
    if depth and gaps:
        reflected = tuple(
            (isqrt(Q * Q - y * y), ceilroot(Q * Q - x * x)) for x, y in gaps
        )
        for z in (gaps, reflected):
            g = tuple((x * x // Q, (y * y + Q - 1) // Q) for x, y in z)
            h = tuple(
                (
                    2 * Q * Q * x // (Q * Q + x * x),
                    (2 * Q * Q * y + Q * Q + y * y - 1) // (Q * Q + y * y),
                )
                for x, y in z
            )
            a = rotate(g, depth - 1)
            b = rotate(h, depth - 1)
            value = min(value, ceilroot((a * (Q + b) + 1) // 2))
    return value


def cap(length, limit):
    """Lower bound on product of cos(theta gaps) for total <=length, each <=limit."""
    k, r = divmod(length, limit)
    return cosine(limit)[0] ** k * cosine(r)[0] // Q**k


counts = Counter()


def certify(d, D, u, U, e, E):
    """Boxes for longest gap d, distance u from left, longest remaining right gap e."""
    D = min(D, N - 2 * u, N - u - e)
    U = min(U, (N - d) // 2 + (N - d) % 2, N - d - e)
    E = min(E, D, N - d - u)
    if d > D or u > U or e > E:
        counts["empty"] += 1
        return
    # Lower bounds on B. Rounding or relaxing caps outwards only weakens them.
    B = max(
        cap(N, D),
        cosine(D)[0] * cap(U, D) * cap(N - u - d, max(E, N // 4)) // (Q * Q),
        cosine(D)[0] * cap(N - d, max(N // 4, U, E)) // Q,
    )
    forced = gap(U, u + d) + gap(N - e, u + d + e)
    for depth in range(MAX + 1):
        if rotate(forced, depth) ** 8 < 2 * B**8:
            counts[depth] += 1
            return
    widths = (D - d, U - u, E - e)
    if max(widths) <= 1:
        raise ArithmeticError((d, D, u, U, e, E, B, rotate(forced, MAX)))
    if D - d == max(widths):
        t = (D + d) // 2
        certify(d, t, u, U, e, E)
        certify(t, D, u, U, e, E)
    elif U - u == max(widths):
        t = (U + u) // 2
        certify(d, D, u, t, e, E)
        certify(d, D, t, U, e, E)
    else:
        t = (E + e) // 2
        certify(d, D, u, U, e, t)
        certify(d, D, u, U, t, E)


def main():
    if Q**8 >= 2 * cap(N, N // 4) ** 8:
        raise ArithmeticError("small gaps")
    certify(N // 4, N, 0, N // 2, 0, N // 2)
    if [counts[k] for k in range(MAX + 1)] != [254, 71, 189, 446, 200, 93]:
        raise ArithmeticError(("unexpected box counts", counts))
    print("All boxes certified. Counts by depth", dict(counts))


if __name__ == "__main__":
    main()
