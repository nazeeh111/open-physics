"""Optimal allocation of two root types, for every choice of their locations.

A row (d,i) has degree d and i roots of the first type. Slots may be empty.
The result compresses repeated rows and includes a constant-size proof.
Only integers are used, also for very large degrees and slot counts.
"""

import sys
from argparse import ArgumentParser
from json import dumps, loads
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def determinant(p, q):
    return p[0] * q[1] - p[1] * q[0]


def valid(p, q):
    return (
        type(p) in (list, tuple)
        and len(p) == 2
        and all(type(x) is int for x in p)
        and 0 <= p[1] <= p[0] <= q
    )


def check_input(n, m, k, q):
    require(all(type(v) is int for v in (n, m, k, q)), "integer inputs required")
    require(0 <= m <= n and 1 <= n <= k * q and k >= 1 and q >= 1, "infeasible input")


def verify(n, m, k, q, report):
    """Verify the allocation by a single triangle, without running the search."""
    check_input(n, m, k, q)
    require(type(report) is dict and set(report) == {"triangle", "rows"}, "result fields")
    triangle = report["triangle"]
    require(
        type(triangle) is list and len(triangle) == 3 and all(valid(p, q) for p in triangle),
        "certificate rows",
    )
    p, t, r = map(tuple, triangle)
    D = determinant(p, t)
    x, y = determinant(r, t), determinant(p, r)
    require(D > 0 and min(x, y) >= 0 and x + y == D - 1, "invalid determinant")
    require(r[0] < min(p[0], t[0]) and p[0] + t[0] - r[0] > q, "invalid degrees")
    rows = report["rows"]
    require(type(rows) is list and 1 <= len(rows) <= 3, "row types")
    slots = size = first = 0
    seen = set()
    for row in rows:
        require(
            type(row) in (list, tuple) and len(row) == 3 and valid(row[1:], q), "row format"
        )
        count, d, i = row
        require(type(count) is int and count > 0 and (d, i) not in seen, "multiplicity")
        seen.add((d, i))
        slots += count
        size += count * d
        first += count * i
        if min(x, y) > 0:
            require((d, i) in (p, t, r), "unsupported row")
        else:
            require(d * p[1] == i * p[0] or d * t[1] == i * t[0], "unsupported direction")
    require((slots, size, first) == (k, n, m), "inventory or width")
    return True


def solve(n, m, k, q):
    """Return up to three [copies, degree, first count] rows and a proof."""
    check_input(n, m, k, q)
    target = (n, m)
    i = min(q - 1, q * m // n)
    p, t, r = (q, i), (q, i + 1), (q - 1, i)
    while True:
        D = determinant(p, t)
        a, b = determinant(target, t), determinant(p, target)
        x, y = determinant(r, t), determinant(p, r)
        z = k * D - a - b
        require(min(a, b, x, y, z) >= 0 and x + y + 1 == D, "lost enclosing triangle")
        if x * y == 0:
            # There is an exact decomposition on the two bounding rays.
            ray, other, units, whole = (t, p, b, a // D) if x == 0 else (p, t, a, b // D)
            copies = k - whole
            parts, hi = divmod(units, max(1, copies))
            rows = [[whole, *other]] if whole else []
            for count, size in ((hi, parts + 1), (copies - hi, parts)):
                if count:
                    rows.append([count, ray[0] * size // D, ray[1] * size // D])
            break
        if a >= z * x and b >= z * y:
            rows = [
                [h, *u] for h, u in (((a - z * x) // D, p), ((b - z * y) // D, t), (z, r)) if h
            ]
            break
        # Choose the cone containing the target. This determines
        # a side even when both outer inequalities failed.
        left = a * y >= b * x
        if left:
            h, w, minor, major, outside = p, t, x, y, a
        else:
            h, w, minor, major, outside = t, p, y, x, b
        # Straight runs keep h fixed and move w by a constant vector.
        advance = major // (minor + 1)
        if advance:
            # One step changes the coefficient opposite h by
            # det(target,r-w), adjusted for orientation. The second
            # ray coordinate is unchanged. All constraints are affine.
            a1 = determinant(target, r) if left else determinant(r, target)
            loss = outside - a1
            if loss > 0:
                advance = min(advance, outside // loss)
            decrease = k * (minor + 1) - loss
            if decrease > 0:
                advance = min(advance, z // decrease)
            require(advance >= 1, "failed fan descent")
            v = (r[0] - w[0], r[1] - w[1])
            w = (w[0] + advance * v[0], w[1] + advance * v[1])
            r = (w[0] + v[0], w[1] + v[1])
        else:
            scale = minor // major
            new = (
                (scale + 2) * r[0] - w[0] - scale * h[0],
                (scale + 2) * r[1] - w[1] - scale * h[1],
            )
            w, r = r, new
        p, t = (h, w) if left else (w, h)
    result = {"triangle": [list(u) for u in (p, t, r)], "rows": rows}
    verify(n, m, k, q, result)
    return result


def checked_pairs(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate field")
    return result


def read_certificate(path):
    if path == "-":
        raw = sys.stdin.buffer.read(131073)
    else:
        with Path(path).open("rb") as stream:
            raw = stream.read(131073)
    require(len(raw) <= 131072, "certificate exceeds 128 KiB")
    return loads(raw.decode("utf-8"), object_pairs_hook=checked_pairs)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="total root count")
    parser.add_argument("m", type=int, help="first root count")
    parser.add_argument("k", type=int, help="number of available slots")
    parser.add_argument("q", type=int, help="degree cap")
    parser.add_argument(
        "--verify", metavar="FILE", help="check a saved solution, use - for standard input"
    )
    args = parser.parse_args()
    try:
        if args.verify is None:
            print(dumps(solve(args.n, args.m, args.k, args.q), separators=(",", ":")))
        else:
            verify(args.n, args.m, args.k, args.q, read_certificate(args.verify))
            print(
                "Verified. These counts are globally optimal for every pair of root locations."
            )
    except (OSError, ValueError, RecursionError) as err:
        parser.error(str(err))


if __name__ == "__main__":
    main()
