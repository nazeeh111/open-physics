"""Exact representation changes and the dispatch policy.

A root inventory is represented internally by pairs (real part, squared
imaginary part). It can cover a pair of conjugate locations by one column.
"""

from collections import Counter
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

import check
from check import insist, nat, rational

JOB = "pqsp-factor-3"
BUDGET = ("eta", "delta", "tail")
RESUMABLE = ("triangle", "prices", "polish")
APPROX = ("carrier", "mesh")
COUNT_MODES = (*RESUMABLE, "rows", "cyclic")
ROOT_ALGORITHMS = (*COUNT_MODES, "strip", "clusters", "three")
METHODS = (*ROOT_ALGORITHMS, "direct", "matching", *APPROX, "plan")
DEPENDENCIES = {
    "triangle": ("triangles", "triangle_check"),
    "prices": ("prices", "price_check"),
    "three": ("rates", "three_check"),
    "strip": ("strip", "strip_check"),
    "clusters": ("clusters", "cluster_check"),
}
ROOT = Path(__file__).resolve().parents[1]


def available(name):
    if name in DEPENDENCIES:
        area, reader = DEPENDENCIES[name]
        path = ROOT / area / "software" / (reader + ".py")
        insist(path.is_file(), f"{name} requires the sibling {area}/software/ directory")


def inventory(data):
    """A counter for roots, None for an explicit response."""
    insist(type(data) is dict and {"k", "q"} <= data.keys(), "expected k and q")
    k, q = nat(data["k"], 1), nat(data["q"], 1)
    if "coefficients" in data:
        insist(
            set(data) <= {"k", "q", "basis", "coefficients", "error"},
            "unknown coefficient input field",
        )
        check.target(data)
        insist(rational(data.get("error", 0)) >= 0, "negative error")
        return None
    key = "roots" if "roots" in data else "quadratics" if "quadratics" in data else "sites"
    insist(
        set(data) - {"radius", "degrees"} == {"k", "q", key} and k >= 2,
        "use coefficients, roots, sites or quadratics, with k >= 2 for root inputs",
    )
    rows = data[key]
    insist(type(rows) is list and rows, "expected a list of root arrays")
    pool = Counter()
    for row in rows:
        indexed = key == "roots"
        insist(
            type(row) is list and len(row) in ((2,) if indexed else (2, 3)),
            "inconsistent root array",
        )
        x = rational(row[0])
        v = rational(row[1]) if indexed or len(row) == 3 else Q(0)
        h = v if key == "quadratics" else v * v
        insist(h >= 0, "squared heights must be nonnegative")
        if not indexed and "radius" in data:
            insist(
                (x, h) not in pool, "combine equal or conjugate sites before applying a radius"
            )
        pool[x, h] += 1 if indexed else nat(row[-1], 1)
    n = sum(pool.values())
    insist(n <= k * q, "insufficient capacity")
    if "radius" in data:
        insist("degrees" not in data, "cannot combine radius and prescribed degrees")
        insist(rational(data["radius"]) >= 0, "negative radius")
    if "degrees" in data:
        degrees = data["degrees"]
        insist(
            type(degrees) is list
            and len(degrees) == k
            and all(nat(i) <= q for i in degrees)
            and sum(degrees) == n,
            "invalid degree list",
        )
    return pool


def square_root(h):
    a, b = isqrt(h.numerator), isqrt(h.denominator)
    insist(
        a * a == h.numerator and b * b == h.denominator,
        "this route requires rational imaginary parts, try triangle or prices",
    )
    return Q(a, b)


def fits(n, k, q, s):
    return s <= 2 or s == 3 and n == k * q


def compatible(data, pool, method):
    k, q = data["k"], data["q"]
    available(method)
    if pool is None:
        insist(method not in ROOT_ALGORITHMS, "this method requires roots")
    else:
        insist(method not in (*APPROX, "plan"), "provide coefficients for this method")
        n = sum(pool.values())
        insist(
            "radius" not in data or method in ("triangle", "rows", "cyclic", "polish"),
            "only triangle, rows, cyclic and polish enforce the radius",
        )
        insist(
            "degrees" not in data or method == "prices",
            "only prices enforces prescribed degrees",
        )
        if method == "triangle":
            insist(
                fits(n, k, q, len(pool)),
                "triangle needs at most three sites including unused capacity",
            )
        if method in ("prices", "polish"):
            insist(k <= 256, f"{method} accepts at most 256 slots")
        if method in ("clusters", "strip", "three"):
            insist(n == k * q, f"{method} requires a full inventory of k*q roots")
        if method == "clusters":
            insist(all(not h for x, h in pool), "clusters requires real roots")
        if method == "strip":
            insist(all(2 * x * x <= 1 for x, h in pool), "outside the vertical strip")
        if method == "three":
            insist(len(pool) <= 3, "three supports at most three sites")
        if method in ("strip", "three"):
            for _, h in pool:
                square_root(h)
    if method == "matching":
        insist(q == 2, "matching requires q = 2")
    if method in APPROX:
        insist(
            rational(data.get("error", 0)) > 0,
            "specify a positive input error for approximation",
        )


def translate(data, pool, method):
    """Keep input spelling for native solvers if no conversion is needed."""
    if pool is None:
        return data
    k, q = data["k"], data["q"]
    sites = data.get("sites")
    if method in ("rows", "cyclic", "polish"):
        return data
    if method in RESUMABLE:
        if "roots" not in data and len(data.get("sites", data.get("quadratics"))) == len(pool):
            return data
        extra = {key: data[key] for key in ("radius", "degrees") if key in data}
        # Group by first appearance, preserving rational imaginary parts.
        if "quadratics" in data:
            return dict(
                k=k,
                q=q,
                quadratics=[[str(x), str(h), m] for (x, h), m in pool.items()],
                **extra,
            )
        return dict(
            k=k,
            q=q,
            sites=[[str(x), str(square_root(h)), m] for (x, h), m in pool.items()],
            **extra,
        )
    if method == "clusters":
        if sites and all(len(row) == 2 for row in sites) and len(pool) == len(sites):
            return data
        return dict(k=k, q=q, sites=[[str(x), m] for (x, _), m in pool.items()])
    if method == "three":
        if sites and len(sites) <= 3 and all(len(row) == 3 for row in sites):
            return data
        return dict(
            k=k, q=q, sites=[[str(x), str(square_root(h)), m] for (x, h), m in pool.items()]
        )
    if method == "strip":
        if "roots" in data:
            return data
        roots = []
        for (x, h), m in pool.items():
            y = square_root(h)
            roots.extend([[str(x), str(y)] for _ in range(m)])
        return dict(k=k, q=q, roots=roots)
    from poly import power, product

    response = product(power([x * x + h, -2 * x, 1], m) for (x, h), m in pool.items())
    return dict(k=k, q=q, coefficients=list(map(str, response)))


def automatic(data, pool, search, moving, interval, limit):
    """Return a method and a reason. No result is inferred from the choice."""
    k, q = data["k"], data["q"]
    if pool is None:
        n = (len(data["coefficients"]) - 1) // 2
        if q == 2 and not (search and n <= 14):
            return (
                "matching",
                "Quadratic capacity permits a price bound from singles and pairs.",
            )
        return "direct", "The response is given by coefficients."
    n, s = sum(pool.values()), len(pool)
    if interval:
        return "prices", "The request permits relaxed price cuts."
    if "degrees" in data:
        return "prices", "The allocation must respect prescribed slot degrees."

    if fits(n, k, q, s) and not (
        not moving
        and "roots" in data
        and "radius" not in data
        and n == k * q
        and n <= 15
        and all(2 * x * x <= 1 for x, h in pool)
    ):
        return "triangle", "Three coordinates cover the sites and any unused capacity."
    if moving:
        return "prices", "A price tree can pause and resume on this inventory."
    if n <= q and "radius" not in data:
        return "cyclic", "All roots fit into one slot. This attains unit cost."
    if "radius" not in data and n == k * q:
        indexed = "roots" in data
        if (
            (indexed or n <= 128)
            and all(2 * x * x <= 1 for x, h in pool)
            and "quadratics" not in data
        ):
            if not search or n <= 15 or q <= 2:
                return "strip", "The endpoint rule applies to this vertical strip."
        if all(not h for x, h in pool) and k <= 16:
            from cluster_check import Input

            try:
                Input(translate(data, pool, "clusters")).budget()
                return "clusters", "Two real sites leave a small allocation problem."
            except ValueError:
                pass
    if s <= 128:
        from row_model import short_list

        if short_list(data, pool, limit) is not None:
            return "rows", "The feasible slot types fit the row budget."
    if "radius" in data:
        return "cyclic", "The row budget is too small. This sweep still enforces the radius."
    if n == k * q and "roots" in data and all(2 * x * x <= 1 for x, h in pool):
        return "strip", "Endpoint tests can establish a common peak without enumeration."
    if q == 2 and k <= max(n, 256) and ("roots" in data or n <= 128):
        return "matching", "The quadratic price test covers all singleton and pair assignments."
    if n <= 14 and k <= 256:
        return "direct", "The response is small enough to expand and check directly."
    if k <= 256 and (search or (k - 1) * s <= 24):
        return "prices", "Price cuts can account for all remaining allocations."
    return "cyclic", "The count sweep keeps slot repetitions compressed."


def limits(data, pool, method, search):
    k, q = data["k"], data["q"]
    if pool is not None and method == "clusters" and search and q > 1:
        from cluster_check import Input

        Input(translate(data, pool, method)).budget()
    if search and min(k, q) > 1:
        if method in APPROX and k * q > 14:
            coeff = data["coefficients"]
            # Only a negative leading term of full degree could cancel
            # the leading positive carrier (at most half lost to mesh).
            insist(
                len(coeff) == 2 * k * q + 1 and rational(coeff[-1]) < 0,
                "the changed response exceeds the 14-root search limit",
            )
        if method == "direct" or (method == "plan" and q != 2):
            n = len(data["coefficients"]) - 1 if pool is None else 2 * sum(pool.values())
            insist(n <= 28, "direct search has a 14-root limit")
        if method == "three":
            insist(k <= 12 and k * q <= 100, "three search needs k <= 12 and k*q <= 100")
