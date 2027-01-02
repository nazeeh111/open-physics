"""Group rational complex roots once for later subset selection.

The functions consume (real, imaginary) pairs. All indices start at zero.
Use integers, strings accepted by fractions.Fraction or Fraction objects.
The input is an occurrence list, including multiplicities.
"""
import argparse
import json
import sys
from fractions import Fraction as Q


def rational(x):
    if isinstance(x, bool) or not isinstance(x, (int, str, Q)):
        raise ValueError("Supply integer coordinates or rational strings.")
    return Q(x)


def scores(roots):
    out = []
    for a, b in roots:
        t = a*a + b*b
        out.append((Q(0), Q(1)) if t <= 4 else (-a/(t+abs(a)), 1/t))
    return out


def validate(groups, d, n):
    """Every input occurrence must appear once at the required degree."""
    if (len(groups) != d or any(d*len(g) != n for g in groups)
            or any(type(i) is not int for g in groups for i in g)
            or sorted(i for g in groups for i in g) != list(range(n))):
        raise ValueError("Invalid factorization indices.")


def sorted_rows(data, d, repair):
    n = len(data)
    if repair and 16*sum(t for _, t in data) > d:
        raise ValueError("The sufficient load bound H <= d/16 failed.")
    order = sorted(range(n), key=lambda k: -data[k][0])
    w, h = [Q(0)]*d, [Q(0)]*d
    groups = [[] for _ in range(d)]
    for i in range(0, n, d):
        for j, z in zip(sorted(range(d), key=w.__getitem__),
                        order[i:i+d], strict=True):
            groups[j].append(z)
            w[j] += data[z][0]
            h[j] += data[z][1]
    if not repair:
        return groups
    heavy = {j for j in range(d) if 4*h[j] > 5}
    if heavy:
        for r in range(n//d):
            local = [data[g[r]][1] for g in groups]
            limit = 2*sum(local)/d
            recipients = iter(j for j in range(d) if j not in heavy and
                              4*h[j] <= 1 and local[j] <= limit)
            for j in range(d):
                if j not in heavy or local[j] <= limit:
                    continue
                k = next(recipients)
                groups[j][r], groups[k][r] = groups[k][r], groups[j][r]
                change = local[j]-local[k]
                h[j] -= change
                h[k] += change
    if any(4*sum(data[i][1] for i in g) > 5 for g in groups):
        raise ArithmeticError("Row correction failed.")
    return groups


def recognize(roots, d):
    """Identify the three-site model, allowing independent conjugations."""
    q = len(roots)//d
    if d < 5 or q < 3:
        return None
    a, b, c = [], [], []
    B = C = None
    for i, (x, y) in enumerate(roots):
        if (x, y) == (1, 0):
            a.append(i)
        elif y == 0 and -x >= 2*q-1 and B in (None, -x):
            B = -x
            b.append(i)
        elif x == 0 and y != 0 and C in (None, abs(y)):
            C = abs(y)
            c.append(i)
        else:
            return None
    if (len(a), len(b), len(c)) != (2, d*(q-2), 2*d-2) or C*C < B:
        return None
    return a, b, c


def exact_groups(pools, d, q):
    b = q-2
    types = [(1, b+1, 0)]*2 + [(0, b-1, 3)]*2 + [(0, b, 2)]*(d-4)
    return [[pool.pop() for pool, n in zip(pools, counts, strict=True)
             for _ in range(n)] for counts in types]


def allocate(roots, d, method="auto"):
    """Return the chosen rule and a list of packets of occurrence indices.

    Auto recognizes the exact family first, then tries the sufficient
    repair condition. The raw LD heuristic requires an explicit request.
    """
    if type(d) is not int or d < 2 or not roots or len(roots) % d:
        raise ValueError("Supply a positive multiple of d >= 2 occurrences.")
    roots = [(rational(a), rational(b)) for a, b in roots]
    n = len(roots)
    if method not in {"auto", "sites", "repair", "ld"}:
        raise ValueError("Unknown assignment method.")
    if method in {"auto", "sites"}:
        pools = recognize(roots, d)
        if method == "sites" and pools is None:
            raise ValueError("Input is outside the exact three-site family.")
        method = "sites" if pools is not None else "repair"
    if method == "sites":
        groups = exact_groups(pools, d, n//d)
    else:
        groups = sorted_rows(scores(roots), d, method == "repair")
    validate(groups, d, n)
    return method, groups


def example(d=128, q=3, B=32, C=512):
    """The stable sort places both endpoint roots in the same packet."""
    return [(-B, 0)]*(d*(q-2)) + ([(1, 0)] + [(0, C)]*(d-1))*2


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--method", choices=["auto", "sites", "repair", "ld"],
                   default="auto")
    p.add_argument("--example", action="store_true",
                   help="Use the degree-384 example instead of JSON on stdin.")
    args = p.parse_args()
    try:
        inp = {"d": 128, "roots": example()} if args.example else json.load(sys.stdin)
        name, groups = allocate(inp["roots"], inp["d"], args.method)
    except (TypeError, KeyError, ValueError, ZeroDivisionError) as err:
        p.error(str(err))
    print(json.dumps({"method": name, "q": len(groups[0]), "packets": groups}))


if __name__ == "__main__":
    main()
