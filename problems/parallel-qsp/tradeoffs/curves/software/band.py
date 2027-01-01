"""Check the pairwise height condition by exact scans over rational projections.

Input uses one of the root formats of the accompanying factorizer.
Repeated roots are kept as counts. The procedure certifies a geometric
hypothesis only, without an estimate of the asymptotic error term.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
import json
from pathlib import Path


def reject_duplicates(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"repeated key {k}")
        obj[k] = v
    return obj


def number(v):
    if type(v) not in (int, str):
        raise ValueError("use integer or quoted rational coordinates")
    return F(v)


def read(data):
    if type(data) is not dict:
        raise ValueError("expected a JSON object")
    choices = set(data) & {"quadratics", "roots", "sites", "coefficients"}
    if len(choices) != 1 or "coefficients" in choices:
        raise ValueError("supply one of quadratics, roots or sites")
    key = choices.pop()
    values = data[key]
    if type(values) is not list or not values:
        raise ValueError("empty root list")
    result = []
    for row in values:
        if type(row) is not list:
            raise ValueError("a root row must be a list")
        if key == "roots":
            a, b = row
            count = 1
        elif len(row) == 2:
            a, count = row
            b = 0
        else:
            a, b, count = row
        if type(count) is not int or count < 1:
            raise ValueError("multiplicities must be positive integers")
        square = number(b) if key == "quadratics" else number(b)**2
        if square < 0:
            raise ValueError("negative squared height")
        result.append((number(a), square, count))
    return result


def greater(u, v, c):
    """Return sqrt(u) > sqrt(v) + c for rational u,v >= 0."""
    if c < 0:
        # sqrt(v) < sqrt(u) - c, with -c positive.
        gap = v-u-c*c
        return gap < 0 or gap*gap < 4*c*c*u
    gap = u-v-c*c
    return gap > 0 and gap*gap > 4*c*c*v


def sweep(rows, order, slope, ratio, direction):
    # In either direction the coordinate x=direction*a is increasing.
    # A maximizer of height+slope*x suffices for all earlier entries.
    chosen = None
    for j in order:
        a, height, _ = rows[j]
        x = direction*a
        if chosen is not None:
            if greater(peak, ratio*ratio*height, slope*(x-left)):
                return chosen, j
        if chosen is None or greater(height, peak, slope*(left-x)):
            chosen, left, peak = j, x, height
    return None


def test(rows, order, kappa, D):
    if kappa < 0 or D < 1:
        raise ValueError("require kappa >= 0 and D >= 1")
    return (sweep(rows, order, kappa, D, 1)
            or sweep(rows, reversed(order), kappa, D, -1))


def evaluate(rows, D, bits):
    if not rows or D < 1 or type(bits) is not int or not 1 <= bits <= 1024:
        raise ValueError("require a nonempty list, D >= 1 and 1 to 1024 bits")
    order = sorted(range(len(rows)), key=lambda i: rows[i][0])
    # In a finite list a slope strictly below one exists iff, for
    # nonzero horizontal distances, the inequalities at one are strict.
    # For the CLI we resolve the closed test at each dyadic value.
    ans = dict(rows=len(rows), degree=sum(r[2] for r in rows),
               D=str(D), bits=bits, index_base=0)
    edge = test(rows, order, F(1), D)
    if edge is not None:
        ans.update(status="fails_at_one", counterexample=edge)
        return ans
    pair = test(rows, order, F(0), D)
    if pair is None:
        ans.update(status="passes", lower="0", upper="0")
        return ans
    scale = 1 << bits
    a, b = 0, scale
    while b-a > 1:
        m = (a+b)//2
        fail = test(rows, order, F(m, scale), D)
        if fail is None:
            b = m
        else:
            a, pair = m, fail
    ans.update(status="passes" if b < scale else "unresolved_at_one",
               lower=str(F(a, scale)), upper=str(F(b, scale)),
               counterexample_at_lower=pair)
    return ans


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    parser.add_argument("--D", default="1", help="allowed height ratio, at least one")
    parser.add_argument("--bits", type=int, default=24)
    opts = parser.parse_args()
    try:
        data = json.loads(opts.file.read_text(encoding="utf-8"),
                          object_pairs_hook=reject_duplicates)
        result = evaluate(read(data), number(opts.D), opts.bits)
        encoded = json.dumps(result, sort_keys=True)
    except (ValueError, ZeroDivisionError, OSError) as exc:
        parser.error(str(exc))
    print(encoded)


if __name__ == "__main__":
    main()
