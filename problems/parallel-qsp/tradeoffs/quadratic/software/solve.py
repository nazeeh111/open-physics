"""Certify an allocation and try three global changes at the stated tolerance.

Use solve.py INPUT PLAN, then check.py INPUT PLAN. The new file is created
exclusively. A failed proposal is discarded. The original input is always
included. A successful plan bounds its own cost and error only.
"""

import json
from argparse import ArgumentParser
from decimal import localcontext
from fractions import Fraction as Q
from functools import lru_cache
from math import cos, pi, sin
from pathlib import Path

import check


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), default=str) + "\n"


def write(path, value):
    text = encode(value)
    with Path(path).open("x", encoding="utf8") as f:
        f.write(text)


def portable(p, eta):
    """Try a dyadic proposal if a huge denominator cannot be printed.

    The caller has to certify this new polynomial from scratch. Do not
    weaken Python's integer conversion limit to print a proposal.
    """
    try:
        encode(p)
        return p
    except ValueError:
        scale = 1 << (2 * check.accuracy(eta) + 30)
        candidate = tuple(Q(round(c * scale), scale) for c in p)
        encode(candidate)
        return candidate


def seeds(p, offset):
    # Lower Newton polygon of (index,-log coefficient size), up to one bit.
    hull = []
    for j, x in enumerate(p):
        if not x:
            continue
        b = x.denominator.bit_length() - abs(x.numerator).bit_length()
        while len(hull) >= 2:
            i, y = hull[-2]
            k, z = hull[-1]
            if (b - z) * (k - i) > (z - y) * (j - k):
                break
            hull.pop()
        hull.append((j, b))
    if hull[0][0]:
        raise ValueError("zero constant")
    for (i, y), (k, z) in zip(hull, hull[1:]):
        radius = 2 ** ((z - y) / (k - i))
        for j in range(k - i):
            t = 2 * pi * (j + offset) / (k - i)
            yield Q(cos(t) * radius), Q(sin(t) * radius)


def iterate(p, eta, offset):
    """Simultaneous Aberth corrections in integer fixed point."""
    bits = max(288, 2 * check.accuracy(eta) + 140)
    one = 1 << bits

    def fixed(x):
        return round(x * one)

    def mul(z, w):
        a, b = z
        c, d = w
        return (a * c - b * d) >> bits, (a * d + b * c) >> bits

    def inv(z):
        a, b = z
        r = a * a + b * b
        return (a << (2 * bits)) // r, ((-b) << (2 * bits)) // r

    def sub(z, w):
        return z[0] - w[0], z[1] - w[1]

    def add(z, w):
        return z[0] + w[0], z[1] + w[1]

    coef = [fixed(c) for c in p]
    sites = [(fixed(x), fixed(y)) for x, y in seeds(p, offset)]
    for _ in range(bits + 64):
        worst = 0
        for i, z in enumerate(sites):
            f = (coef[-1], 0)
            g = (0, 0)
            for a in reversed(coef[:-1]):
                g = add(mul(g, z), f)
                f = add(mul(f, z), (a, 0))
            if f == (0, 0):
                continue
            w = (0, 0)
            for j, t in enumerate(sites):
                if i != j:
                    w = add(w, inv(sub(z, t)))
            delta = mul(f, inv(sub(g, mul(f, w))))
            sites[i] = sub(z, delta)
            worst = max(worst, abs(delta[0]), abs(delta[1]))
        if worst < 1 << (bits // 2 - 10):
            break
    else:
        raise ArithmeticError("iteration limit")
    digs = bits // 2 - 12
    r = Q(1, 1 << digs)
    return [
        [round(Q(x, one) / r) * r, round(Q(y, one) / r) * r, 2 * r]
        for x, y in sorted(sites)
        if y > 0
    ]


def disks(p, eta):
    for t in (0.38196601125, 0.1767):
        try:
            ans = iterate(p, eta, t)
            check.certified_roots(p, ans)
            return ans
        except (ValueError, ArithmeticError):
            pass
    raise ValueError("no certified nonreal root list")


@lru_cache(None)
def polynomial_tests(m):
    import support

    # Only the proposal uses approximate coefficients. No critical value or
    # global sign claim from the support calculation enters the checker.
    k = support.constants(m)
    out = []
    for outer in (True, False):
        with localcontext() as context:
            context.prec = 48
            v, _ = support.guess(m, outer, k)
        co = [Q(c) for c in v[:9]]
        if outer and m == 2:
            co[8] = Q(0)
        a, b = [1], [0, 1]
        q = [Q(0)] * 9
        for c in co:
            for i, val in enumerate(a):
                q[i] += c * val
            nxt = [0] + [2 * x for x in b]
            for j, x in enumerate(a):
                nxt[j] -= x
            a, b = b, nxt
        out.append(tuple(q))
    return out


def moved(p, eta, sign, weight):
    l, u = check.norm(p, check.accuracy(eta))
    margin = eta * (1 - Q(1, 1 << (check.accuracy(eta) // 2))) - (u - l) / l
    check.demand(margin > 0, "normalization cost")
    base = [x / u for x in p] + [Q(0)] * (9 - len(p))
    yield "lift", tuple([base[0] + margin] + base[1 : len(p)])
    for name, test in zip(("outer", "middle"), polynomial_tests(len(p) // 2 - 1)):
        q = [x * sign**j * (1 - weight) for j, x in enumerate(test)]
        q[0] += weight / 2
        q[8] += weight / 4
        high = check.norm(tuple(q), 76)[1]
        yield name, tuple(x + margin * v / max(1, high) for x, v in zip(base, q))


def negative_witness(p, roots):
    """Look for an exact obstruction near a given center before root finding."""
    for a, _ in dict.fromkeys(roots):
        for j in range(1, 112):
            for d in (-1, 1):
                x = a + Q(d, 1 << j)
                y = 0
                for c in p[::-1]:
                    y = y * x + c
                if y < 0:
                    return x
    return None


def complete(data, proof):
    s = check.assess(data, proof)
    proof["choice"] = min(range(3), key=lambda i: s[3][i][1])
    return proof, check.verify(data, proof)


def plans(data, both=False):
    roots, eta = check.instance(data)
    out = {"original": complete(data, dict(kind="exact", choice=0))}
    failed = {}
    if eta:
        m = len(roots) - 1
        # Use the side with more roots as the cluster, or try both signs.
        orientation = 1 if sum(x > 0 for x, y in roots) <= len(roots) // 2 else -1
        w = Q(64, 1 << max(0, ((1 // eta).bit_length() - 1) // m))
        w = min(Q(1, 2), w)
        for sign in [orientation, -orientation] if both else [orientation]:
            for name, p in moved(check.polynomial(roots), eta, sign, w):
                if name != "lift" and sign == -1:
                    name += "_reflected"
                if name in out or name in failed:
                    continue
                try:
                    p = portable(p, eta)
                    if name.startswith("outer"):
                        x = negative_witness(p, roots)
                        if x is not None:
                            raise ValueError(f"negative at x = {x}")
                    candidate = complete(
                        data,
                        dict(kind="changed", choice=0, response=list(p), disks=disks(p, eta)),
                    )
                    encode(candidate[0])
                    out[name] = candidate
                except (ValueError, ArithmeticError) as exc:
                    failed[name] = str(exc)
    return out, failed


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input")
    parser.add_argument("plan")
    parser.add_argument("--both", action="store_true", help="also try reflected perturbations")
    args = parser.parse_args()
    data = check.load(args.input)
    out, failed = plans(data, args.both)
    best = min(out, key=lambda name: out[name][1]["multiplier_upper"])
    write(args.plan, out[best][0])
    result = check.report(data, check.load(args.plan))
    print(json.dumps(dict(selected=best, discarded=failed, result=result), indent=2))


if __name__ == "__main__":
    main()
