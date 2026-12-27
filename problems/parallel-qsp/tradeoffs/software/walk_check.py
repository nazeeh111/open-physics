"""Verify exact real projector gates by integer autocorrelation."""
from fractions import Fraction as Q
import argparse
import check
from check import insist


def ray(pair):
    insist(isinstance(pair, list) and len(pair) == 2 and
           all(type(x) is int for x in pair) and any(pair), "nonzero integer ray required")
    return tuple(pair)


def probability(code, limit):
    """Return exact cosine coefficients of the successful output probability."""
    x, y = ray(code["start"])
    denom = x*x+y*y
    v = [(x, y)]
    insist(len(code["rays"]) <= limit, "walk degree exceeded")
    for xy in code["rays"]:
        a, b = ray(xy)
        delta = a*a+b*b
        # (I − uuᵀ/delta) + z uuᵀ/delta
        new = [(0, 0) for _ in range(len(v)+1)]
        for j, (x, y) in enumerate(v):
            u = a*x+b*y
            r, s = new[j]
            new[j] = (r+delta*x-a*u, s+delta*y-b*u)
            new[j+1] = (a*u, b*u)
        denom *= delta*delta
        v = new
    insist(sum(x*x+y*y for x, y in v) == denom, "projector normalization")
    return [Q((2 if j else 1)*sum(v[i][0]*v[i+j][0] for i in range(len(v)-j)), denom)
            for j in range(len(v))]


def compare(p, code, limit):
    from math import comb
    actual = probability(code, limit)
    insist(len(p) <= limit+1, "target effect degree")
    err = actual+[Q(0)]*(limit+1-len(actual))
    # cos(theta)^m = 2^{-m} sum_j binom(m,j) cos((m-2j) theta).
    for m, c in enumerate(p):
        for j in range(m+1):
            err[abs(m-2*j)] -= Q(c*comb(m, j), 1 << m)
    return sum(map(abs, err))


def verify(inp, cert, walk):
    k, q, _ = check.target(inp)
    report = check.verify(inp, cert)
    queue = list(reversed(walk["gates"]))
    depth = 0
    largest = Q(0)
    def use(p):
        nonlocal depth, largest
        insist(queue, "missing circuit")
        g = queue.pop()
        e = compare(p, g, 2*q)
        largest = max(largest, e)
        depth = max(depth, len(g["rays"]))
        return e

    def coin(n):
        return [x/2 for x in check.target(dict(k=1, q=q, basis="chebyshev",
                   coefficients=[1]+[0]*(n-1)+[1]))[2]]

    err = Q(0)
    if cert["kind"] == "product":
        for f in cert["compiled"]["factors"]:
            p, r = check.polynomial(f["real"], q), check.polynomial(f["imag"], q)
            err += use(check.plus(check.multiply(p, p), check.multiply(r, r)))
        err = report["rounding"] + report["implemented"]*err
    elif cert["kind"] == "effects":
        for row in cert["rows"]:
            local = row["local"]
            b, eps = Q(1), Q(0)
            if local is not None:
                b = check.rational(local["bound"])
                p = [c/(2*b) for c in check.polynomial(local["polynomial"], 2*q)]
                p[0] += Q(1, 2)
                eps += use(p)
            if row["odd"]:
                eps += use(coin(q))
            if row["trials"]:
                eps += row["trials"]*use(coin(row.get("step", 2*q)))
            err += 2*eps*b*max(abs(check.rational(x)) for x in row["table"])
    else:
        raise ValueError("only product and effects circuits are supported")
    insist(not queue, "unused circuit")
    return dict(depth=depth, local_error=largest, circuit_bias=err,
                total_bias=report["bias"]+err)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input")
    ap.add_argument("certificate")
    ap.add_argument("program")
    ap.add_argument("--max-circuit-bias", type=Q, default=Q(1, 1000))
    opt = ap.parse_args()
    result = verify(*map(check.load, (opt.input, opt.certificate, opt.program)))
    insist(result["circuit_bias"] <= opt.max_circuit_bias, "circuit bias above budget")
    print(check.summary(result))
