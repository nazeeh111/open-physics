"""Generate weighted alternating candidates. The integer checker is the trust boundary."""
from decimal import Decimal as D, localcontext
from math import sin, pi, prod

TARGET = D("1e-59")


def initial(j, r, N):
    # Approximate the distribution of contacts. These floats are only seeds.
    a, b = 0., pi
    for _ in range(50):
        mid = (a+b)/2
        if mid+sin(mid) < pi*j/(r+.3):
            a = mid
        else:
            b = mid
    return D(str((2*r+1)*sin((a+b)/4)**2 * N/(N+1.5*r)))


def contacts(r, N):
    """Move interpolating contacts to stationary points, one Newton step at a time."""
    t = [D(0)]+[initial(j, r, N) for j in range(1, r+1)]
    for _ in range(100):
        alpha = [1/((1-x/N)**N * prod(abs(x-y) for y in t if y != x)) for x in t]
        out = [D(0)]
        for i, x in enumerate(t[1:], 1):
            u = v = w = z = D(0)
            for j, y in enumerate(t):
                if i == j:
                    continue
                h = 1/(x-y)
                a = alpha[j]/alpha[i]
                u += h
                v += h*h
                w += a*h
                z += a*h*h
            gradient = u+w-N/(N-x)
            curvature = v+2*z+w*w+N/(N-x)**2
            step = gradient/curvature
            limit = (x-t[i-1])/3
            if i < r:
                limit = min(limit, (t[i+1]-x)/3)
            out.append(x+min(limit, max(-limit, step)))
        if max(abs(x-y) for x, y in zip(t, out)) < TARGET:
            return t, alpha
        t = out
    raise ArithmeticError("contact iteration did not converge")


def root(lo, hi, t, alpha):
    x = (lo+hi)/2
    for _ in range(240):
        value = slope = D(0)
        for y, a in zip(t, alpha):
            v = a/(x-y)
            value += v
            slope += v/(x-y)
        step = value/slope
        if abs(step) < TARGET:
            return x
        if value > 0:
            lo = x
        else:
            hi = x
        x = x+step if lo < x+step < hi else (lo+hi)/2
    raise ArithmeticError("interpolating root did not converge")


def weighted(n, r):
    N = n-r
    t, a = contacts(r, N)
    sites = [root(l, h, t, a) for l, h in zip(t, t[1:])]
    M = prod(sites)
    B = (((2*N)**r/M).ln()/N).exp()
    for _ in range(32):
        terms = [N+(N-x)*B for x in sites]
        f = B**n*M/prod(terms)
        diff = f.ln()/(N+sum(N/y for y in terms))
        if abs(diff) < TARGET:
            return t, sites, B
        B *= (-diff).exp()
    raise ArithmeticError("weighted threshold did not converge")


def inverse(n, r):
    s = n-r
    z = (-(D(72*n)/(10*r)).ln()/n).exp()
    for _ in range(32):
        u, v, t = z**r, z**s, z**n
        f = (r*(1-t)/(n*(1+u)))**r*(s*(1-t)/(n*(1+v)))**s/z**(r*s)
        slope = n*n*t/(1-t)+r*r*u/(1+u)+s*s*v/(1+v)+r*s
        step = f.ln()/slope
        if abs(step) < TARGET:
            return 1/z
        z *= step.exp()
    raise ArithmeticError("two-site threshold did not converge")


def generate(d, q, checkpoints=None):
    from check import GRID, BASE, require, certify, read
    import json
    require(2 <= d <= 128 and q >= 512 and d*q <= 2**42, "unsupported search")
    if checkpoints is not None:
        checkpoints.mkdir(parents=True, exist_ok=True)
    with localcontext() as ctx:
        ctx.prec = 82
        rows = []
        for r in range(1, d//2+1):
            path = None if checkpoints is None else checkpoints/f"d{d}q{q}r{r}.json"
            if path is not None and path.exists():
                row = read(path)
                certify(d, q, r, row)
            else:
                peaks, roots, B = weighted(d*q, r)
                Z = inverse(d*q, r)
                row = {"roots": [round(GRID*x) for x in roots],
                       "peaks": [round(GRID*x) for x in peaks[1:]],
                       "B": int(BASE*B), "Z": int(BASE*Z)}
                certify(d, q, r, row)
                if path is not None:
                    with path.open("x", encoding="utf-8") as handle:
                        json.dump(row, handle, sort_keys=True, separators=(",", ":"))
                        handle.write("\n")
                    require(read(path) == row, "checkpoint readback failed")
            rows.append(row)
    return {"version": "weighted-1", "d": d, "q": q, "rows": rows}


def main():
    import argparse
    import json
    from pathlib import Path
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int)
    parser.add_argument("q", type=int)
    parser.add_argument("output", type=Path)
    parser.add_argument("--checkpoints", type=Path, help="reuse verified per-count files")
    args = parser.parse_args()
    record = generate(args.d, args.q, args.checkpoints)
    with args.output.open("x", encoding="utf-8") as f:
        json.dump(record, f, sort_keys=True, separators=(",", ":"))
        f.write("\n")


if __name__ == "__main__":
    main()
