"""Produce a one-qubit generalized-QSP program for polynomial probabilities.

This is optional. Floating point only proposes real rank-one projectors.
The emitted integer rays describe exact unitary gates, checked in walk_check.
"""
from pathlib import Path
import argparse
import math
from poly import Q, mul, add, scale, to_cheb, require, trim, T, read, save
import walk_check
import check


def outer(c, grid):
    """Outer Fejér–Riesz proposal from log Fourier coefficients, then Newton."""
    import numpy as np
    d = len(c)-1
    target = c.copy()
    target[1:] *= .5
    spectrum = np.zeros(grid//2+1)
    spectrum[:d+1] = target
    values = np.fft.irfft(spectrum)*grid
    require(values.min() > 0, "spectral floor lost")
    h = (np.fft.rfft(np.log(values)).real/grid)[:d+1]
    a = np.empty(d+1)
    a[0] = np.exp(h[0]/2)
    h *= np.arange(d+1)
    for j in range(1, d+1):
        a[j] = np.dot(h[1:j+1], a[:j][::-1])/j

    def error(x):
        return np.correlate(x, x, "full")[d:]-target
    for _ in range(34):
        e = error(a)
        if max(abs(e)) < 3e-16:
            break
        jac = np.zeros((d+1, d+1))
        for j in range(d+1):
            jac[j, j:] += a[:d+1-j]
            jac[j, :d+1-j] += a[j:]
        delta = np.linalg.solve(jac, e)
        for j in range(10):
            nxt = a-delta/(1 << j)
            if np.linalg.norm(error(nxt)) < np.linalg.norm(e):
                a = nxt
                break
        else:
            break
    return a


def ray(v):
    """Use the integer direction only. Overall length does not matter."""
    x, y = v
    s = max(abs(x), abs(y))
    require(s > 0, "empty ray")
    a, b = round(float(x/s)*2**50), round(float(y/s)*2**50)
    g = math.gcd(a, b)
    return [a//g, b//g]


def quadratic_program(p):
    """Small probabilities allow a direct high-precision Fejer factor.

    With beta=(sqrt p(1)-sqrt p(-1))/2 and sigma the half sum,
    p(x)=(beta+sigma x)^2+tau^2(1-x^2), tau^2=p(0)-beta^2.
    Only the proposal uses these rounded square roots.
    """
    from poly import sqrt_bounds
    def outer_pair(a):
        z = [Q(x) for x in a]
        left = sum(t*(-1)**i for i, t in enumerate(z))
        right = sum(z)
        u, v = (sqrt_bounds(t, 192)[0] for t in (left, right))
        beta, sigma = (v-u)/2, (v+u)/2
        tau = sqrt_bounds(max(Q(0), z[0]-beta*beta), 192)[0]
        return [(sigma-tau)/2, beta, (sigma+tau)/2]

    def direction(vector):
        size = max(map(abs, vector))
        require(size > 0, "zero signal direction")
        a, b = (round(c*(1 << 136)/size) for c in vector)
        g = math.gcd(a, b)
        return [a//g, b//g]
    v = list(zip(outer_pair(p), outer_pair(add([1], scale(p, -1)))))
    gates = []
    for _ in range(2):
        low, high = v[0], v[-1]
        extreme = high if max(map(abs, high)) >= max(map(abs, low)) else (-low[1], low[0])
        a, b = direction(extreme)
        denom = a*a+b*b
        gates.append([a, b])
        new = []
        for (x, y), (u, w) in zip(v, v[1:]):
            change = ((u-x)*a+(w-y)*b)/denom
            new.append((x+change*a, y+change*b))
        v = new
    return dict(start=direction(v[0]), rays=gates[::-1])


def synthesize(p, floor=2.0**-42, minimum_grid=4096):
    import numpy as np
    c = to_cheb(p)
    d = len(c)-1
    if d > 0 and c[0] == Q(1, 2) and abs(c[-1]) == Q(1, 2) and not any(c[1:-1]):
        return dict(start=[1, 0] if c[-1] > 0 else [0, 1], rays=[[1, -1]]*d)
    if d == 0 and c[0] in (0, 1):
        return dict(start=[int(c[0]), 1-int(c[0])], rays=[])
    if d == 2:
        return quadratic_program(p)
    u = np.array(list(map(float, c)), dtype=float)*(1-2*floor)
    u[0] += floor
    v = -u
    v[0] += 1
    grid = 1 << (max(minimum_grid, 128*d)-1).bit_length()
    coeff = np.stack((outer(u, grid), outer(v, grid)), axis=1)
    gates = []
    for _ in range(d):
        # Strip the highest delay. Exact paraunitarity makes the extreme
        # coefficient vectors orthogonal. Use the larger one for stability.
        if np.linalg.norm(coeff[-1]) > np.linalg.norm(coeff[0]):
            e = coeff[-1]
        else:
            e = np.array([-coeff[0, 1], coeff[0, 0]])
        g = ray(e)
        e = np.array(g, dtype=float)
        proj = np.outer(e, e)/np.dot(e, e)
        coeff = coeff[:-1]+np.diff(coeff, axis=0)@proj
        gates.append(g)
    return {"start": ray(coeff[0]), "rays": gates[::-1]}


def program(inp, cert):
    k, q, _ = check.target(inp)
    result = check.verify(inp, cert)
    if cert["kind"] == "product":
        polynomials = []
        for f in cert["compiled"]["factors"]:
            a, b = ([Q(x) for x in f[field]] for field in ("real", "imag"))
            polynomials.append(add(mul(a, a), mul(b, b)))
    elif cert["kind"] == "effects":
        polynomials = []
        for row in cert["rows"]:
            if row["local"] is not None:
                local = row["local"]
                g = scale([Q(x) for x in local["polynomial"]], 1/Q(local["bound"]))
                polynomials.append(scale(add([1], g), Q(1, 2)))
            if row["odd"]:
                polynomials.append(scale(add([1], T(q)), Q(1, 2)))
            if row["trials"]:
                polynomials.append(scale(add([1], T(row.get("step", 2*q))), Q(1, 2)))
    else:
        raise ValueError("expected product or effects certificate")
    gates = []
    for p in polynomials:
        g = synthesize(p)
        if walk_check.compare(p, g, 2*q) > Q(1, 10**10):
            candidate = synthesize(p, floor=2.0**-37, minimum_grid=32768)
            g = min((g, candidate), key=lambda x: walk_check.compare(p, x, 2*q))
        gates.append(g)
    return {"gates": gates}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input")
    ap.add_argument("certificate")
    ap.add_argument("output")
    args = ap.parse_args()
    require(Path(args.output).resolve() not in
            {Path(args.input).resolve(), Path(args.certificate).resolve()},
            "output must be distinct from both inputs")
    data, cert = read(args.input), read(args.certificate)
    gates = program(data, cert)
    bounds = walk_check.verify(data, cert, gates)
    require(bounds["circuit_bias"] < Q(1, 1000), "review spectral precision")
    save(args.output, gates)
    print(check.summary(walk_check.verify(data, cert, read(args.output))))
