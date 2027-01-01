"""Independent finite-matrix and Fourier checks for the interval paper.

This module does not import the instrument. The numerical checks here do
not replace the exact inequalities or the continuum proof in the article.
"""
from fractions import Fraction as Q
import json
from math import ceil, exp, hypot, log, log1p, sqrt
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
X = np.array([[0, 1], [1, 0]], complex)
Y = np.array([[0, -1j], [1j, 0]])
Z = np.diag([1, -1]).astype(complex)
I = np.eye(2)


def check(test, tag):
    if not test:
        raise ArithmeticError(tag)


def local(axis, i, n):
    a = np.array([[1.]])
    for j in range(n):
        a = np.kron(a, axis if i == j else I)
    return a


def majoranas(n):
    out = []
    p = np.eye(2**n)
    for j in range(n):
        out.extend([p@local(x, j, n) for x in (X, Y)])
        p = p@local(Z, j, n)
    return out


def exact_spin():
    # An open chain checks the signs without using Wick contractions.
    n, lam = 6, .655
    h = sum(-local(Z, i, n)/2 for i in range(n))
    h -= sum(lam*local(X, i, n)@local(X, i+1, n)/2 for i in range(n-1))
    c = majoranas(n)
    k = np.eye(n)-lam*np.eye(n, k=-1)
    u, eps, vh = np.linalg.svd(k)
    values, vectors = np.linalg.eigh(h)
    for t in (.12, .41, 1.6):
        v = np.exp((values[0]-values)/t)
        rho = (vectors*(v/v.sum()))@vectors.conj().T
        g = (u*np.tanh(eps/(2*t)))@vh
        for i in range(n):
            for j in range(n):
                expect = 1j*np.trace(rho@c[2*j+1]@c[2*i])
                check(abs(expect-g[i, j]) < 2e-13, "sign or factor in the Majorana matrix")
                if i <= j:
                    continue
                for a in (X, Y, Z):
                    v = np.trace(rho@local(a, j, n)@local(a, i, n))
                    if a is X:
                        expected = np.linalg.det(-g[j+1:i+1, j:i])
                    elif a is Y:
                        expected = np.linalg.det(-g[j:i, j+1:i+1])
                    else:
                        expected = g[i, i]*g[j, j]-g[i, j]*g[j, i]
                    check(abs(v-expected) < 2e-13, "pair determinant")
    print("PASS spin basis, 108 Majorana signs and 135 pair observables", flush=True)


def pinching():
    # Non-pure initial states. Pauli products are spin operators on the
    # ordinary tensor product, including Jordan-Wigner strings.
    n = 4
    c = majoranas(n)
    rng = np.random.default_rng(7726)
    for p in (.12, .25, .38):
        a = rng.normal(size=(2**n, 2**n))+1j*rng.normal(size=(2**n, 2**n))
        rho = a@a.conj().T
        rho /= rho.trace()
        f = 1-2*p

        def transform(x, j):
            for g in c[2*j:2*j+2]:
                x = (1-p)*x+p*(g@x@g)
            return x

        def dephase(x, j):
            z = local(Z, j, n)
            q = (x+z@x@z)/2
            return 2*p*p*q+2*p*(1-p)*c[2*j]@q@c[2*j]

        b = rho.copy()
        for j in reversed(range(1, n)):
            before = b
            b = transform(b, j)
            error = b-f*before-dephase(before, j)
            check(np.max(abs(error)) < 2e-14, "exact channel identity")
            check(np.linalg.eigvalsh(b-(f+p*p)*before)[0] > -1e-13, "reserve")
        output = transform(b, 0)
        block = sum(local(a, 0, n)@b@local(a, 0, n) for a in (I, X, Y, Z))
        d = (local(X, 0, n)@b@local(X, 0, n)+local(Y, 0, n)@b@local(Y, 0, n))/2
        check(np.max(abs(output-f*b-p*p*block-2*p*f*d)) < 2e-14, "endpoint reserve")
        check(np.linalg.eigvalsh(block-b)[0] > -1e-13, "identity term dominates")
        for mask in range(1 << (2*n)):
            order = bin(mask).count("1")
            if order % 2:
                continue
            op = np.eye(2**n)
            for j, v in enumerate(c):
                if mask >> j & 1:
                    op = op@v
            check(abs(np.trace((output-f**order*rho)@op)) < 2e-13, "even monomial")
    print("PASS 384 even monomials, cut channels and residual domination", flush=True)


def correl(l, beta, r=6):
    k = 2*np.pi*(np.arange(16384)+.5)/16384
    z = np.exp(1j*k)
    s = 1-l*z
    v = np.abs(s)
    m = s/v*(1 if beta is None else np.tanh(beta*v/2))
    u = np.fft.fft(m)/len(m)
    g = {j: float((u[j]*np.exp(-1j*j*np.pi/len(m))).real) for j in range(-r, r+1)}
    loss = 0. if beta is None else np.mean(2*v/(1+np.exp(beta*v)))
    return g, float(loss)


def audit_rows(record):
    """Check the whole pinned grid before using the floating cross-check."""
    src = json.loads((ROOT/"quantum_ruler"/"data"/"ising.json").read_text())
    check(record["inputs"] == src, "input drift")
    check([(r["field_T"], r["Gamma_K"], r["printed_ratio"]) for r in src["fits"][1:]] ==
          [("6.5", "13.24", "0.806"), ("8", "16.3", "0.655")], "unexpected fields")
    grid = [Q(t) for t in src["temperatures_K"]]
    check(len(grid) == len(set(grid)) == 23, "temperature grid")
    todo = {(row["field_T"], t): row for row in src["fits"][1:] for t in grid}
    for row in record["model_results"]:
        key = row["field_T"], Q(row["temperature_K"])
        check(key in todo, "duplicate or unexpected row")
        fit = todo.pop(key)
        a = Q(fit["Gamma_K"])
        check(Q(row["field_K"]) == a, "wrong field energy")
        check(list(map(Q, row["ratio"])) == sorted((Q(fit["printed_ratio"]), Q("10.7")/a)),
              "wrong ratio box")
        check(row["material"] == "CoNb2O6" and row["interval_sites"] == 100000, "wrong target")
        weight = float(row["genuine_weight_lower"])
        upper = row["biseparable_from"]
        check(0 <= weight <= 1 and (weight == 0 or not upper or upper > 100000), "incompatible bounds")
        check(row["status"] == ("genuinely entangled" if weight else
                                "biseparable" if upper and upper <= 100000 else "open"), "status")
        signs = row["pair_test"]
        margins = signs["margins"]
        check(len(margins) == 3, "missing pair margin")
        for i, name in enumerate(("at_one", "at_two", "at_three")):
            sign = ("entangled" if any(float(l) > 0 for l, h in margins[i:]) else
                    "separable" if any(float(h) <= 0 for l, h in margins[:i+1]) else "open")
            check(signs[name] == sign, "wrong separation decision")
        check(signs["from_three"] == ("separable" if signs["at_three"] == "separable" else "open"),
              "distance extrapolation")
    check(not todo, "missing thermal rows")


def physical(record):
    audit_rows(record)
    n = 0
    exp = 0
    for row in record["model_results"]:
        t, a = float(Q(row["temperature_K"])), float(Q(row["field_K"]))
        l, h = map(lambda s: float(Q(s)), row["ratio"])
        for lam in np.linspace(l, h, 9):
            g, loss = correl(lam, a/t if t else None)
            lo, hi = map(float, row["score_deficit"])
            check(lo <= loss <= hi, "thermal integral")
            for r in range(1, len(row["pair_test"]["margins"])+1):
                vals = [np.linalg.det([[-g[sign*(1+i-j)] for j in range(r)]
                                       for i in range(r)]) for sign in (1, -1)]
                zz = g[0]**2-g[r]*g[-r]
                lower, upper = map(float, row["pair_test"]["margins"][r-1])
                check(lower <= vals[0]-vals[1]+zz-1 <= upper, "PPT margin")
                n += 1
            if t:
                lim = row["biseparable_from"]
                # Use stable expressions even where tanh has rounded to one.
                z = np.exp(-a*(1+lam)/t)
                c = sqrt((1-z)/(1+z))
                p = z/((1+z)*(1+c))
                check((lim-1)*log1p(p*p/c) >= log(c/(p*p)), "Gaussian upper")
                exp += 1
            if t and row["blocks_suffice"]:
                # Mix two infinite ground-state references to realize
                # exactly the thermal m before inserting the block cuts.
                u, _ = correl(lam, None)
                v, _ = correl(.68 if a > 15 else .83, None)
                mix = (u[0]-g[0])/(u[0]-v[0])
                check(-1e-12 <= mix <= 1+1e-12, "ground mixture")
                available = -(u[1]*(1-mix)+v[1]*mix)*(1-1/row["blocks_suffice"])
                check(available >= -g[1]-3e-15, "blocks can match both moments")
    print("PASS", n, "Fourier pair comparisons and", exp, "Gaussian size bounds", flush=True)


def boundary(l, h, size, rows, d):
    # Re-evaluate in binary64 using a Fourier grid and a different
    # orthogonal basis on the two ends of the finite section.
    g, _ = correl((l+h)/2, None, size)
    t = np.array([[g[i-j] for j in range(size)] for i in range(size)])
    eps = .5*(h-l)/(1-h*h)
    delta = sqrt(d)
    i = np.eye(size)
    left, right = [], []
    for k in range(2):
        v = i[k].copy()
        for _ in range(5):
            v = v-t@(t.T@v)
            v[size//2:] = 0
            for z in left:
                v -= z*(z@v)
            v /= np.linalg.norm(v)
        left.append(v)
        w = t.T@v
        right.append(w/np.linalg.norm(w))

    def leak(v, side):
        a = t@v if side else t.T@v
        return sqrt(max(0., v@v-a@a))+eps*np.linalg.norm(v)+delta*np.linalg.norm(v, 1)

    def price(j, r):
        a = float(Q(r["a"]))
        w = np.zeros_like(t)
        w[j:j+2, j:j+2] = [[a, 1], [-1, 1/a]]
        m = np.sum(w*t)-a-1/a-(eps+delta)*(hypot(1, a)+hypot(1, 1/a))
        if m <= 0:
            return 1.
        s = cost = 0.
        count = r["directions"]
        x, y = left[:count], right[:count]
        for k in (j, j+1):
            z = i[k]-sum((p[k]*p for p in x), np.zeros(size))
            s += np.linalg.norm(w[k])*leak(z, False)
        for u, p in enumerate(x):
            b = w.T@p
            z = b.copy()
            for v, q in enumerate(y):
                wt = b@q
                z -= wt*q
                if u == v:
                    cost += abs(wt)*(1+eps+delta*min(np.linalg.norm(p, 1), np.linalg.norm(q, 1)))-wt*(p@t@q)
                else:
                    s += abs(wt)*(leak(q, True) if u < v else leak(p, False))
            s += leak(z, True)
        # Independent bisection of the event inequality.
        a0, a1 = 0., 1.
        for _ in range(55):
            f = .5*(a0+a1)
            if f*m <= (1-f)*cost+sqrt(f*(1-f))*s:
                a0 = f
            else:
                a1 = f
        return a1

    for j, rec in enumerate(rows):
        check(abs(price(j, rec)-float(rec["upper"])) < 4e-7, "directional split at edge "+str(j))


def controls():
    for k in ("interval", "mode"):
        sheet = json.loads((ROOT/"reports"/(k+".json")).read_text())
        if k == "interval":
            d = 2*float(sheet["score_deficit_upper"])/(1-.655)
        else:
            d = float(sheet["defect_upper"])
            v = np.array(sheet["coefficients"], float)
            v /= np.linalg.norm(v)
            g, _ = correl(.655, None, 150)
            signal = sum(v[j]*g[12-j] for j in range(25))
            check(abs(1-signal-.5*float(sheet["row_error_upper"])**2) < 2e-15, "finite mode")
        proof = sheet["proof"]
        boundary(.655, .655, 32, proof["edge_bounds"], d)
        boundary_cost = 2*sum(float(row["upper"]) for row in proof["edge_bounds"])
        w = 1-boundary_cost-float(proof["tail_upper"])-75*float(proof["cost_per_interior_edge_upper"])
        check(abs(w-float(sheet["genuine_weight_lower"])) < 2e-14, "weight")
    print("PASS boundary projections, probe normalization and 100-site designs")


def main():
    exact_spin()
    pinching()
    physical(json.loads((ROOT/"reports"/"atlas.json").read_text())["ising"])
    controls()


if __name__ == "__main__":
    main()
