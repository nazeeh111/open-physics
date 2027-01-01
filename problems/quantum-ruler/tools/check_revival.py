"""Independent checks of the magnetic-field paper, without package imports.

The Hamiltonian is diagonalized in a field-aligned product basis. For each
endpoint bound a pair of positive matrices is constructed, allowing direct
verification of the extremal populations. Floating point checks supplement
the proof and rational verifier. They do not provide the continuum claim.
"""
from fractions import Fraction as Q
from itertools import product
import json
from math import sqrt
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
SX = np.array([[0, 1], [1, 0]])
SY = np.array([[0, -1j], [1j, 0]])
SZ = np.diag([1, -1])
# Crystal x, y, z in the coordinate system Z=x, Y=y, X=-z.
XX, YY, ZZ = [np.kron(t, t) for t in (SZ, SY, -SX)]
FIELD = np.kron(SZ, np.eye(2))+np.kron(np.eye(2), SZ)
KB, MU = 1.380649e-23/1.602176634e-22, .057883817982


def need(test, msg):
    if not test:
        raise ArithmeticError(msg)


def state(js, g, t, b, mu=MU):
    h0 = (js[0]*XX+js[1]*YY+js[2]*ZZ)/4
    h = h0-(mu*g/2)*np.asarray(b)[..., None, None]*FIELD
    ev, vec = np.linalg.eigh(h)
    w = np.exp(-(ev-ev[..., :1])/(KB*t))
    return (vec*(w/w.sum(axis=-1, keepdims=True))[..., None, :])@vec.conj().swapaxes(-2, -1)


def pt(rho):
    return rho.reshape(-1, 2, 2, 2, 2).transpose(0, 1, 4, 3, 2).reshape(-1, 4, 4)


def gap(rho):
    return np.linalg.eigvalsh(pt(rho))[:, 0]


def couplings(fit, site):
    x, y = (.19, -.03) if (fit == "1") == (site == "A") else (-.03, .19)
    return (x, y, -.19), 1.64 if site == "A" else 1.71


def sweeps(record):
    checks = 0
    for entry in record["sweeps"]:
        t = float(entry["temperature_K"])
        for model in entry["fits"]:
            for sub in ("A", "B"):
                js, g = couplings(model["model"], sub)
                xs = np.arange(801)/100
                rho = state(js, g, t, xs)
                edge = model[sub]
                a, b = (-2, -1) if edge is None else [np.mean(list(map(float, edge[k])))
                                                        for k in ("enter_T", "leave_T")]
                eig = gap(rho)
                need(np.all(((xs >= a) & (xs <= b)) == (eig >= 0)), "grid PPT sign")
                checks += len(xs)
                if edge:
                    for key in ("enter_T", "leave_T"):
                        start, end = map(float, edge[key])
                        if start > 0:
                            # The printed bounds cover an interval of Bohr magnetons.
                            # Check both actual signs at the CODATA central value.
                            left, right = gap(state(js, g, t, [start, end]))
                            direction = 1 if key == "enter_T" else -1
                            need(left*direction < 0 < right*direction, "edge crossing")
                # The unresolved average over both *directions* loses
                # all pair entanglement at zero field.
                other = state(*couplings(model["model"], "B" if sub == "A" else "A"), t, 0)
                need(gap((rho[0]+other)/2)[0] > 0, "pooled zero field")
    print("PASS", checks, "thermal matrices and all entry and exit roots", flush=True)


def extremes():
    checks = 0
    for t0, limit in ((.4, 3.55), (1.2, 6.)):
        for sub in ("A", "B"):
            for signs in product((-1, 1), repeat=5):
                j0, _ = couplings("1", sub)
                js = [j+.005*s for j, s in zip(j0, signs)]
                t, g = t0+signs[3]*.01, 1.675+signs[4]*.04
                fields = np.unique(np.r_[np.linspace(0, limit, 101), 3.25, 3.4, 3.8, 4])
                fields = fields[fields <= limit]
                rows = state(js, g, t, fields)
                psi, phi = np.array([0, 1, 1, 0])/sqrt(2), np.array([1, 0, 0, 1])/sqrt(2)
                excess = (phi@rows@phi).real-.5
                need(np.max(np.abs(rows.imag)) < 1.e-10, "real state")
                if sub == "B":
                    need(excess.min() > (.065 if t0 == .4 else .0003), "persistent entanglement")
                else:
                    need((psi@rows[0]@psi).real-.5 > (.246 if t0 == .4 else .022), "low sign")
                    need(excess[-1] > (.048 if t0 == .4 else .017), "high sign")
                    if t0 > 1:
                        eig = gap(rows)
                        need(eig[(fields >= 3.25) & (fields <= 4)].min() > .000019, "broad stripe")
                        need(eig[(fields >= 3.4) & (fields <= 3.8)].min() > .000175, "inner stripe")
                checks += len(rows)
    print("PASS", checks, "matrices on corners of the two sensitivity boxes", flush=True)


def count(a, b, c, d, r):
    """Numerically minimize x+y by searching the smaller population y."""
    a, b = max(a, b), min(a, b)
    k = sqrt(c*d)
    z = r-k
    if z <= 0:
        return 0.
    # Starting with the proportional split, move towards equal x and y.
    lo = z*sqrt(b/a)
    hi = min(b, z)
    for _ in range(60):
        mid = (lo+hi)/2
        if (a-z*z/mid)*(b-mid) >= c*d:
            lo = mid
        else:
            hi = mid
    x, y = z*z/lo, lo
    # These are physical residual matrices when the caps are exact
    # probabilities. With slack they belong to the enlarged problem.
    residual = [[a-x, k], [k, b-y]]
    need(np.linalg.eigvalsh(residual)[0] >= -1e-12, "residual population")
    return x+y


def counts(record):
    for row in record["endpoints"]:
        data = row["input"]
        total = -1.
        for i, where in enumerate(("start", "end")):
            t = float(data["temperature_K"])
            b = float(data["field_T"][i])
            fit = row["model"]
            js, g = couplings(fit, "A" if fit == "1" else "B")
            p = np.array(list(map(float, data[where]["diagonal_caps"])))
            r = float(data[where]["real_coherence_lower"])
            error = float(row["trial_error"])
            ix = [1, 2, 0, 3] if i == 0 else [0, 3, 1, 2]
            for mu in (.0578838178, MU, .0578838182):
                rho = state(js, g, t, b, mu).real
                slack = p-np.minimum(1., rho.diagonal()+error)
                extra = rho[ix[0], ix[1]]-error-r
                need(slack.min() >= -3e-14 and slack.max() < 1e-7, "population cap")
                need(-3e-14 <= extra < 1.e-8, "coherence floor")
            weight = count(*p[ix], r)
            total += weight
            need(abs(float(row[where]["fraction_lower"])-weight) < 2e-10, "endpoint weight")
        need(abs(max(0., total)-float(row["lower"])) < 3e-10, "matching")
    print("PASS", len(record["endpoints"]), "matched-bond designs", flush=True)


def completions():
    data, out = [json.loads((ROOT/d/"axis.json").read_text()) for d in ("examples", "reports")]
    m, n = map(float, [data["eigenvalue_floor"], data["negativity_cap"]])
    a = sum(float(x)*p for p, x in zip((SX, SY, SZ), data["remote"]))
    c = sum(float(x)*p for p, x in zip((SX, SY, SZ), data["correlations"]))
    b = float(data["measured"])
    p, q = [((1+j*b)*np.eye(2)+a+j*c)/4 for j in (1, -1)]
    w = out["after_adding_cap_times_identity"]

    def vec(v):
        return np.array([float(Q(r))+1j*float(Q(i)) for r, i in v])

    u, v = vec(w["u"]), vec(w["v"])
    x = (p-m*np.eye(2))@np.outer(u, v.conj())@(q-m*np.eye(2))/sqrt(float(Q(w["normalizer_squared"])))
    r = np.block([[p, x], [x.T.conj(), q]])
    need(abs(np.linalg.eigvalsh(r)[0]-m) < 1.e-12 and gap(r)[0] < -n, "rank-one completion")
    # A bypass with constant spectrum and opposite endpoint signs.
    t = np.linspace(0, np.pi, 101)
    u = np.cos(t[:, None, None]/2)*np.eye(2)-1j*np.sin(t[:, None, None]/2)*SX
    v = np.stack([np.kron(np.eye(2), item) for item in u])
    phi, psi = [np.outer(s, s)/2 for s in ([1, 0, 0, 1], [0, 1, 1, 0])]
    r = v@(.05*np.eye(4)+.455*phi+.345*psi)@v.conj().transpose(0, 2, 1)
    signs = np.trace(r@YY, axis1=1, axis2=2).real
    need(signs[0] < 0 < signs[-1] and np.max(gap(r)) < -.0049, "bypass")
    print("PASS rank-one completion and symmetry-breaking bypass")


if __name__ == "__main__":
    source = json.loads((ROOT/"reports"/"atlas.json").read_text())["yb"]
    sweeps(source)
    extremes()
    counts(source)
    completions()
