"""Four-spin heat-bath calculations and finite calibration checks.

Run ./run experiments/compass.py from the project root.
Only --record changes the stored result. Cost and attempt units are J = 1
and one independent rate-one clock per qubit and Pauli axis.
"""
from __future__ import annotations
import argparse
from fractions import Fraction as F
from functools import reduce
import hashlib
from itertools import combinations, product
import json
import math
from pathlib import Path

import numpy as np
from scipy.linalg import eigh, eigvalsh, expm
from scipy.optimize import brentq
from scipy.special import expit

HERE = Path(__file__).resolve()
ROOT = HERE.parents[1]
TOL = 5e-10
I = np.eye(2)
X, Y, Z = np.array([[0., 1.], [1., 0.]]), np.array([[0., -1j], [1j, 0.]]), np.diag([1., -1.])
ID = np.eye(16)


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def tensor(*factors):
    return reduce(np.kron, factors)


def adj(a):
    return a.conj().T


def norm(a):
    return float(np.linalg.norm(a, ord=2))


def trace(a):
    return float(np.trace(a).real)


SIGMA = np.array([[tensor(*[p if j == k else I for j in range(4)])
                  for p in (X, Y, Z)] for k in range(4)])
LOCAL = SIGMA.reshape(12, 16, 16)
MATCH = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
ROTX, ROTZ = (tensor(p, p, p, p) for p in (X, Z))
PARITY = [(ID + x * ROTX) @ (ID + z * ROTZ) / 4 for x, z in product((1, -1), repeat=2)]


def exchange(x=0.):
    """Weaken the 12 exchange bond by x, keeping all other widths at 1/3."""
    h = np.zeros_like(ID)
    for i, j in combinations(range(4), 2):
        triplet = (3 * ID + sum(SIGMA[i, k] @ SIGMA[j, k] for k in range(3))).real / 4
        h += (1/3 - (x if (i, j) == (0, 1) else 0.)) * triplet
    return h - ID


def compass(n, factors=None):
    axes = (0, 2) if n == 2 else (0, 1, 2)
    factors = np.ones((n, 2)) if factors is None else np.asarray(factors)
    return -sum(factors[k, side] * (SIGMA[i, a] @ SIGMA[j, a]).real
                for k, a in enumerate(axes) for side, (i, j) in enumerate(MATCH[k])) / (2 * n)


def spectrum(h):
    """Combine only numerically coincident levels and require separated clusters."""
    e, v = eigh(h)
    blocks = np.split(np.arange(len(e)), np.flatnonzero(np.diff(e) > 1e-9) + 1)
    result = [(float(e[b].mean()), v[:, b]) for b in blocks]
    for energy, u in result:
        check(norm(h @ u - energy * u) < 1e-12, "unresolved energy levels")
    gaps = sorted(x - y for x, _ in result for y, _ in result)
    check(all(t < 1e-12 or t > 1e-8 for t in np.diff(gaps)), "unresolved frequencies")
    return result


def protected_dimensions(h):
    """Kernel dimensions for d <= 0 and then the next positive increases."""
    levels = spectrum(h)
    effects = {}
    for ef, f in levels:
        for ei, i in levels:
            d = max(0., round(ef - ei, 11))
            effects.setdefault(d, np.zeros_like(h))
            for a in LOCAL:
                jump = f @ (adj(f) @ a @ i) @ adj(i)
                effects[d] += (adj(jump) @ jump).real
    loss = np.zeros_like(h)
    result = []
    for d, b in sorted(effects.items()):
        loss += b
        e = eigvalsh(loss)
        check(min(e) > -1e-11 and not np.any((e > 1e-11) & (e < 1e-9)), "ambiguous kernel")
        result.append([d, int(sum(e < 1e-11))])
        if result[-1][1] <= 1:
            break
    return result


def bell(v):
    check(v.shape == (16, 2) and norm(adj(v) @ v - I) < 1e-12, "encoding")
    psi = v.T.ravel() / math.sqrt(2)
    return np.outer(psi, psi.conj())


def state(matrix, initial):
    """Act on the material in each matrix block of the untouched reference."""
    rho = np.block([[(matrix @ initial[16*i:16*i+16, 16*j:16*j+16].ravel()).reshape(16, 16)
                     for j in range(2)] for i in range(2)])
    check(norm(rho - adj(rho)) < TOL and eigvalsh(rho)[0] >= -TOL, "output positivity")
    check(norm(rho.reshape(2, 16, 2, 16).trace(axis1=1, axis2=3) - I / 2) < TOL, "reference")
    return rho


def reduced(h, beta, split):
    """On an energy-diagonal input the two outgoing energies coincide at every jump."""
    levels = spectrum(h)
    projections = [u @ adj(u) for _, u in levels]
    sectors = []
    for p in projections:
        for q in PARITY if split else [ID]:
            check(norm(p @ q - q @ p) < 1e-12, "sector projection")
            w, v = eigh(p @ q)
            if w[-1] > .5:
                sectors.append(v[:, w > .5])
    check(sum(v.shape[1] for v in sectors) == 16, "sector coverage")
    dims = [u.shape[1] for _, u in levels]
    offsets = np.cumsum([0, *[d*d for d in dims]])
    cuts = [slice(s, t) for s, t in zip(offsets, offsets[1:])]
    generator = np.zeros((offsets[-1], offsets[-1]), complex)
    embedding = np.column_stack([np.kron(u, u) for _, u in levels])
    for i, (ei, u) in enumerate(levels):
        eye = np.eye(dims[i])
        for j, (ef, v) in enumerate(levels):
            rate = expit(-beta * (ef - ei))
            for a in LOCAL:
                b = adj(v) @ a @ u
                d = adj(b) @ b
                generator[cuts[j], cuts[i]] += rate * np.kron(b, b.conj())
                generator[cuts[i], cuts[i]] -= .5 * rate * (np.kron(d, eye) + np.kron(eye, d.T))
    check(norm(generator.imag) < 1e-12, "unexpected imaginary part")
    initial = bell(levels[0][1])
    return generator.real, embedding, initial, sectors


def full(h, beta):
    """Independent construction in the computational basis, including all coherences."""
    levels = [(e, u @ adj(u)) for e, u in spectrum(h)]
    loss = np.zeros_like(h)
    gain = np.zeros((256, 256))
    for a in LOCAL:
        pieces = {}
        for ef, f in levels:
            for ei, i in levels:
                key = round(ef - ei, 11)
                if key not in pieces:
                    pieces[key] = (ef - ei, np.zeros_like(a))
                pieces[key][1][:] += f @ a @ i
        check(norm(sum(p for _, p in pieces.values()) - a) < 1e-12, "frequency grouping")
        for d, p in pieces.values():
            if norm(p) < 1e-12:
                continue
            rate = expit(-beta * d)
            gain += rate * np.kron(p, p.conj()).real
            loss += rate * (adj(p) @ p).real
    return gain - .5 * (np.kron(loss, ID) + np.kron(ID, loss.T))


def channel(h, beta, t, omega):
    """Restore the physical Hamiltonian drift, needed for uncalibrated readout."""
    v = sum(np.exp(-1j * omega * t * e) * (u @ adj(u)) for e, u in spectrum(h))
    check(norm(v @ adj(v) - ID) < TOL, 'unitary drift')
    return np.kron(v, v.conj()) @ expm(t * full(h, beta))


def recovery(rho, sectors):
    """Certify a small primal-dual gap for the specified input and storage time."""
    effect = np.zeros_like(rho)
    dual = np.zeros((16, 16))
    for v in sectors:
        d = v.shape[1]
        w = np.kron(I, v)
        e, u = eigh(adj(w) @ rho @ w)
        top = u[:, e >= e[-1] - 2e-12]
        q = top @ adj(top)
        marginal = q[:d, :d] + q[d:, d:]
        a, b = eigh(marginal)
        check(a[0] > 1e-6, "singular recovery marginal")
        correction = np.kron(I, (b / np.sqrt(2 * a)) @ adj(b))
        effect += w @ correction @ q @ correction @ adj(w)
        dual += e[-1] * v @ adj(v)
    check(norm(effect[:16, :16] + effect[16:, 16:] - ID/2) < TOL, "nonphysical recovery")
    check(eigvalsh(effect)[0] >= -TOL and eigvalsh(np.kron(I, dual) - rho)[0] >= -TOL, "certificate")
    lower = trace(effect @ rho)
    upper = trace(dual) / 2
    check(abs(upper - lower) < TOL, "primal-dual gap")
    return lower, abs(upper - lower)


def scan(name, h):
    output, gaps, residuals = [], [], []
    for beta in (4, 8, 12, 16, 20, 24, 28):
        gen, w, initial, sectors = reduced(h, beta, name != "exchange")

        def score(t):
            rho = state(w @ expm(t * gen) @ w.T, initial)
            value, gap = recovery(rho, sectors)
            gaps.append(gap)
            return value

        if beta in (8, 16, 24):
            dense = full(h, beta)
            residuals.append(norm(dense @ w - w @ gen))
            direct = state(expm(40 * dense), initial)
            restricted = state(w @ expm(40 * gen) @ w.T, initial)
            residuals.append(norm(direct - restricted))
        values = [score(t) for t in (0., .1, 1., 5., 40.)]
        check(abs(values[0] - 1) < TOL and max(np.diff(values)) < TOL, "monotonicity")
        right = 1.
        while score(right) > .9:
            right *= 2
            check(right <= 2**15, "threshold bracket")
        t90 = brentq(lambda t: score(t) - .9, 0, right)
        check(abs(score(t90) - .9) < TOL, "time to threshold")
        output.append(dict(betaJ=beta, fidelity=values, t90=t90))
    check(max(residuals) < TOL, "reduction error")
    return dict(name=name, kernels=protected_dimensions(h), times=[0., .1, 1., 5., 40.],
                results=output, largest_primal_dual_gap=max(gaps), max_residual=max(residuals))


def ppt_bound(matrix):
    """Bound arbitrary preparation and readout by a partially transposed Choi test."""
    choi = matrix.reshape(16, 16, 16, 16).transpose(2, 0, 3, 1)
    check(norm(choi.trace(axis1=1, axis2=3) - ID) < TOL, "trace-preserving Choi")
    check(eigvalsh(choi.reshape(256, 256))[0] >= -TOL, "positive Choi")
    pt = choi.transpose(0, 3, 2, 1).reshape(256, 256)
    check(norm(pt - adj(pt)) < TOL, "partial transpose")
    e, v = eigh(pt)
    absolute = (v * np.abs(e)) @ adj(v)
    check(min(eigvalsh(absolute + sign * pt)[0] for sign in (-1, 1)) >= -TOL, "absolute value")
    reduced_ch = absolute.reshape(16, 16, 16, 16).trace(axis1=1, axis2=3)
    return float(eigvalsh(reduced_ch)[-1] / 2)


def calibrate(beta, eta, omega, t):
    a = eta / 6
    dy = math.pi / (omega * t)
    check(dy <= a + 1e-12, "adverse phase outside interval")
    hx, hy = exchange(a), exchange(a + dy)
    mixture = (channel(hx, beta, t, omega) + channel(hy, beta, t, omega)) / 2
    upper = ppt_bound(mixture)
    q = math.exp(-beta * (1/3 - 2*a))
    decay = 8 / (3 * (1 + q))
    p_out = 2*math.exp(-t*decay) + 12*q / decay
    exposure = (2 + 12*q*t) / decay
    b0 = min(expit(-beta * a), beta * dy / 4)
    b1 = q * min(1, beta * dy)
    analytic = .5 + math.sqrt(p_out) + 3 * (b0 * exposure + b1 * t)
    check(upper >= .5 - TOL, "roundoff in Choi upper bound")
    # Fix the nominal singlet input and projector. With calibration one may undo the drift.
    v = spectrum(exchange())[0][1]
    initial = bell(v)
    ground_test = initial + np.kron(I, ID - v @ adj(v)) / 4
    known = [trace(ground_test @ state(expm(t * full(h, beta)), initial)) for h in (hx, hy)]
    nominal = trace(ground_test @ state(mixture, initial))
    check(nominal <= upper + TOL, "mixture comparison")
    p = (1 + 2 * math.sqrt(1 - eta) / (2 - eta)) / 2
    rows = []
    for n in (2, 3):
        v = spectrum(compass(n))[0][1]
        initial = bell(v)
        effect = initial + np.kron(I, ID - v @ adj(v)) / 4
        g = (math.sqrt(1 + (n - 1) * (1 - eta)**2) - 1) / n
        lower = max(0., p * math.exp(-6 * t * math.exp(-beta * g)) - (1-p))**2
        factors = np.full((n, 2), 1-eta)
        factors[0] = 1.
        uneven = 1 - eta * np.array([[0., 1.], [.6, 0.], [.8, .2]])[:n]
        least = compass(n, factors)
        geometry = protected_dimensions(least)
        check(geometry[0] == [0., 2] and abs(geometry[-1][0] - g) < TOL and
              geometry[-1][1] == 0, "extremal gap")
        trials = []
        for settings in (factors, uneven):
            check(np.all((settings >= 1-eta) & (settings <= 1)), "settings outside budget")
            h = compass(n, settings)
            score = trace(effect @ state(channel(h, beta, t, omega), initial))
            check(score >= lower - TOL, "calibration lower bound")
            trials.append(dict(factors=settings.tolist(), score=score))
        corners = []
        for signs in product((1-eta, 1.), repeat=2*n):
            w = compass(n, np.array(signs).reshape(n, 2))
            levels = eigvalsh(w)
            check(abs(levels[1]-levels[0]) < TOL, "split compass doublet")
            corners.append(float(levels[2]-levels[0]))
        check(abs(min(corners)-g) < TOL, "worst gap over corners")
        rows.append(dict(n=n, gap=g, lower=lower, trials=trials, corners=len(corners)))
    return dict(betaJ=beta, omega=omega, time=t, eta=eta, compass=rows,
                adverse_x=[a, a+dy], exchange_analytic=analytic, exchange_ppt=upper,
                exchange_nominal_mixture=nominal, calibrated_projection=known)


def rational_point():
    """Outward inequalities at beta J = 48, omega = 1000 pi, t = 40, eta = 1/20."""
    def upper(z):
        # e^z exceeds every finite Taylor sum for z>0
        check(z > 0, "positive exponent")
        return 1 / sum(z**k / math.factorial(k) for k in range(81))

    eta = F(1, 20)
    q = upper(48 * (1-eta) / 3)
    rate = F(8, 3) / (1+q)
    p = 2 * upper(40*rate) + 12*q / rate
    root = F(1063, 10**6)
    check(p < root**2, "population")
    b0 = F(48, 4*40000)
    b1 = 4*b0*q
    ceiling = F(502, 1000)
    check(F(1, 2) + root + 3 * (b0 * (2+480*q)/rate + 40*b1) < ceiling,
          "exchange finite upper")
    p0 = F(999835, 10**6)
    check((2*p0-1)**2 * (2-eta)**2 < 4*(1-eta), "projection overlap")
    floors = []
    for n, g, target in ((2, F(18965, 10**5), F(947, 1000)),
                         (3, F(22493, 10**5), F(989, 1000))):
        check((1 + n*g)**2 < 1+(n-1)*(1-eta)**2, "compass gap")
        x = 240 * upper(48*g)
        a = p0 * (1 - x + x*x/2 - x**3/6) - (1-p0)
        check(a > 0 and a*a > target, "compass finite lower")
        floors.append(str(target))
    return dict(compass_floors=floors, exchange_ceiling=str(ceiling))


def signs():
    """All signed selections in the logical 3 by 3 representation."""
    b = np.array(list(product((-1, 0, 1), repeat=9))).reshape(-1, 3, 3)
    i, j = np.indices((3, 3))
    n = np.zeros_like(b)
    n[:, (i+j) % 3, (i-j) % 3] = b
    s = np.linalg.svd(n, compute_uv=False)
    k = np.abs(b).sum(axis=(1, 2))
    gamma = (math.sqrt(3)-1)/3
    eps = 1-4*gamma
    upper = 1 + k * gamma - eps * (k <= 2) + eps * ((k == 4) & (s[:, 1] < TOL))
    slack = upper - s[:, 0] - eps * s[:, 1:].sum(axis=1)
    check(slack.min() >= -TOL, "product mask")
    check(np.array_equal(abs(slack) < TOL, np.isin(k, [3, 4]) & (s[:, 1] < TOL)),
          "product equality cases")
    rectangle = (k == 4) & (s[:, 1] < TOL)
    check(np.all(np.sort(abs(b[rectangle]).sum(axis=1), axis=1) == [1, 1, 2]),
          "column collision")
    square = (np.abs(b[:, 2, :]).sum(axis=1) == 0) & (k <= 5)
    cost = np.minimum(2, abs(b).sum(axis=2)).sum(axis=1)
    margins = 1 + (math.sqrt(2)-1)/2 * cost - s[:, 0]
    check(margins[square].min() >= -TOL, "square mask")
    sharp = (k == 2) & (abs(b).sum(axis=1).max(axis=1) == 1) & (abs(b).sum(axis=2).max(axis=1) == 1)
    check(np.array_equal((abs(margins) < TOL)[square], sharp[square]), "square equality cases")
    return dict(masks=len(k), rectangles=int(sum(rectangle)), square=int(sum(square)))


def coincident():
    """An individual jump can be rank two even at the active threshold."""
    h = np.array([1., 1.]) / math.sqrt(2)
    l = np.array([1., -1.]) / math.sqrt(2)
    u = (tensor(h,h,h,h) + tensor(l,l,l,l)) / math.sqrt(2)
    v = (tensor(h,h,l,l) + tensor(l,l,h,h)) / math.sqrt(2)
    first = SIGMA[0, 0].real
    z = np.column_stack([u, v, first @ u, first @ v])
    hamiltonian = 4*ID + (z * np.arange(-4, 0)) @ z.T
    kernels = protected_dimensions(hamiltonian)
    check(kernels == [[0., 2], [1., 2], [2., 0]], "resonant kernel")
    levels = spectrum(hamiltonian)
    pieces = np.array([sum(f @ adj(f) @ a @ i @ adj(i) for ef, f in levels for ei, i in levels
                           if abs(ef - ei - 2) < TOL) @ z[:, :2] for a in SIGMA[:, 0]])
    basis = np.array([[1., 1., 1., 1.], [1., 1., -1., -1.],
                      [1., -1., 1., -1.], [1., -1., -1., 1.]]) / 2
    rotated = np.einsum("ab,bij->aij", basis, pieces)
    ranks = lambda a: np.linalg.matrix_rank(a, tol=TOL).tolist()
    check(ranks(pieces) == [2]*4 and ranks(rotated) == [1, 1, 0, 0], "rank reduction")
    return dict(kernels=kernels, site_ranks=ranks(pieces), mixed_ranks=ranks(rotated))


def compare(fresh, saved, label="record"):
    check(type(fresh) is type(saved), label + " data type changed")
    if isinstance(fresh, dict):
        check(fresh.keys() == saved.keys(), label + " key set changed")
        for key, value in fresh.items():
            compare(value, saved[key], label + "." + key)
    elif isinstance(fresh, list):
        check(len(fresh) == len(saved), label + " length changed")
        for i, (a, b) in enumerate(zip(fresh, saved)):
            compare(a, b, label + f"[{i}]")
    elif isinstance(fresh, float):
        check(math.isclose(fresh, saved, rel_tol=TOL, abs_tol=TOL), label + " value changed")
    else:
        check(fresh == saved, label + " value changed")


def main(record):
    digest = hashlib.sha256(HERE.read_bytes()).hexdigest()
    comparisons = []
    for name, h in (("exchange", exchange()), ("square", compass(2)), ("kitaev", compass(3))):
        row = scan(name, h)
        comparisons.append(row)
        print(name, "beta J = 16, t90 =", row["results"][3]["t90"], flush=True)
    data = dict(sources={HERE.name: digest}, tolerance=TOL, masks=signs(),
                resonance=coincident(), known=comparisons, rational=rational_point(),
                calibration=[calibrate(48., .05, 1000*math.pi, 40.),
                             calibrate(80., .25, 1., 24*math.pi)])
    check(hashlib.sha256(HERE.read_bytes()).hexdigest() == digest, "source changed during run")
    text = json.dumps(data, allow_nan=False, indent=2) + "\n"
    target = ROOT / "runs" / "compass.json"
    if record:
        temp = ROOT / "work" / "compass.new"
        temp.parent.mkdir(parents=True, exist_ok=True)
        temp.write_text(text)
        temp.replace(target)
    compare(json.loads(text), json.loads(target.read_text()))
    print("Recorded" if record else "Rechecked", "compass.json, script SHA-256", digest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    main(parser.parse_args().record)
