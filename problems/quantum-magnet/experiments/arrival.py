"""Check the marked first arrivals in the fault insertion argument on three spins.
Run ./run experiments/arrival.py to compare. Only --record replaces runs/arrival.json.
"""
import argparse
import hashlib
import json
import math
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import expm
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import expm_multiply
from scipy.special import gammainc


HERE = Path(__file__).resolve()
ROOT = HERE.parents[1]
TOL = 2e-11
NU, FIRST, LAST = .30, .23, .74  # cell [0,1], AB then A
WORDS = ((0, 1, 0), (1, 0, 0))
I = np.eye(2)
PAULI = dict(I=I, X=np.array([[0., 1.], [1., 0.]]),
             Y=np.array([[0, -1j], [1j, 0]]), Z=np.diag([1., -1.]))


def check(condition, reason):
    if not condition:
        raise AssertionError(reason)


def op(s):
    return np.kron(np.kron(PAULI[s[0]], PAULI[s[1]]), PAULI[s[2]])


def conjugate(u, a):
    g = np.kron(u, I)  # keep the reference R
    return g @ a @ g.conj().T


K = .79 * op("XIX") + .57 * op("IZZ") + .41 * op("ZYI") + .25 * op("IIX") + .31 * op("IXI")
U = expm(-.34j * op("YIZ")) @ expm(-.29j * op("IXX"))
BELL = np.outer([1., 0., 0., 1.], [1., 0., 0., 1.]) / 2
RHO = conjugate(U, np.kron(np.diag([1., 0., 0., 0.]), BELL))
BAD = conjugate(expm(-1j * K) @ U, np.eye(16) - np.kron(np.eye(4), BELL))


def failure(a):
    z = np.vdot(BAD, a)
    check(abs(z.imag) < TOL and -TOL < z.real < 1 + TOL, "invalid failure")
    return float(z.real)


def depolarize(a, site):
    """Direct partial trace on ABCR and insertion of I/2."""
    n, m = 2 ** site, 8 // 2 ** site
    reduced = a.reshape(n, 2, m, n, 2, m).trace(axis1=1, axis2=4)
    return np.einsum("ijkl,ab->iajkbl", reduced, I / 2).reshape(16, 16)


def direct(faults):
    """Integrate the master equation on 16 by 16 states with no arrival clock."""
    h = np.kron(K, I)

    def derivative(t, v):
        a = v.reshape(16, 16)
        reset = sum(depolarize(a, i) for i in range(3))
        return (-1j * (h @ a - a @ h) + NU * (reset - 3 * a)).ravel()

    a = RHO
    for length, sites in ((FIRST, (0, 1)), (LAST - FIRST, (0,)), (1 - LAST, ())):
        sol = solve_ivp(derivative, (0, length), a.ravel(), method="DOP853",
                        rtol=2e-13, atol=1e-15)
        check(sol.success, sol.message)
        a = sol.y[:, -1].reshape(16, 16)
        if faults:
            for i in sites:
                a = depolarize(a, i)
    return a


def blocks(a):
    """Four columns of row-vectorized sample operators indexed by the R entries."""
    return a.reshape(8, 2, 8, 2).transpose(0, 2, 1, 3).reshape(64, 4)


def physical(v):
    return v.reshape(8, 8, 2, 2).transpose(0, 2, 1, 3).reshape(16, 16)


def twirl(site):
    ps = [op("I" * site + p + "I" * (2 - site)) for p in PAULI]
    return sum(np.kron(p, p.conj()) for p in ps) / 4


RESET = [twirl(i) for i in range(3)]
L = -1j * (np.kron(K, np.eye(8)) - np.kron(np.eye(8), K.T)) + NU * (sum(RESET) - 3 * np.eye(64))
L0 = L - NU * (RESET[0] + RESET[1])  # two selected sites, three visits


def marked(x, allow_skips=False):
    """Unnormalized output for each word. Only the search time runs on this clock.

    Blind intervals of fixed length are executed on entry to the next stage.
    The four stages count 0, 1, 2, 3 marks. A wrong next site kills the path.
    The last stage allows any further gains until search time x expires.
    """
    before, middle, after = [expm((1 - x) * t * L) for t in (FIRST, LAST - FIRST, 1 - LAST)]
    v = np.zeros((256, 4), complex)
    v[:64] = before @ blocks(RHO)
    out = []
    for i, j, k in WORDS:
        g = np.kron(np.eye(4), L if allow_skips else L0)
        g[192:, 192:] = L
        g[64:128, :64] = NU * RESET[i]
        g[128:192, 64:128] = NU * middle @ RESET[j]
        g[192:, 128:192] = NU * RESET[k]
        final = expm_multiply(x * csr_matrix(g), v)[192:]
        out.append(physical(after @ final))
    return np.array(out)


def act(a, v):
    return (a @ v.reshape(64, -1)).reshape(v.shape)


def spectral(generator):
    """Batched exponentials for the quadrature only. Check this particular basis."""
    d, q = np.linalg.eig(generator)
    check(np.linalg.cond(q) < 100, "ill-conditioned quadrature basis")
    inv = np.linalg.inv(q)

    def evolve(times, v):
        return act(q, act(inv, v) * np.exp(d[:, None, None, None, None] * times))

    return evolve


def quadrature(x, n):
    """Ordered uniform times via three independent Gauss-Legendre rules on [0,1]."""
    nodes, weights = np.polynomial.legendre.leggauss(n)
    s, t, u = np.ix_(*([(nodes + 1) / 2] * 3))
    a, b, c = np.ix_(*([weights / 2] * 3))
    # Successive gaps take fractions s, t, u of what remains. Include density 3!.
    density = 6 * (1 - s) ** 2 * (1 - t) * a * b * c
    check(abs(density.sum() - 1) < TOL, "simplex mass")
    free, search = spectral(L), spectral(L0)
    start = free((1 - x) * FIRST, blocks(RHO)[:, :, None, None, None])
    first = search(x * s, start)
    out = []
    for i, j, k in WORDS:
        y = search(x * (1 - s) * t, act(RESET[i], first))
        y = free((1 - x) * (LAST - FIRST), act(RESET[j], y))
        y = search(x * (1 - s) * (1 - t) * u, y)
        y = free((1 - x) * (1 - LAST) + x * (1 - s) * (1 - t) * (1 - u), act(RESET[k], y))
        out.append(physical(np.einsum("abijk,ijk->ab", y, density)))
    return np.array(out)


def trace_norm(a):
    return float(np.linalg.norm(a, "nuc"))


def window(x, original):
    events = marked(x)
    event = events.sum(axis=0)
    # Three arrivals of rate 2 nu by search time x, with two allowed site words of eight.
    mass = float(gammainc(3, 2 * NU * x) / 4)
    check(max(abs(np.trace(a) / (mass / 2) - 1) for a in events) < TOL, "first-arrival mass")
    for a in events / (mass / 2):
        check(trace_norm(a - a.conj().T) < TOL and np.linalg.eigvalsh(a).min() > -TOL,
              "invalid marked state")
        check(trace_norm(a.reshape(8, 2, 8, 2).trace(axis1=0, axis2=2) - I / 2) < TOL,
              "reference changed")
    slack = float(np.linalg.eigvalsh(original - event).min())
    check(slack > -TOL, "marked output exceeds unmodified state")
    scaled = 6 * events / (NU * x) ** 3
    errors = [max(trace_norm(a - b) for a, b in zip(scaled, quadrature(x, n), strict=True))
              for n in (9, 11)]
    check(max(errors) < TOL, "first arrivals vs ordered quadrature")
    values = [failure(a) for a in scaled]
    f = sum(values) / 2
    check(abs(f - 3 * failure(event) / (NU * x) ** 3) < TOL, "permutation factor")
    check(abs(values[0] - values[1]) > .001, "word order is invisible")
    return dict(x=x, mass=mass, joint_failure=failure(event), conditional_failure=failure(event / mass),
                f=f, f_by_word=values, min_slack=slack, trace_error_orders_9_11=errors)


def extrapolate(n, target):
    """Barycentric interpolation at zero, using only strictly positive windows."""
    a = (3 / (2 * n)) ** 2
    nodes = (1 + a) / 2 + (1 - a) / 2 * np.cos(np.arange(n + 1) * np.pi / n)
    w = (-1.) ** np.arange(n + 1) / nodes
    w[[0, -1]] /= 2
    w /= w.sum()
    amp = float(np.abs(w).sum())
    check(abs(amp - math.cosh(2 * n * math.atanh(math.sqrt(a)))) < TOL, "Chebyshev weights")
    out = sum(c * 3 * marked(x).sum(axis=0) / (NU * x) ** 3 for c, x in zip(w, nodes, strict=True))
    return dict(degree=n, left=a, amplification=amp, estimate=failure(out),
                error=abs(failure(out) - failure(target)), trace_error=trace_norm(out - target))


def experiment():
    comm = float(np.linalg.norm(L @ L0 - L0 @ L, 2))
    check(comm > .1, "commuting generators")
    original, target = direct(False), direct(True)
    check(failure(original) < .5 < failure(target), "Bell test insensitive to faults")
    rows = [window(x, original) for x in (1., .5, .125)]
    wrong = marked(1., allow_skips=True).sum(axis=0)
    check(abs(np.trace(wrong) - NU ** 3 / 3) < TOL and np.trace(wrong).real > 1.5 * rows[0]["mass"],
          "skipping eligible marks should overcount")
    fits = [extrapolate(n, target) for n in (4, 8, 12)]
    check(fits[2]["trace_error"] < TOL < fits[1]["trace_error"] < fits[0]["trace_error"],
          "endpoint reconstruction")
    return dict(nu=NU, times=[FIRST, FIRST, LAST], words=["ABA", "BAA"], commutator_op=comm,
                undisturbed_failure=failure(original), direct_failure=failure(target), windows=rows,
                skips_at_one=dict(mass=float(np.trace(wrong).real), joint_failure=failure(wrong)),
                extrapolations=fits)


def compare(fresh, stored, path="data"):
    check(type(fresh) is type(stored), f"{path} type changed")
    if isinstance(fresh, dict):
        check(fresh.keys() == stored.keys(), f"{path} keys changed")
        for key in fresh:
            compare(fresh[key], stored[key], f"{path}.{key}")
    elif isinstance(fresh, list):
        check(len(fresh) == len(stored), f"{path} length changed")
        for i, (a, b) in enumerate(zip(fresh, stored, strict=True)):
            compare(a, b, f"{path}[{i}]")
    elif isinstance(fresh, float):
        check(math.isclose(fresh, stored, rel_tol=TOL, abs_tol=TOL), f"{path} changed")
    else:
        check(fresh == stored, f"{path} changed")


def main(record):
    digest = hashlib.sha256(HERE.read_bytes()).hexdigest()
    data = dict(sources={HERE.name: digest}, tolerance=TOL, **experiment())
    encoded = json.dumps(data, allow_nan=False, indent=2) + "\n"
    check(hashlib.sha256(HERE.read_bytes()).hexdigest() == digest, "script changed during run")
    target = ROOT / "runs" / "arrival.json"
    if record:
        scratch = ROOT / "work" / "arrival"
        scratch.mkdir(parents=True, exist_ok=True)
        path = scratch / "arrival.new"
        path.write_text(encoded)
        path.replace(target)
    compare(json.loads(encoded), json.loads(target.read_text()))
    print("Recorded" if record else "Rechecked", "arrival.json, script SHA-256", digest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    main(parser.parse_args().record)
