"""Finite matrix checks for the entropy, exchange and measurement arguments.

Run ./run experiments/entropy.py to recompute and compare with runs/entropy.json.
--record replaces that file only after the internal tests pass.
"""
import argparse
import hashlib
import json
import math
from functools import reduce
from pathlib import Path

import numpy as np
from numpy.linalg import eigh, eigvalsh, norm, svd
from scipy.integrate import quad
from scipy.linalg import eigvalsh as generalized_eigenvalues
from scipy.special import erfc, softmax

ROOT = Path(__file__).resolve().parents[1]
I = np.eye(2)
X = np.array([[0, 1], [1, 0]])
Y = np.array([[0, -1j], [1j, 0]])
Z = np.diag([1, -1])
BASIS = np.array([I, X, Y, Z]) / np.sqrt(2)
K = (.78*np.kron(X, X) + .47*np.kron(Z, I) - .51*np.kron(I, Y)
     + .29*np.kron(Z, Z) + .36*np.kron(Y, Z))


def tensor(*values):
    return reduce(np.kron, values)


def adj(a):
    return a.conj().swapaxes(-1, -2)


def spectral(a, f):
    d, u = eigh(a)
    return (u*f(d)) @ adj(u)


def power(a, z):
    return spectral(a, lambda t: t**z)


def gibbs(k):
    a = spectral(k, lambda t: np.exp(-t))
    return a / a.trace().real


def entropy(a):
    p = eigvalsh(a)
    assert p[0] > 0
    return -p @ np.log(p)


def relative(a, b):
    return -entropy(a) - np.trace(a @ spectral(b, np.log)).real


def state(n, weight):
    """A coherent state on n dimensions plus white noise of the given weight."""
    j = np.arange(n)
    psi = (1 + .4*np.cos(2*j))*np.exp(.31j*j**2)
    psi /= norm(psi)
    return (1-weight)*np.outer(psi, psi.conj()) + weight*np.eye(n)/n


def trace_first(a, d):
    n = len(a)//d
    return a.reshape(d, n, d, n).trace(axis1=0, axis2=2)


def quadrature(left, right, pieces, order):
    t, w = np.polynomial.legendre.leggauss(order)
    h = (right-left)/(2*pieces)
    for i in range(pieces):
        yield from zip(left+h*(1+2*i+t), h*w, strict=True)


def generate(a, jumps, drift):
    b = (adj(jumps) @ jumps).sum(axis=0)
    return ((jumps @ a @ adj(jumps)).sum(axis=0) - .5*(a @ b + b @ a)
            - 1j*(drift @ a - a @ drift))


def filtered(local):
    d, u = eigh(K)
    gaps = d[:, None] - d
    x = gaps.ravel()
    nodes, weights = np.array(list(quadrature(0, 12, 1, 48))).T
    r = np.concatenate((nodes, -nodes))
    w = np.tile(weights*np.exp(-nodes), 2)
    f = np.exp(-.5*(x - r[:, None])**2 - .25*x)
    # Exact integral of f_r(x)f_r(y) exp(-|r|), split at r=0.
    mid = .5*(x[:, None] + x)
    exact = (np.sqrt(np.pi)/2 * np.exp(.25 - .5*mid - .25*(x[:, None]-x)**2)
             * (np.exp(-mid)*erfc(.5-mid) + np.exp(mid)*erfc(.5+mid)))
    gram_error = np.max(abs(f.T @ (w[:, None]*f) - exact))
    raw = u @ (f.reshape(-1, 1, 4, 4)*(adj(u) @ local @ u)) @ adj(u)
    tau = gibbs(K)
    root = power(tau, .5)
    pairing = norm(raw[:48] @ root - root @ adj(raw[48:]))
    assert max(gram_error, pairing) < 1e-11
    # A unitary change of Kraus basis leaves only 16 rows to integrate.
    flat = (np.sqrt(w[:, None, None, None])*raw).reshape(-1, 16)
    _, values, vh = svd(flat, full_matrices=False)
    jumps = (values[:, None]*vh).reshape(-1, 4, 4)
    b = (adj(jumps) @ jumps).sum(axis=0)
    drift = u @ (.5j*np.tanh(gaps/4)*(adj(u) @ b @ u)) @ adj(u)
    assert norm(drift-adj(drift)) < 1e-12
    gain = (jumps @ tau @ adj(jumps)).sum(axis=0)
    gain_error = norm(gain - root @ b @ root)
    stationary = norm(generate(tau, jumps, drift))
    reversed_drift = norm(generate(tau, jumps, -drift))
    assert max(gain_error, stationary) < 1e-12 and reversed_drift > 1e-5
    return jumps, drift, dict(gram_error=gram_error, pairing_error=pairing,
                              gain_error=gain_error, stationary_error=stationary,
                              reversed_drift_residual=reversed_drift)


def resolved(local):
    # A noncommuting interaction with two doubly degenerate energies.
    k = .6*tensor(X, X) + .8*tensor(Z, I)
    p, m = (np.eye(4)+k)/2, (np.eye(4)-k)/2
    jumps = np.concatenate([part / np.sqrt(1+np.exp(gap)) for gap, part in
                            [(-2, m @ local @ p), (0, p @ local @ p + m @ local @ m),
                             (2, p @ local @ m)]])
    return k, jumps, np.zeros_like(k)


def production(k, jumps, drift):
    tau = gibbs(k)
    sigma = tensor(tau, I/2)
    rho = state(8, .15)
    ref = trace_first(rho, 4)
    target = tensor(tau, ref)
    j = tensor(jumps, I)
    dr = generate(rho, j, tensor(drift, I))
    ref_error = norm(trace_first(dr, 4))
    stationary = norm(generate(target, j, tensor(drift, I)))
    assert max(stationary, ref_error) < 1e-12
    assert norm(ref-I/2) > .01 and norm(rho @ sigma-sigma @ rho) > .01
    rate = -np.trace(dr @ (spectral(rho, np.log)-spectral(sigma, np.log))).real
    h = 1e-6
    centered = (relative(rho-h*dr, target) - relative(rho+h*dr, target))/(2*h)
    assert abs(rate-centered) < 2e-7
    p, u = eigh(rho)
    q, v = eigh(sigma)
    root_r, root_s = power(rho, .5), power(sigma, .5)
    overlap = adj(u) @ v
    first = second = 0.
    frequencies = (.27, -.83, 1.41)
    transformed = np.zeros((len(frequencies), *j.shape), complex)
    for y, weight in quadrature(-62, 62, 31, 18):
        a = u @ (overlap * p[:, None]/(p[:, None]+np.exp(y)*q)) @ adj(v)
        c = (j @ adj(a)-adj(a) @ j) @ root_r
        b = np.exp(y/2)*(j @ a-a @ j) @ root_s
        first += weight*norm(c)**2
        second += weight*norm(b)**2
        transformed += weight*np.exp(1j*y*np.array(frequencies))[:, None, None, None]*b

    d, basis = eigh(tensor(k, I))
    gaps = d[:, None]-d

    def defect(a, z, sign=1):
        gamma = basis @ (np.exp(sign*z*gaps)*(adj(basis) @ j @ basis)) @ adj(basis)
        az = power(a, z)
        return j @ az - az @ gamma

    pointwise, wrong_phase = [], []
    for t, direct in zip(frequencies, transformed, strict=True):
        rhs = np.pi/np.cosh(np.pi*t) * defect(rho, .5+1j*t) @ power(sigma, -1j*t)
        opposite = np.pi/np.cosh(np.pi*t) * defect(rho, .5-1j*t) @ power(sigma, 1j*t)
        pointwise.append(norm(direct-rhs))
        wrong_phase.append(norm(direct-opposite))
    fourier = sum(weight*np.pi/(2*np.cosh(np.pi*t)**2)*norm(defect(rho, .5+1j*t))**2
                  for t, weight in quadrature(-9, 9, 18, 24))
    # Reversing only the modular conjugation is detectable even at equilibrium.
    equilibrium = norm(defect(target, .5+.27j))
    reversed_sign = norm(defect(target, .5+.27j, -1))
    assert min(first, second, reversed_sign, *wrong_phase) > .01 and fourier <= rate
    assert max(abs(rate-first-second), abs(second-fourier), equilibrium, *pointwise) < 1e-10
    return dict(rate=rate, derivative_error=abs(rate-centered), reference_error=ref_error,
                stationarity_error=stationary, first_square=first, second_square=second,
                fourier=fourier, split_error=abs(rate-first-second),
                fourier_error=abs(fourier-second), transform_error=max(pointwise),
                reversed_phase_minimum=min(wrong_phase), equilibrium_defect=equilibrium,
                reversed_sign_defect=reversed_sign)


def binary_integrals(a, b):
    # Split at changes of inertia. With t=log u the reverse integrand has e^-t.
    crossings = np.log(generalized_eigenvalues(a, b))
    edges = sorted(set([0., *crossings]))

    def integrate(p, q, left, right, reverse):
        def integrand(t):
            h = np.maximum(0., eigvalsh(p - np.exp(t)*q)).sum()
            return h*np.exp(-t) if reverse else h
        # Repeated crossings can split by a few ulps. On such intervals
        # the midpoint rule has absolute error below width squared, since
        # both integrands in log coordinates are 1-Lipschitz.
        if right-left < 1e-10:
            return (right-left)*integrand(.5*(left+right))
        return quad(integrand, left, right, epsabs=2e-13, epsrel=2e-13)[0]

    forward = backward = 0.
    for left, right in zip(edges, edges[1:]):
        if left >= 0:
            forward += integrate(a, b, left, right, False)
        else:
            backward += integrate(b, a, -right, -left, True)
    error = abs(forward+backward-relative(a, b))
    assert error < 1e-10 and backward > 1e-5
    return forward, backward, error, crossings[-1]


def exchange(thermal):
    # Tensor order B (2 spins), exterior spin, reference, thermal copy of B.
    s = 1/8
    k = tensor(K, I) + .43*tensor(I, I, X) + .29*tensor(I, Z, Y) + .24*tensor(Z, I, X)
    rho = tensor(gibbs(k), gibbs(.37*Y)) if thermal else state(16, .0002)
    gamma = gibbs(K)
    q = tensor(rho, gamma)
    swap = np.eye(64).reshape(4, 4, 4, 64).transpose(2, 1, 0, 3).reshape(64, 64)
    p = swap @ q @ swap
    ks = tensor(k, I)
    expk = spectral(ks, lambda d: np.exp(s*d))
    expcopy = spectral(K, lambda d: np.exp(s*d))
    both = tensor(expk, expcopy)
    inv = np.linalg.inv(both)
    g = both @ swap @ inv @ swap
    rs, gs = power(rho, s), power(gamma, s)
    sites, defects = [], []
    for site in range(2):
        ops = [tensor(a, I) if site == 0 else tensor(I, a) for a in BASIS]
        sites.append(sum(tensor(a, I, I, a) for a in ops))
        f = np.zeros_like(q)
        for a in ops:
            op = tensor(a, I, I)
            single = op @ rs - rs @ expk @ op @ np.linalg.inv(expk)
            f += tensor(single, a @ gs)
        defects.append(f)
    assert norm(sites[1] @ sites[0]-swap) < 1e-12
    e = (sites[1] @ defects[0] + defects[1] @ both @ sites[0] @ inv) @ swap
    ps, qs = power(p, s), power(q, s)
    telescoping = norm(ps - qs @ g - e)
    ignored_boundary = norm(ps - qs - e)
    assert telescoping < 1e-9 and ignored_boundary > .01
    gn, en = norm(g, 2), norm(svd(e, compute_uv=False), 8)
    assert gn > 1.001 and (en < 1e-11 if thermal else en > .01)

    def reduce_original(a):
        r = trace_first(a, 4)
        return r.reshape(4, 4, 4, 4).transpose(1, 0, 3, 2).reshape(16, 16)

    a, b = reduce_original(p), reduce_original(q)
    assert max(norm(a-rho), norm(b-tensor(gamma, trace_first(rho, 4)))) < 1e-13
    forward, reverse, binary_error, limit = binary_integrals(a, b)
    assert limit <= np.log(4/eigvalsh(gamma)[0]) + 1e-10
    margins = []
    for t in np.linspace(0, .99*limit, 25):
        u = np.exp(t)
        vals, vecs = eigh(a-u*b)
        pos = vecs[:, vals > 0]
        test = pos @ adj(pos)
        lifted = swap @ tensor(test, np.eye(4)) @ swap
        pp, qq = (np.trace(lifted @ v).real for v in (p, q))
        h = np.maximum(vals, 0).sum()
        assert abs(h-(pp-u*qq)) < 1e-12 and qq <= 1/u+1e-12
        assert h <= min(1, 2*gn**2*u**(-2*s)+2*en**2)+1e-12
        mid = norm(svd(lifted @ qs, compute_uv=False), 8)
        assert mid <= qq**s+1e-11 and np.sqrt(pp) <= mid*gn+en+1e-11
        margins.append(qq**s*gn + en - np.sqrt(pp))
    return dict(telescoping_error=telescoping, omit_boundary_residual=ignored_boundary,
                G_norm=gn, E_norm=en, minimum_binary_slack=min(margins),
                conditional_entropy_cost=relative(a, b), forward=forward, reverse=reverse,
                integral_error=binary_error, log_cutoff=limit)


def measurement():
    # A four-spin ring. The two balanced sign words define centered scores.
    words = 1 - 2*((np.arange(16)[:, None] >> np.arange(3, -1, -1)) & 1)
    scores = np.stack([np.full(16, 1.6), words @ [1, 1, -1, -1],
                       words @ [1, -1, 1, -1]], axis=1)
    terms = []
    for i in range(4):
        for operators, weight in [([X], -.51), ([Y], .31), ([X, X], .37), ([Z], .2)]:
            factors = [I]*4
            for offset, op in enumerate(operators):
                factors[(i+offset) % 4] = op
            terms.append((weight*tensor(*factors), len(operators)))
    k = sum(term for term, _ in terms)
    xi = gibbs(k)
    rows = []
    for lam in (.001, .05, .25, 1.):
        b = softmax(lam*scores, axis=1)
        root = np.sqrt(b)
        qy = b[:, 1:].sum(axis=1)
        loss = .5*((root[:, None, :]-root[None, :, :])**2).sum(axis=2)
        assert np.max(abs(1-root @ root.T-loss)) < 1e-14
        budget = worst = 0.
        for term, m in terms:
            # 2 sinh^2(x/2) = cosh(x)-1, without subtractive cancellation.
            bound = (2**m-1)*2*np.sinh(lam*m/2)**2 * norm(term, 2)
            scaled = (-loss*term) / np.sqrt(np.outer(qy, qy))
            worst = max(worst, norm(scaled, 2)/bound)
            budget += bound
        assert 0. < worst < 1.
        outputs = [xi*np.outer(col, col) for col in root.T]
        t = np.array([out.trace().real for out in outputs])
        q = t[1:].sum()
        assert abs(q-np.diag(xi).real @ qy) < 1e-13
        after = sum(outputs)
        drift = np.trace((-loss*k) @ xi).real
        assert abs(drift-np.trace(k @ (after-xi)).real) < 1e-13
        avg = sum(prob*relative(out/prob, xi) for prob, out in zip(t, outputs, strict=True))
        h = -q*np.log(q)-(1-q)*np.log(1-q)+q*np.log(2)
        assert entropy(after) >= entropy(xi)-1e-12
        assert 0 < drift <= budget*q
        assert avg <= drift+h+1e-12
        rows.append(dict(lam=lam, q=q, smallest_qy=qy.min(), energy_cost=drift,
                         energy_over_lambda2_Nq=drift/(lam**2*4*q), operator_ratio=worst,
                         conditional_cost=avg, entropy_allowance=h))
    winners = scores.argmax(axis=1)
    hard = xi*(winners[:, None] == winners)
    hard_cost = np.trace(k @ (hard-xi)).real
    assert hard_cost > 100*rows[0]['energy_cost']
    # Two centered twelve-letter sign words differ by exchanging sites 1,2.
    # The final ten letters disagree with both targets. Flip only site 1.
    b = softmax([[4.8, -10., -10.], [4.8, -12., -8.]], axis=1)
    qy, qz = b[:, 1:].sum(axis=1)
    loss = .5*norm(np.sqrt(b[0])-np.sqrt(b[1]))**2
    ratio = loss/((np.cosh(1)-1)*np.sqrt(qy*qz))
    assert qy < 1e-6 and 0 < ratio < 1
    return dict(soft=rows, hard_energy_cost=hard_cost,
                rare_pair=dict(qy=qy, qz=qz, loss=loss, ratio=ratio))


def check(actual, saved, path=''):
    if isinstance(actual, dict):
        assert actual.keys() == saved.keys(), path
        for key, value in actual.items():
            check(value, saved[key], f'{path}/{key}')
    elif isinstance(actual, list):
        for i, (a, b) in enumerate(zip(actual, saved, strict=True)):
            check(a, b, f'{path}/{i}')
    elif isinstance(actual, str):
        assert actual == saved, (path, 'source changed')
    else:
        assert math.isclose(actual, saved, rel_tol=2e-9, abs_tol=1e-9), (path, actual, saved)


def main(record):
    if not __debug__:
        raise RuntimeError('These numerical tests need Python assertions enabled.')
    local = np.concatenate((tensor(BASIS, I), tensor(I, BASIS)))
    jumps, drift, pairing = filtered(local)
    source = Path(__file__)
    data = dict(sources={source.name: hashlib.sha256(source.read_bytes()).hexdigest()},
                pairing=pairing, filtered=production(K, jumps, drift),
                resolved=production(*resolved(local)), equilibrium_block=exchange(True),
                coherent_block=exchange(False), measurement=measurement())
    target = ROOT/'runs'/'entropy.json'
    if record:
        scratch = ROOT/'work'/'entropy-checks'
        scratch.mkdir(parents=True, exist_ok=True)
        tmp = scratch/'entropy.new'
        tmp.write_text(json.dumps(data, indent=2, allow_nan=False)+'\n')
        tmp.replace(target)
        print('Recorded finite entropy checks')
    else:
        check(data, json.loads(target.read_text()))
        print('Finite entropy checks agree with the stored data')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    main(parser.parse_args().record)
