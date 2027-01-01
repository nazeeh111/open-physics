"""Reproducible probes of the determinant limits and product bounds.

These finite tests use NumPy. Only exact.py provides rational certificates.
"""
from itertools import combinations, product
import numpy as np

rng = np.random.default_rng(870031)
a, b = np.array([25127, 4873], float)/30000
ratio = b/a


def mat(d):
    z = rng.standard_normal((d, d)) + 1j*rng.standard_normal((d, d))
    return z @ z.conj().T / (2*d) + 0.25*np.eye(d)


def kron(items):
    ans = np.array([1.0])
    for item in items:
        ans = np.kron(ans, item)
    return ans


def compression(x, s):
    return x[np.ix_(s, s)]


def ld(x):
    return 2*np.log(np.diag(np.linalg.cholesky(x)).real).sum()


def delta(weights, x, reverse=False):
    """Compute log Delta by Cholesky in the specified order."""
    idx = np.argsort(weights if reverse else -weights, kind="stable")
    diag = np.diag(np.linalg.cholesky(compression(x, idx))).real
    return 2*weights[idx] @ np.log(diag)


def logmean(weights, x, p):
    # Use the inverse for negative p and singular values for stability.
    if p < 0:
        return -logmean(weights, np.linalg.inv(x), -p)
    z = np.linalg.cholesky(x) * (weights**(.5/p))[:, None]
    s = np.linalg.svd(z, compute_uv=False)
    return np.log(np.sum(s**(2*p)))/p


def test_limits():
    for _ in range(48):
        rho = np.array([.29, .25, .23, .23])
        x = mat(4)
        p, m = delta(rho, x), delta(rho, x, True)
        assert p > m and abs(m+delta(rho, np.linalg.inv(x))) < 2e-12
        rhs = sum((rho[k-1]-rho[k])*(ld(x[:k, :k])+ld(x[k:, k:])-ld(x))
                  for k in range(1, 4))
        assert abs(p-m-rhs) < 2e-12
        for sign, goal in [(1, p), (-1, m)]:
            e = [abs(logmean(rho, x, sign/t)-goal) for t in [16, 32, 64]]
            assert e[2] < e[1] < e[0] and e[-1] < .04


def apply(x, i, r, z):
    """Apply the local block action at the indicated binary position."""
    rows = np.arange(len(x))
    sel = (rows & (1 << i)) == 0
    lo, hi = rows[sel], rows[~sel]
    ix, iy = np.ix_(lo, lo), np.ix_(hi, hi)
    y = z*x
    average = (1-r)*(a*x[ix] + b*x[iy])
    y[ix], y[iy] = r*x[ix] + average, r*x[iy] + average
    return y


def restrict(x, s):
    return np.linalg.inv(compression(np.linalg.inv(x), s))


def gap(x, s, r, z):
    d = len(x)//2
    j = list(s) + [k+d for k in s]
    y = restrict(apply(x, d.bit_length()-1, r, z), j)
    out = b*ld(y) + (a-b)*ld(restrict(y, list(range(len(s)))))
    bound = b*ld(restrict(x, j)) + (a-b)*ld(restrict(x[:d, :d], s))
    return out-bound


def test_conditioning():
    tested = 0
    for r, _ in product([ratio, .30, .73, 1.0], range(12)):
        x = mat(8)
        for size in range(1, 5):
            for s in combinations(range(4), size):
                z = np.sqrt(ratio if size == 4 else ratio*(b+a*r))
                assert gap(x, s, r, z) > -2e-11
                tested += 1
    x = np.diag([1., 1., 1., 100.])
    x[0, 3] = x[3, 0] = .3
    assert gap(x, [0], .4, np.sqrt(ratio)) < -1e-5
    print(f"Checked {tested} Schur inequalities and a failing control.")


def root(n):
    left, right = ratio, 1.
    for _ in range(65):
        x = (left+right)/2
        if x*x <= ratio*(b+a*x)**(1-1/n):
            left = x
        else:
            right = x
    return left


def test_tensor():
    mask = np.array([[1., np.sqrt(ratio)], [np.sqrt(ratio), 1.]])
    cases = 0
    for n in range(1, 7):
        rho = kron([[a, b]]*n)
        r = root(n)
        for _ in range(20):
            x = mat(2**n)
            y, z = x, x
            for i in range(n):
                y = apply(y, i, r, r)
                z = apply(z, i, r, np.sqrt(ratio*(1 if i == 0 else b+a*r)))
            for out in [y, z, kron([mask]*n)*x]:
                assert delta(rho, out, True) > delta(rho, x)-3e-11
                cases += 1
    print(f"Checked {cases} product inequalities on up to six sites.")


def test_effect():
    rho = np.array([a, b])
    r = 20254/25127
    x = np.array([[.75, .25], [.25, .75]])
    y = apply(x, 0, r, r)
    assert np.exp(logmean(rho, y, -1/12)) < .705
    assert .735 < np.exp(logmean(rho, x, 1/8))
    # The equality witness for the dual pairing.
    d = np.diag(rho**(-6))
    vals, vecs = np.linalg.eigh(d @ y @ d)
    w = d @ vecs @ np.diag(vals**(-13/12)) @ vecs.T @ d
    w /= np.trace(w)
    ref = np.diag(rho**(-.5))
    log_score = np.log(np.trace(w @ y)) - logmean(rho, ref @ w @ ref, 1/13)
    assert abs(log_score-logmean(rho, y, -1/12)) < 2e-10
    assert log_score < logmean(rho, x, 1/8)-.04


if __name__ == "__main__":
    test_limits()
    test_conditioning()
    test_tensor()
    test_effect()
    print("All limit, Schur, product and effect checks passed.")
