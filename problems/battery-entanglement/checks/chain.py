"""Reversible-path proof of Appendix J on finite, explicitly constructed inputs.

Uses NumPy only. The small case enumerates every path, including colored
parallel edges. Larger cases use exact transition-matrix summation in double
precision. No path distribution is approximated by Monte Carlo.
"""

from itertools import product
from math import ceil, e, exp, log, pi, prod, sqrt

import numpy as np

rng = np.random.default_rng(942738)
C0 = 1 - exp(-1)


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def check(actual, expected, label):
    error = np.max(abs(np.asarray(actual) - expected))
    require(error < 3e-11, (label, error))
    return error


def random_complex(shape):
    return rng.normal(size=shape) + 1j * rng.normal(size=shape)


def hermitian(d):
    u = random_complex((d, d))
    u = (u + u.conj().T) / 2
    return u / np.linalg.norm(u, 2)


def physical_example(dims, sparse):
    """Each B_i touches just label i and the same shared qubit R."""
    n, size, labels = len(dims), prod(dims), list(np.ndindex(dims))
    v = random_complex((size, 2))
    if sparse:
        v[1:-1] = 0
    v /= np.linalg.norm(v)
    p = np.sum(abs(v) ** 2, axis=1)
    a = random_complex(4)
    a /= np.linalg.norm(a)
    b = np.zeros((n, size, 2), complex)
    f = []
    direct = np.zeros((2 * size, 4), complex)
    for i, d in enumerate(dims):
        h = hermitian(2 * d)
        # A separate construction computes the same contraction with a
        # matrix acting on the full space of all labels and R.
        perm = [i, n] + [j for j in range(n) if i != j]
        data = v.reshape(*dims, 2).transpose(perm)
        bv = (h @ data.reshape(2 * d, -1)).reshape(data.shape)
        b[i] = bv.transpose(np.argsort(perm)).reshape(size, 2)
        mats = np.stack([hermitian(4) for _ in range(d)])
        f.append(mats @ a)
        big = np.zeros((2 * size, 2 * size), complex)
        for x, s in enumerate(labels):
            for y, t in enumerate(labels):
                if s[:i] + s[i + 1 :] == t[:i] + t[i + 1 :]:
                    big[2 * x : 2 * x + 2, 2 * y : 2 * y + 2] = h[
                        2 * s[i] : 2 * s[i] + 2, 2 * t[i] : 2 * t[i] + 2
                    ]
        acted = (big @ v.ravel()).reshape(size, 2)
        for x, s in enumerate(labels):
            direct[2 * x : 2 * x + 2] += np.outer(acted[x], mats[s[i]] @ a)
    terms = np.empty((size, n, 2, 4), complex)
    for x, s in enumerate(labels):
        for i in range(n):
            terms[x, i] = np.outer(b[i, x], f[i][s[i]])
    check(direct, terms.sum(axis=1).reshape(2 * size, 4), "amplitude expansion")
    return labels, p, b, f, terms


def maxima(f):
    """Squared maxima over every subset, all label choices and all real signs."""
    n = len(f)
    values = {}
    for mask in range(1 << n):
        options = [np.vstack((u, -u)) for i, u in enumerate(f) if (mask >> i) & 1]
        values[mask] = max(np.linalg.norm(sum(xs)) ** 2 for xs in product(*options))
    for a, va in values.items():
        for b, vb in values.items():
            if not a & b:
                require(va + vb <= values[a | b] + 1e-10, "disjoint subsets")
    return values


def exercise(dims, sparse, enumerate_paths=False):
    labels, p, b, f, terms = physical_example(dims, sparse)
    n, d = len(dims), len(p)
    mm = maxima(f)
    menu = mm[(1 << n) - 1]
    lhs = np.linalg.norm(terms.sum(axis=1)) ** 2
    nu = np.full(d, 1 / d)
    u = np.sum(abs(b) ** 2, axis=-1)
    m = max(n, ceil(np.max(u.sum(axis=0) / nu)), 5 if enumerate_paths else 1)
    stat = np.r_[p, nu] / 2
    # Rows are sources and columns destinations. Zero-mass P rows simply hold.
    pos = np.zeros((n, 2 * d, 2 * d))
    neg = np.zeros_like(pos)
    for i in range(n):
        for t, target in enumerate(labels):
            js = [
                x
                for x, s in enumerate(labels)
                if s[:i] + s[i + 1 :] == target[:i] + target[i + 1 :]
            ]
            mu = p[js].sum()
            require(u[i, js].sum() <= mu + 1e-13, "conditional marginal")
            if mu == 0:
                continue
            for x in js:
                if p[x] > 0:
                    pos[i, x, d + t] = u[i, t] / (m * mu)
                    neg[i, d + t, x] = p[x] * u[i, t] / (m * nu[t] * mu)
    both = pos + neg
    jumps = both.sum(axis=0)
    hold = 1 - jumps.sum(axis=1)
    require(min(hold) >= -1e-13, "outgoing probabilities")
    trans = jumps + np.diag(hold)
    err = check(stat @ trans, stat, "stationarity")
    for i in range(n):
        err = max(
            err,
            check(
                stat[:, None] * pos[i], (stat[:, None] * neg[i]).T, "detailed balance"
            ),
        )
    require(np.max(pos.sum(axis=2)) <= 1 / m + 1e-13, "per-color forward intensity")
    z = neg.sum(axis=2)
    err = max(err, check(z[:, d:], u / (m * nu), "reverse intensity"))
    inc = np.zeros((2 * d, n, 2, 4), complex)
    inc[d:] = terms / np.sqrt(nu)[:, None, None, None]
    energy = np.sum(abs(inc.sum(axis=1)) ** 2, axis=(1, 2))
    err = max(err, check(stat @ energy, lhs / 2, "stationary path integral"))
    ones = np.ones(2 * d)

    def averaged(power):
        return stat @ np.linalg.matrix_power(power, m) @ ones

    for i in range(n):
        forward = averaged(trans + (e - 1) * pos[i])
        reverse = averaged(trans + (e - 1) * neg[i])
        err = max(err, check(forward, reverse, "colored reversal"))
        require(forward < exp(e - 1) + 1e-10, "forward moment")
        tilt = np.exp(z[i] / 2)[:, None] * (trans - C0 * neg[i])
        require(averaged(tilt) <= 1 + 1e-10, "backward compensation")
        tilt = np.exp(z[i] / 6)[:, None] * (trans + (exp(1 / 6) - 1) * both[i])
        require(
            averaged(tilt) <= exp(2 * (e - 1) / 3) + 1e-10, "joint exponential moment"
        )
    require(sqrt(2 * pi) * (3 * log(8) + 6) < 32 and lhs <= 32**2 * menu, "chain bound")

    count = 0
    if enumerate_paths:
        edges = [[] for _ in stat]
        for x in range(2 * d):
            if hold[x] > 0:
                edges[x].append((x, -1, hold[x]))
            for i in range(n):
                for y in np.flatnonzero(both[i, x]):
                    require(
                        all(
                            j == i or labels[x % d][j] == labels[y % d][j]
                            for j in range(n)
                        ),
                        "unmarked coordinate changed",
                    )
                    edges[x].append((y, i, both[i, x, y]))
        law = {}
        laplace = np.zeros(n)
        observed = total = 0.0

        def walk(x, path, colors, mass):
            nonlocal count, total, observed
            if len(path) < m:
                for y, i, prob in edges[x]:
                    walk(y, path + [x], colors + [i], mass * prob)
                return
            count += 1
            total += mass
            observed += mass * np.mean(energy[path])
            ri = z[:, path].sum(axis=1)
            # Time-interval decomposition for this particular colored path.
            lengths = []
            for i in range(n):
                start = 0
                ell = 0.0
                for stop in [j + 1 for j, c in enumerate(colors) if c == i] + [m]:
                    ell += sqrt(sum(z[i, path[j]] for j in range(start, stop)))
                    start = stop
                require(
                    ell <= (1 + colors.count(i) + ri[i]) / 2 + 1e-12, "interval sum"
                )
                lengths.append(ell)
                laplace[i] += mass * exp(ell / 3)
            # Integrate over exact successive thresholds to bound the norm.
            last, bound = 0, 0
            mask = sum(1 << i for i in range(n) if lengths[i] > 0)
            for threshold in sorted(set(lengths) - {0}):
                group = [i for i in range(n) if mask & (1 << i)]
                scaled = sum(inc[path, i] / lengths[i] for i in group)
                require(
                    np.linalg.norm(scaled) ** 2 / m <= pi * mm[mask] + 1e-10,
                    "normalized rows",
                )
                bound += (threshold - last) * sqrt(pi * mm[mask])
                last = threshold
                mask = sum(1 << i for i in range(n) if lengths[i] > threshold)
            require(sqrt(np.mean(energy[path])) <= bound + 1e-12, "path norm")
            for t in (0, 0.2, 0.5, 0.8, 1.0, 2.0, 4.0):
                mask = sum(1 << i for i in range(n) if lengths[i] > t)
                law[t, mask] = law.get((t, mask), 0) + mass

        for x in np.flatnonzero(stat):
            walk(x, [], [], stat[x])
        err = max(
            err, check(total, 1, "path mass"), check(observed, lhs / 2, "path mean")
        )
        require(max(laplace) < 4, "row exponential moment")
        for k in {x[0] for x in law}:
            incl = [
                sum(q for (l, mask), q in law.items() if l == k and mask & (1 << i))
                for i in range(n)
            ]
            mean = sum(q * mm[mask] for (l, mask), q in law.items() if l == k)
            require(max(incl) <= 4 * exp(-k / 3), "row tail")
            h = max(incl)
            require(mean <= h * (2 - h) * menu + 1e-10, "random subsets")
    print(
        f"dims={dims}, sparse={sparse}, steps={m}, enumerated_paths={count}, "
        f"identity_error={err:.3g}, norm/M={sqrt(lhs / menu):.5g}"
    )


if __name__ == "__main__":
    exercise((2, 2), True, True)
    exercise((2, 2), False, True)
    exercise((4, 2, 2), True)
    exercise((4, 2, 2), False)
    exercise((1, 2, 4, 2), True)
