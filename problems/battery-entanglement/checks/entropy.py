"""Tests for the weighted entropy proof in Appendix E, including odd sizes.

The assertions use dense matrices, an independent saturated-coordinate search
and a direct integral of the field bound. Other checks import h and f.
"""

from itertools import product
from math import cosh, exp, log, log2, pi, sqrt

import numpy as np
from clifford import generators
from cost import require

L = log(2)
A = log(3)
ALPHA = (2 * L - A) / A
B = 2 + 1 / ALPHA


def h(probabilities):
    return -sum(p * log2(p) for p in probabilities if p > 0)


def f(x):
    q = (1 - sqrt(min(1, max(0, x)))) / 2
    return 1 - h([q, 1 - q])


def support(y):
    """F(y^2), analytic inverse of y=sinh(z)/(3-cosh(z))."""
    y = min(1.0, abs(y))
    # Write sinh z + y cosh z = 3y. This quadratic is regular at y=1.
    z = log((3 * y + sqrt(1 + 8 * y * y)) / (1 + y))
    require(abs((exp(z) - exp(-z)) / 2 - y * (3 - cosh(z))) < 2e-13, "stationarity")
    return (z * y + log((3 - cosh(z)) / 2)) / L


def check_covariance(rng, n):
    g = generators(n, 1)[0]
    dim = 2**n
    # The eigenvalue of chirality is parity of the binary index up to sign.
    chirality = np.array([(-1) ** i.bit_count() for i in range(dim)])
    sign = np.outer(chirality, chirality)
    for _ in range(12):
        v = rng.normal(size=sign.shape) + 1j * rng.normal(size=sign.shape)
        witnesses = []
        for parity in (1, -1):
            x = np.where(sign == parity, v, 0)
            x /= np.linalg.norm(x)
            # Use transposed right generators in each tensor product.
            t = np.array([[np.vdot(x, a @ x @ b).real for b in g] for a in g])
            prob = np.linalg.svd(x, compute_uv=False) ** 2
            singular = np.linalg.svd(t, compute_uv=False)
            require(
                max(singular) < 1 + 1e-11
                and sum(support(y) for y in singular) / 2 <= h(prob) + 1e-10,
                ("singular value bound", n, parity),
            )
            witnesses.append((x @ x.conj().T, t))
        rho, t = (0.45 * witnesses[0][j] + 0.55 * witnesses[1][j] for j in (0, 1))
        singular = np.linalg.svd(t, compute_uv=False)
        require(
            sum(support(y) for y in singular) / 2 <= h(np.linalg.eigvalsh(rho)) + 1e-10,
            "mixture of opposite parities",
        )


def gaussian(coeff):
    """Check the Gaussian majorant with nonuniform, signed and zero coefficients."""
    v = np.array(coeff, float) / np.linalg.norm(coeff)
    v = v[v != 0]
    # The tails omitted at |y|>18 are harmless for this numerical diagnostic.
    y = np.linspace(-18, 18, 3601)
    z = sqrt(8 * L) * np.outer(y, v)
    q = np.abs(z)
    small = q <= A
    q[small] = np.log(4 / (3 - np.cosh(z[small])))
    delta = (q - L - z * z / (4 * L)) / 4
    exact = np.exp(delta.sum(axis=1))
    by_coordinate = np.exp(delta / (v * v))
    jensen = np.sum(by_coordinate * (v * v), axis=1)
    outside = np.abs(y[:, None]) - sqrt(L / 2) / abs(v)
    env = np.exp(-0.5 * np.where(small, (ALPHA * y[:, None]) ** 2, outside**2))
    require(
        np.max(exact - jensen) < 1e-12 and np.max(by_coordinate - env) < 1e-12,
        "chord and Jensen",
    )
    require(
        np.trapezoid(exact, y) / sqrt(2 * pi) <= B + 1e-10, "three-Gaussian integral"
    )


def allocation(a, target):
    """Enumerate the number of fully saturated coordinates, not a dual tilt."""
    a = np.sort(a)[::-1]
    for k in range(len(a)):
        tail = a[k:]
        t = (target - a[:k].sum()) / (tail @ tail)
        if (k == 0 or t * a[k - 1] >= 1 - 1e-12) and t * a[k] <= 1 + 1e-12:
            z = np.r_[np.ones(k), t * tail]
            require(
                abs(z @ a - target) < 1e-12 and min(z) > -1e-12 and max(z) < 1 + 1e-12,
                "allocation",
            )
            if t > 0:
                b = z / t
                witness = (target - (a - b).sum()) ** 2 / (b @ b)
                require(abs(witness - z @ z) < 1e-9, "clipping identity")
            return z @ z
    raise ArithmeticError("no clipping point")


def square_test(rng, n):
    g = generators(n, 1)[0]
    m, d = 2 * n, 2**n
    chirality = (1j) ** n * np.linalg.multi_dot(g)
    for count in (m - 1, m):
        active = g[:count]
        for _ in range(8):
            a = np.sort(rng.uniform(0.02, 1, count))[::-1]
            a /= a.sum()
            x = rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))
            x /= np.linalg.norm(x)
            if count % 2:
                # Embed an odd family into an even one with local |0> ancillas.
                lifted = np.stack(
                    [np.kron(u, np.diag([1, -1])) for u in active]
                    + [np.kron(np.eye(d), np.array([[0, 1], [1, 0]]))]
                )
                fresh = np.kron(x, np.diag([1, 0]))
                target = np.einsum("i,ijk->jk", np.r_[a, 0.0], lifted @ fresh @ lifted)

            def w(y, a=a, active=active):
                return (
                    np.linalg.norm(np.einsum("i,ijk->jk", a, active @ y @ active)) ** 2
                )

            mean = w(x)
            if count % 2:
                require(
                    abs(np.linalg.norm(target) ** 2 - mean) < 1e-12, "odd extension"
                )
            total = 0
            s = 0
            for left, right in product((-1, 1), repeat=2):
                branch = (
                    (np.eye(d) + left * chirality)
                    @ x
                    @ (np.eye(d) + right * chirality)
                    / 4
                )
                mass = np.linalg.norm(branch) ** 2
                total += w(branch)
                if mass > 1e-16:
                    s += mass * h(np.linalg.svd(branch, compute_uv=False) ** 2 / mass)
            cost = h(np.linalg.svd(x, compute_uv=False) ** 2)
            require(
                abs(total - mean) < 1e-11 and s <= cost + 1e-11, "local chirality test"
            )
            optimum = allocation(a, sqrt(mean))
            require(optimum + 1e-11 >= mean / (a @ a), "unclipped lower bound")
            for x0 in (0.0, 0.3, 0.8, 0.99, 1.0):
                require(
                    abs(allocation(np.ones(count) / count, x0) - count * x0 * x0)
                    < 1e-10,
                    "uniform clipping",
                )


if __name__ == "__main__":
    rng = np.random.default_rng(72631)
    require(2 * log2(B) < 5.082, "additive constant")
    for y in np.linspace(0, 1, 1001):
        require(y * y <= support(y) + 1e-12, "quadratic bound")
    for coeff in (
        [1],
        [2, -3, 4, 1, 0, 1],
        [1] * 161,
        [1.0, 0.001, 0.00002],
        [1, -1] * 30,
    ):
        gaussian(coeff)
    for n in (1, 2, 3, 4):
        check_covariance(rng, n)
        square_test(rng, n)
    print(
        f"OK. Weighted Gaussian, clipping, parity and covariance. Additive loss {2 * log2(B):.6f} bits."
    )
