"""Formation bounds by predicting a hidden sign, in nats.

Use python3 -OB -Werror instrument.py and NumPy 2.
The small tests use each conditional qubit of explicit pure ensembles.
The large tests need only the counts of the exchangeable signs.
"""

from math import log, sqrt

import numpy as np
from cost import require


def entropy(p):
    p = p[p > 0]
    return -np.sum(p * np.log(p))


def g(x):
    x = np.clip(x, -1, 1)
    small = x**2 / (2 * (1 + np.sqrt(1 - x**2)))
    return -small * np.log(np.maximum(small, 1e-300)) - (1 - small) * np.log1p(-small)


def score(plus, minus):
    total = plus + minus
    mean = np.divide(plus - minus, total, out=np.zeros_like(total), where=total > 0)
    return np.sum(total * g(mean))


def prediction(law):
    # Given k signs, delete one, computing its conditional mean given
    # the number of negative signs in the remaining k-1.
    d = len(law) - 1
    p = law
    low = 0
    for k in range(d, 0, -1):
        j = np.arange(k)
        plus = p[:-1] * (k - j) / k
        minus = p[1:] * (j + 1) / k
        low += score(plus, minus)
        p = plus + minus
    require(abs(p[0] - 1) < 1e-10, "marginal mass")
    return low


def bracket(law):
    d = len(law) - 1
    numbers = np.arange(1, d)
    low = prediction(law)
    high = d * np.sum(law * g(1 - 2 * np.arange(d + 1) / d))
    allowed = d * g(1 / sqrt(d)) + log(2) + np.sum(g(1 / np.sqrt(numbers)))
    require(-1e-10 <= high - low <= allowed + 1e-9, "uniform formation interval")
    return low, high


def hadamard(d):
    u = np.ones((1, 1))
    h = np.array([[1.0, 1.0], [1.0, -1.0]]) / sqrt(2)
    for _ in range(d):
        u = np.kron(u, h)
    return u


def branches():
    rng = np.random.default_rng(544)
    tests = 0
    for d in range(1, 7):
        size = 2**d
        walsh = hadamard(d)
        eye = np.eye(size)
        errors = np.array([i.bit_count() for i in range(size)])
        random, _ = np.linalg.qr(
            rng.standard_normal((size, size)) + 1j * rng.standard_normal((size, size))
        )
        for m in (2 * d + 1, 2 * d + 2):
            for beta in (0.0, 0.2, 2.0, 9.0):
                y = 1.0 - 4.0 * errors / m
                law = np.exp(beta * (y**2 - 1))
                law /= np.sum(law)
                counts = np.bincount(errors, weights=law)
                lower, _ = bracket(counts)
                for unitary in (eye, walsh, random):
                    # Each column is a subnormalized member of a pure ensemble.
                    members = walsh @ (np.sqrt(law)[:, None] * unitary)
                    probs = abs(members) ** 2
                    ent = entropy(probs) - entropy(np.sum(probs, axis=0))
                    conditional = predicted = 0.0
                    for j in range(d):
                        # Mix computational readings before j and flip readings after it.
                        states = members.reshape(2**j, 2, 2 ** (d - j - 1), size)
                        hybrid = np.einsum("st,abtl->absl", hadamard(d - j - 1), states)
                        plus = abs(hybrid[:, 0] + hybrid[:, 1]) ** 2 / 2
                        minus = abs(hybrid[:, 0] - hybrid[:, 1]) ** 2 / 2
                        local = score(plus, minus)
                        coarse = score(plus.sum(axis=(0, 2)), minus.sum(axis=(0, 2)))
                        require(local >= coarse - 1e-11, "drop labels")
                        read = abs(hybrid) ** 2
                        post = entropy(read) - entropy(read.sum(axis=1))
                        require(post >= local - 1e-11, "single qubit")
                        conditional += post
                        predicted += coarse
                    require(ent >= conditional - 1e-10, "chain entropy")
                    require(
                        abs(predicted - lower) < 1e-10,
                        "direct vs exchangeable prediction",
                    )
                    tests += 1
    print(
        f"Conditional measurements and formation bounds passed on {tests} pure ensembles."
    )


def tilt(x, logs, target, lo, hi):
    for _ in range(58):
        middle = (lo + hi) / 2
        weights = logs + middle * x
        p = np.exp(weights - np.max(weights))
        p /= np.sum(p)
        delta = np.sum(p * x) - target
        if delta > 0:
            hi = middle
        else:
            lo = middle
    require(abs(delta) < 2e-11, ("mean residual", delta))
    return p


def benchmark_constant():
    # Midpoint quadrature on [0,10] for the limiting law, at A=1.
    z = (np.arange(40000) + 0.5) / 4000
    sq = z * z
    p = tilt(sq, -(sq**2) / 12, 1, -2, 2)
    return (1 + log(4) - np.sum(p * sq * np.log(sq))) / 4


def study():
    constant = benchmark_constant()
    print(f"At A=1 the predicted second coefficient is {constant:.10f}.", flush=True)
    for odd in (0, 1):
        for size in (64, 1024, 16384):
            m = 2 * size + odd
            n, d = m / 2, (m - 1) // 2
            b = 1 - 2 * d / m
            j = np.arange(d + 1)
            x = 1 - 2 * j / d
            y = (1 - b) * x + b
            logs = np.zeros(d + 1)
            logs[1:] = np.cumsum(np.log((d + 1 - j[1:]) / j[1:]))
            w = 0.37
            p = tilt(y * y, logs, w, 0, 3 * n)
            upper = d * np.sum(p * g(x))
            require(abs(upper - d * g(sqrt(w))) < 10, "fixed expectation")
            if d <= 1024:
                lower, upper = bracket(p)
                require(upper - lower < 10, "fixed gap")
                print(f"m={m}, fixed-fraction gap {upper - lower:.6g}", flush=True)
            w = 1 / sqrt(n)
            p = tilt(y * y, logs, w, 0, 3 * n)
            norm = d * np.sum(p * g(x))
            coeff = norm / sqrt(n) - log(n) / 8
            if d <= 1024:
                lower, upper = bracket(p)
                require(upper - lower < 16, "critical gap")
            require(n * np.sum(p * x**4) < 10, "critical fourth moment")
            print(f"m={m}, scaled critical expectation {coeff:.8g}", flush=True)
        require(abs(coeff - constant) < 0.02, "benchmark coefficient")


if __name__ == "__main__":
    branches()
    study()
