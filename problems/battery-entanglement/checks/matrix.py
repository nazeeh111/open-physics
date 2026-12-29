"""Finite checks of the paired-word estimate. Python 3.11+, NumPy."""

from itertools import product
from math import cosh, exp, sqrt

import numpy as np

rng = np.random.default_rng(20261228)
I, X, Y, Z = (
    np.array(a, dtype=complex)
    for a in (
        [[1, 0], [0, 1]],
        [[0, 1], [1, 0]],
        [[0, -1j], [1j, 0]],
        [[1, 0], [0, -1]],
    )
)


def kron(*factors):
    out = np.ones((1, 1), dtype=complex)
    for a in factors:
        out = np.kron(out, a)
    return out


def clifford(n):
    k = (n + 1) // 2
    return [
        kron(*([Z] * (i // 2) + [[X, Y][i % 2]] + [I] * (k - 1 - i // 2)))
        for i in range(n)
    ]


def opnorm(a):
    return np.linalg.norm(a, ord=2)


def rand(d):
    return rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))


def herm(d):
    a = rand(d)
    return a + a.conj().T


def pt(a, d):
    b = a.shape[0] // d
    return a.reshape(d, b, d, b).transpose(0, 3, 2, 1).reshape(a.shape)


def check(condition, name):
    if not condition:
        raise AssertionError(name)


def close(a, b, name):
    if not np.allclose(a, b, rtol=3e-11, atol=3e-11):
        raise AssertionError((name, np.max(np.abs(a - b))))


def paired_trial(n, d):
    gammas = clifford(n)
    b = gammas[0].shape[0]
    aa = [herm(d) for _ in range(n)]
    scale = sqrt(sum(opnorm(a) ** 2 for a in aa))
    aa = [a / scale for a in aa]
    x = sum(kron(a, g) for a, g in zip(aa, gammas))
    eig, v = np.linalg.eigh(x)

    def fx(f):
        return (v * f(eig)) @ v.conj().T

    eye_a, eye_b = np.eye(d), np.eye(b)
    ggs = [kron(eye_a, g) for g in gammas]
    aas = [kron(a, eye_b) for a in aa]
    check(
        max(opnorm(a @ a2 - a2 @ a) for a, a2 in product(aa, repeat=2)) > 1e-6,
        "noncommuting coefficients",
    )
    check(any(opnorm(g - g.T) > 0.5 for g in ggs), "complex auxiliary")
    for a, g in zip(aas, ggs):
        close(g @ x + x @ g, 2 * a, "auxiliary anticommutator")

    def ex(s):
        return fx(lambda t: np.exp(s * t))

    times = [0.28, -0.31, 0.16, -0.12]
    u = sum(map(abs, times))
    bs = [kron(np.linalg.qr(rand(d))[0], eye_b) for _ in times[:-1]]
    bs.append(np.eye(d * b))
    # Prefix signs are flipped in correction terms. Quadrature here is
    # independent of the exact matrix expression used on the left.
    nodes, weights = np.polynomial.legendre.leggauss(10)

    def word(sign, j=-1, a=None, t=None, flip=True):
        w = np.eye(b * d, dtype=complex)
        for l, (s, bb) in enumerate(zip(times, bs)):
            q = s * sign
            if l == j:
                w = w @ ex(-t * q) @ a @ ex((1 - t) * q)
            else:
                w = w @ ex(-q if l < j and flip else q)
            w = w @ bb
        return w

    fs, corrections = {}, {}
    wrong = np.zeros_like(x)
    for sign in (1, -1):
        w = word(sign)
        fs[sign] = pt(w, d)
        correction = np.zeros_like(x)
        for i, (g, a) in enumerate(zip(ggs, aas)):
            insertions = np.zeros_like(x)
            for j, s in enumerate(times):
                for node, weight in zip(nodes, weights):
                    t = (node + 1) / 2
                    coeff = sign * s * weight
                    insertions += coeff * word(sign, j, a, t)
                    if sign == 1 and i == 0:
                        wrong += coeff * word(sign, j, a, t, False)
            exact = g @ w - word(-sign) @ g
            close(exact, insertions, "word identity")
            if sign == 1 and i == 0:
                check(opnorm(exact - wrong) > 1e-6, "detect missing prefix reversal")
            correction += sign * a @ pt(insertions, d)
        corrections[sign] = correction
    for sign in (1, -1):
        lhs = sign * pt(x @ word(sign), d)
        rhs = sign * pt(x, d) @ fs[-sign] + corrections[sign]
        close(lhs, rhs, "column differential identity")
        check(
            opnorm(lhs - sign * pt(x, d) @ fs[sign] - corrections[sign]) > 1e-6,
            "detect missing opposite word",
        )
    check(
        opnorm(np.vstack((fs[1], fs[-1]))) <= sqrt(2) * exp(u * u) + 1e-9,
        "stacked bound",
    )
    for s in (0.025, 0.47, 0.89, 1.15):
        check(
            opnorm(pt(fx(lambda t, s=s: np.cosh(s * t)), d)) <= exp(s * s) + 1e-9,
            "cosh bound",
        )
    for lam in (0.01, 0.125, 0.205):
        check(
            opnorm(pt(fx(lambda t, lam=lam: np.exp(lam * t * t)), d))
            <= (1 - 4 * lam) ** -0.5 + 1e-9,
            "Gaussian bound",
        )


def sharpness(n):
    # Matched Clifford model reaches 2 in the PPT second moment bound.
    # Negative control: a non-Clifford auxiliary can violate the cosh bound.
    gammas = clifford(n)
    d = len(gammas[0])
    x = sum(kron(g, g.conj()) for g in gammas) / sqrt(n)
    pp = np.zeros(d * d, dtype=complex)
    pp[0] = 1
    close(np.vdot(x @ pp, x @ pp), 2, "paired product second moment")
    bell = np.eye(d).reshape(-1) / sqrt(d)
    close(np.vdot(x @ bell, x @ bell), n, "matched unrestricted moment")
    t = 0.4
    eig, v = np.linalg.eigh(x)
    q = pt((v * np.cosh(t * eig)) @ v.conj().T, d)
    check(opnorm(q) <= exp(t * t) + 1e-10, "matched cosh")
    check(cosh(sqrt(n) * t) > exp(t * t), "detect identical auxiliary involutions")


def active_axis_sector():
    # An exact involution with three Pauli coefficients on site 1
    # which fail to commute, a second active site and an identity term.
    swap = (kron(I, I) + kron(X, X) + kron(Y, Y) + kron(Z, Z)) / 2
    check(opnorm(swap @ swap - np.eye(4)) < 1e-12, "swap involution")
    # battery B1,B2 and auxiliary local qubit and Clifford qubit.
    eye = np.eye(16)
    a = 0.6
    b = sqrt(1 - a * a)
    u = a * sum(kron(p, I, p, X) for p in [I, X, Y, Z]) / 2 + b * kron(I, Z, I, Y)
    close(u @ u, eye, "noncommuting charger")
    h = kron(herm(4), np.eye(4))
    g = opnorm(h)
    yy = 1j * (h @ u - u @ h) / (2 * g)
    comps = []
    for p in [X, Y, Z]:
        up = a * kron(p, I, p, X) / 2
        if p is Z:
            up += b * kron(I, Z, I, Y)
        comps.append(1j * (h @ up - up @ h) / (2 * g))
    close(yy, sum(comps), "Pauli decomposition")
    r2 = [a * a / 4, a * a / 4, a * a / 4 + b * b]
    # The row of square roots of the coefficient weights contracts.
    check(sum(r2) <= 1 + 1e-12, "row of coefficient weights")
    check(
        np.linalg.eigvalsh(sum(t @ t / r for t, r in zip(comps, r2)) - yy @ yy)[0]
        >= -1e-10,
        "weighted row bound",
    )
    for t, r in zip(comps, r2):
        eig1, q1 = np.linalg.eigh(t / sqrt(r))
        for s in (0.4, 0.91):
            check(
                opnorm(pt((q1 * np.cosh(s * eig1)) @ q1.conj().T, 4))
                <= exp(s * s) + 1e-10,
                "normalize each direction before the exponential",
            )
    eig, v = np.linalg.eigh(h)
    psi = v[:, 0]
    peak = np.vdot(u @ psi, h @ (u @ psi)).real - eig[0]
    evolved = (psi - 1j * u @ psi) / sqrt(2)
    close(peak, np.vdot(evolved, 1j * (u @ h - h @ u) @ evolved), "peak")
    check(peak <= 2 * g * np.linalg.norm(yy @ psi) + 1e-10, "ground bound")


if __name__ == "__main__":
    for n in [2, 3, 4, 5]:
        paired_trial(n, 3)
    for n in [4, 6]:
        sharpness(n)
    active_axis_sector()
    print("OK. Paired words at n=2,3,4,5. Matched states at n=4,6.")
    print("OK. Three-axis charger, peak identity and negative controls.")
