"""Finite-time bounds from the ground block for noncommuting interactions.

Run with python3 -B checks/time_power.py, with NumPy. No files or network needed.
This file also supplies matrix helpers to the other dynamic checks.
"""

from functools import reduce
from itertools import product
from math import sqrt

import numpy as np

rng = np.random.default_rng(2970179)
I = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], complex)
Z = np.diag([1, -1]).astype(complex)
Y = 1j * X @ Z
P = (X, Y, Z)


def unit(n):
    return np.eye(n, dtype=complex)


def adj(x):
    return x.conj().T


def op(x):
    return np.linalg.norm(x, 2)


norm = np.linalg.norm


def kron(*args):
    return reduce(np.kron, args)


def bits(n):
    return list(product([0, 1], repeat=n))


def require_close(x, y=0, eps=5e-10):
    err = float(np.max(np.abs(x - y)))
    if not err < eps:
        raise ArithmeticError(("matrix residual", err, eps))


def spin(n, i, p):
    return kron(unit(2**i), p, unit(2 ** (n - i - 1)))


def herm(n):
    a = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    return a + adj(a)


def expm(h, t):
    e, u = np.linalg.eigh(h)
    return (u * np.exp(-1j * t * e)) @ adj(u)


def avg(v, a):
    return np.vdot(v, a @ v)


def horizon():
    """All three directions, entangled battery, overlapping terms."""
    n, d = 3, 3
    basis = {
        tuple(sub): list(sub) + [j for j in range(n) if j not in sub]
        for sub in [(0, 1), (1, 2), (0,), (1,), (2,)]
    }

    def split_order(order):
        # u maps vectors in the original order to [X, complement].
        return (
            unit(2**n)
            .reshape([2] * n + [2**n])
            .transpose(list(order) + [n])
            .reshape(2**n, 2**n)
        )

    terms = {}
    local = {}
    load = np.zeros(n)
    for k, order in basis.items():
        u = split_order(order)
        local[k] = herm(2 ** len(k))
        terms[k] = adj(u) @ kron(local[k], unit(2 ** (n - len(k)))) @ u
        load[list(k)] += op(local[k])
    terms = {k: v / max(load) for k, v in terms.items()}
    h = sum(terms.values())
    ground, vec = np.linalg.eigh(h)
    b = vec[:, 0]
    if not (np.linalg.svd(b.reshape(2, -1), compute_uv=False)[1] > 1e-4):
        raise ArithmeticError(
            "np.linalg.svd(b.reshape(2,-1),compute_uv=False)[1] > 1e-4"
        )
    a = rng.normal(size=d) + 1j * rng.normal(size=d)
    a /= norm(a)
    v = kron(b, a)
    h = kron(h, unit(d))
    vi = [sum(kron(spin(n, i, p), herm(d)) for p in P) for i in range(n)]
    c = sum(vi) + kron(unit(2**n), herm(d))
    vi = [z / op(c) for z in vi]
    c /= op(c)
    if not (norm(c @ c - unit(c.shape[0])) > 0.2):
        raise ArithmeticError("norm(c @ c-unit(c.shape[0])) > 0.2")
    # Verify the ground-compressed observable and the power derivative.
    columns = np.kron(b[:, None], unit(d))
    gap = h - ground[0] * unit(len(h))
    values, basis_gap = np.linalg.eigh(gap)
    root = (basis_gap * np.sqrt(np.maximum(values, 0))) @ adj(basis_gap)
    L = op(c @ h - h @ c)
    for t in [0.01, 0.2, 0.7]:
        w = expm(c, t) @ v
        f = avg(w, h).real - ground[0]
        derivative = avg(w, 1j * (c @ h - h @ c)).real
        z = (3 + sqrt(8)) * t
        if not (abs(derivative) <= (2 + 72 * z + 72 * z * z) * np.exp(2 * z) - 2):
            raise ArithmeticError("abs(derivative)<=(2+72*z+72*z*z)*np.exp(2*z)-2")
        if not (derivative**2 <= 4 * f * op(c @ h - h @ c) + 1e-12):
            raise ArithmeticError("derivative**2<=4*f*op(c@h-h@c)+1e-12")
        amp = root @ expm(c, t) @ columns
        vel = -1j * root @ c @ expm(c, t) @ columns
        observable = adj(amp) @ vel + adj(vel) @ amp
        direct = (
            adj(columns) @ expm(c, -t) @ (1j * (c @ h - h @ c)) @ expm(c, t) @ columns
        )
        require_close(observable, direct)
        require_close(avg(a, observable), derivative)
        xi = 3 + sqrt(8)
        bound = (
            sqrt(146 / xi)
            * np.exp(t + z)
            * ((1 + t) * z * (1 + z) + z * (1 + 3 * z + z * z))
        )
        if not (norm(observable @ a) <= bound * sqrt(L)):
            raise ArithmeticError("norm(observable@a)<=bound*sqrt(L)")
        for j in range(1, 6):
            vj = np.linalg.matrix_power(c, j)
            if not (op(root @ vj @ columns) ** 2 <= j * L + 1e-10):
                raise ArithmeticError("op(root@vj@columns)**2<=j*L+1e-10")
            rhs = 0
            for rpow in range(j):
                rhs += avg(
                    v,
                    np.linalg.matrix_power(c, j + rpow)
                    @ (h @ c - c @ h)
                    @ np.linalg.matrix_power(c, j - rpow - 1),
                )
            require_close(norm(root @ vj @ v) ** 2, rhs)
            if not (abs(rhs) <= 146 * j**3 * xi ** (2 * j - 1)):
                raise ArithmeticError("abs(rhs)<=146*j**3*xi**(2*j-1)")
    # Common complete measurement sample followed by preparation.
    choices = [np.linalg.eigh(p)[1] for p in P]
    measured = []
    for axes in product(range(3), repeat=n):
        for signs in bits(n):
            rays = [choices[i][:, s] for i, s in zip(axes, signs)]
            rev = [choices[i][:, 1 - s] for i, s in zip(axes, signs)]
            prob = abs(np.vdot(kron(*rays), b)) ** 2 / (3**n)
            if prob < 1e-15:
                continue
            vs = {}
            for k, order in basis.items():
                u = split_order(order)
                dX = 2 ** len(k)
                w = (u @ b).reshape(dX, -1)
                rest = order[len(k) :]
                y = w @ np.conj(kron(*(rays[i] for i in rest)))
                y /= norm(y)
                vs[k] = [
                    kron(adj(u) @ kron(y, kron(*(ls[i] for i in rest))), a)
                    for ls in (rays, rev)
                ]
            measured.append((prob, vs))
    require_close(sum(p for p, _ in measured), 1)
    for r, l in [(0, 0), (0, 1), (1, 1), (2, 1), (2, 2)]:
        total = np.zeros(max(r + l + 1, n + 1), complex)
        samples = np.zeros(2, complex)
        for k, term in terms.items():
            cx = sum(vi[i] for i in k)
            hx = kron(term, unit(d))
            j = cx @ hx - hx @ cx
            f = np.linalg.matrix_power(c, r) @ j @ np.linalg.matrix_power(c, l)
            reduced = f.reshape(2**n, d, 2**n, d)
            reduced = np.einsum("iajb,a,b->ij", reduced, a.conj(), a)
            for mon in product(range(4), repeat=n):
                pw = sum(idx != 0 and i not in k for i, idx in enumerate(mon))
                u = kron(*[(I, X, Y, Z)[idx] for idx in mon])
                total[pw] += np.trace(u @ reduced) * avg(b, u) / (2**n)
            for prob, vs in measured:
                samples += prob * np.asarray([avg(w, f) for w in vs[k]])
        require_close(np.sum(abs(total[r + l + 1 :])))
        for sign, y in enumerate((1 / 3, -1 / 3)):
            require_close(sum(cj * y**j for j, cj in enumerate(total)), samples[sign])
        require_close(
            np.sum(total),
            avg(
                v,
                np.linalg.matrix_power(c, r)
                @ (c @ h - h @ c)
                @ np.linalg.matrix_power(c, l),
            ),
        )
        if not (
            abs(np.sum(total))
            <= (3 + sqrt(8)) ** (r + l) * (2 + 36 * (r + l) + 72 * r * l)
        ):
            raise ArithmeticError(
                "abs(np.sum(total))<=(3+sqrt(8))**(r+l)*(2+36*(r+l)+72*r*l)"
            )
    print("horizon OK, measurement samples", len(measured), "words", 5)


if __name__ == "__main__":
    horizon()
