"""Independent numerical tests of the parity split and interference identities.

Run with Python 3.10 or later and NumPy. All computations stay in memory.
The random tests are regression checks, separate from the exact proof.
"""
import itertools
import numpy as np

bits = range(2)
signs = (1, -1)
rows = list(itertools.product(bits, repeat=3))
s = 5.1970424992900875
t = 2 / s
g = 4 / (s - 1)
b = 1 / t


def inner(x, y):
    return float(np.vdot(x, y).real)


def sq(x):
    return inner(x, x)


def adj(x):
    return x.conj().T


def near(a, b):
    residual = float(np.max(np.abs(np.asarray(a) - b)))
    if not residual < 3e-10:
        raise ArithmeticError(("residual", residual))


def at_most(a, b):
    if not a <= b + 3e-10:
        raise ArithmeticError(("inequality", a, b))


def plus(c):
    d, u = np.linalg.eigh(c)
    u = u[:, d >= 0]
    return u @ adj(u)


def index(m, i, v):
    return 2 * i + v if m == 0 else 2 * v + i


def swap(y):
    return y[::-1].swapaxes(1, 2)


def orient(y, sign):
    if sign == 1:
        return y
    da, db = y.shape[-2:]
    p = np.arange(da) ^ (da // 4)
    q = np.arange(db) ^ (db // 4)
    # Applied only when both private dimensions are powers of two.
    z = y[..., p, :][..., q]
    z[0] = z[0, :, ::-1].copy()
    z[1] = z[1, ::-1].copy()
    return z


def shaped(y):
    da, db = y.shape[-2:]
    return y.reshape(2, 2, 2, 4, da // 4, 4, db // 4)


def project(y):
    """Orthogonal projection to the common row pattern."""
    y0 = shaped(y)
    z = np.zeros_like(y0)
    for j in bits:
        coeff = [(m, i, v, index(m, i, j), index(1 - m, v, j), 1) for m, i, v in rows]
        for m in bits:
            i = 1 - j
            coeff.append((m, i, i, index(m, j, i), index(1 - m, j, i), t))
        u = sum(f * y0[m, i, v, a, :, b, :] for m, i, v, a, b, f in coeff)
        for m, i, v, a, b, f in coeff:
            z[m, i, v, a, :, b, :] = (f / (8 + 2 * t * t)) * u
    for m, i, v in rows:
        if i != v:
            a, b = index(m, 1 - i, i), index(1 - m, 1 - v, v)
            z[m, i, v, a, :, b, :] = y0[m, i, v, a, :, b, :]
    return z.reshape(y.shape)


def weighted(k):
    z = shaped(k).copy()
    for m, i, v in rows:
        if i != v:
            z[m, i, v] = 0
        else:
            z[m, i, v, index(m, i, 1 - i)] *= t
            z[m, i, v, index(m, 1 - i, i)] /= t
    return z.reshape(k.shape)


def diagonal(k):
    z = shaped(k).copy()
    for m, i, v in rows:
        for q in range(4):
            if q != 3 * i:
                z[m, i, v, q] = 0
    return z.reshape(k.shape)


def lstar(y):
    """Keep Alice's inserted bit in the output index before taking the adjoint."""
    x = shaped(y)
    z = np.zeros_like(x)
    for m, i, v in rows:
        z[m, i, v, :, :, index(m, i, v), :] = sum(
            x[m, i, j, :, :, index(m, i, j), :] for j in bits)
    return z.reshape(y.shape)


def contract(y):
    x = shaped(y)
    a = np.stack([sum(x[m, i, j, index(m, i, j)] for i in bits for j in bits) for m in bits])
    q = np.stack([sum(x[m, i, j, :, :, index(m, i, j), :] for i in bits for j in bits) for m in bits])
    return (a.transpose(0, 2, 1, 3), q)


def excess(y):
    return inner(y, swap(y)) - s * sq(y) / 4 + g / 4 * sum(sq(z.sum(0)) for z in contract(y))


def test(rng, a, d, aligned):
    def rnd(*shape):
        return rng.standard_normal(shape) + 1j * rng.standard_normal(shape)

    def draws(n):
        u = np.linalg.qr(rnd(4 * n, 4 * n))[0]
        v = np.linalg.qr(rnd(4 * n, 4 * n))[0] if not aligned else u
        maps = [[w[:, i * 2 * n:(i + 1) * 2 * n] for i in bits] for w in (u, v)]
        Z = [q @ adj(q) - p @ adj(p) for q, p in maps]
        c = (Z[0] @ Z[1] + Z[1] @ Z[0]) / 2
        for z in Z:
            near(c @ z, z @ c)
        return maps, Z, c, [sum(adj(q) @ c @ q for q in pair) / 2 for pair in maps]

    l, za, ca, ua = draws(a)
    r, zb, cb, vb = draws(d)
    h = rnd(2, 2 * a, 2 * d)
    h /= np.linalg.norm(h)

    def array(h):
        return np.array([l[m][i] @ h[m] @ r[m][v].T for m, i, v in rows]).reshape(2, 2, 2, 4*a, 4*d)

    y = array(h)
    delta = (sq(y) - inner(y, ca @ y @ cb.T)) / 2
    direct = sum(sq((y[m, i, v] - (-1)**(i+v) * za[1-m] @ y[m, i, v] @ zb[1-m].T) / 2)
                 for m, i, v in rows)
    near(delta, direct)
    near(delta, 2 * sum(sq(h[m]) - inner(h[m], ua[m] @ h[m] @ vb[m].T) for m in bits))
    if aligned:
        near(delta, 0.)
    costs = []
    for side in bits:
        proj = list(map(plus, vb if side == 1 else ua))
        hp = np.stack([h[m] @ proj[m].T if side == 1 else proj[m] @ h[m] for m in bits])
        yy = [array(hp), array(h - hp)]
        if side == 0:
            yy = [swap(x).swapaxes(-1, -2) for x in yy]
        u, v = (ca, cb) if side == 1 else (cb, ca)
        ea = sum((sq(z) - sig * inner(z, u @ z)) / 2 for sig, z in zip(signs, yy))
        eb = sum((sq(z) - sig * inner(z, z @ v.T)) / 2 for sig, z in zip(signs, yy))
        costs.append(ea + eb)
        la = sum(sq((np.eye(len(u)) - plus(sig * u)) @ z) for sig, z in zip(signs, yy))
        lb = sum(sq(z @ (np.eye(len(v)) - plus(sig * v)).T) for sig, z in zip(signs, yy))
        at_most(la, 2 * ea)
        at_most(lb, 2 * eb)
        yt = yy[0] + yy[1]
        near(sq(yt), 4.)
        near(excess(yt), excess(y))
        for m, i, j in rows:
            near(yy[0][m,i,j] @ adj(yy[1][m,i,j]), 0.)
        h2 = 0.
        r2 = 0.
        for sig, z in zip(signs, yy):
            x = orient(z, sig)
            k = project(x)
            near(project(k), k)
            near(inner(k, x-k), 0.)
            near(excess(x), excess(z))
            for m, i in itertools.product(bits, repeat=2):
                near(swap(k)[m,i,i], weighted(k)[m,i,i])
            near(lstar(k), 2 * diagonal(k))
            for m in bits:
                near(inner(x[m], lstar(x)[m]), sq(contract(x)[1][m]))
            for e in contract(k):
                near(e[0], e[1])
            dist = np.sqrt(sq(x-k))
            h2 += dist**2
            fa = za if side == 1 else zb[::-1]
            fb = zb if side == 1 else za[::-1]
            def prediction(player):
                error = []
                for m in bits:
                    z0 = 0.
                    for i in bits:
                        row = z[m,i,i]
                        value = (fa[1-m] @ row if player == 0 else row @ fb[1-m].T)
                        z0 += sq((row - sig*(-1)**i * value)/2)
                    error.append(z0)
                return min(error)
            rr = np.sqrt(prediction(0)) + np.sqrt(prediction(1))
            r2 += rr**2
            at_most(excess(x), -dist**2/10400 + 24*b*dist*rr + 21*b*rr**2)
        at_most(r2, (ea + eb)/2)
        mix = inner(yt, swap(yt)) - sum(inner(z, swap(z)) for z in yy)
        gap = sum(sq(v.sum(0)) for v in contract(yt)) - sum(
            sq(v.sum(0)) for z in yy for v in contract(z))
        at_most(mix, 2*((1+b)*np.sqrt(h2)+np.sqrt(max(ea,0)))*np.sqrt(la))
        at_most(gap, np.sqrt(h2)*(8*np.sqrt(la)+8*np.sqrt(2)*(np.sqrt(la)+np.sqrt(lb))))
        if ea + eb <= 2*delta + 1.e-11:
            at_most(gap, 48*np.sqrt(max(0, h2*delta)))
            at_most(mix, 4*(1+b)*np.sqrt(max(0,h2*delta))+6*delta)
        near(excess(yt)-sum(excess(z) for z in yy), mix + g*gap/4)
    at_most(sum(costs), 4*delta)
    return delta


if __name__ == "__main__":
    rng = np.random.default_rng(185742)
    errors = [test(rng, a, d, aligned) for a, d, aligned in itertools.product([1, 2], [1, 2], [True, False])
              for _ in range(5)]
    if max(errors) < 0.1:
        raise ArithmeticError("missing nonzero errors")
    print("40 complex examples passed for both choices of filtering player.")
    print("Largest unnormalized parity error", max(errors))
