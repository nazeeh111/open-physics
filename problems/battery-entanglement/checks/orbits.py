"""Independent twisted-cube representation versus coherent, explicitly driven spins."""

from functools import reduce
from itertools import product
from math import sqrt

import numpy as np

Id = np.eye
I = Id(2)
X = np.array([[0, 1], [1, 0]])
Y = np.array([[0, -1j], [1j, 0]])
Z = np.diag([1, -1])


def kron(*xs):
    return reduce(np.kron, xs)


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


m = 8
k = 2
r = np.array(
    [
        kron(*x)
        for x in [
            (Y, I, I),
            (Z, I, I),
            (I, X, I),
            (I, Y, I),
            (I, I, X),
            (I, I, Z),
            (Y, X, Z),
            (X, Z, Y),
        ]
    ]
)
paulis = np.array([kron(*x) for x in product([I, X, Y, Z], repeat=3)])
chi = lambda a, b: round(np.trace(a @ b @ a @ b).real / m)
eps = np.array([[chi(a, b) for b in r] for a in paulis])
ch = np.array([[chi(a, b) for b in r] for a in r])
seeds = np.ones((5, m), int)
seeds[[1, 3], 7] = -1
seeds[[2, 3], 6] = -1
labels = seeds[:, None, :] * eps[None, :, :]
check(len(np.unique(labels.reshape(-1, m), axis=0)) == 256, "orbits")
signs = labels.reshape(-1, m)
# Left translates give C. Right translates give the register operation in H.
J = np.arange(1 << m)
bits = J[:, None] >> np.arange(m) & 1
pops = bits.sum(1)
flips = J[None, :] ^ (1 << np.arange(m))[:, None]
left = np.array([np.prod(ch[i, :i] ** bits[:, :i], axis=1) for i in range(m)])
right = np.array(
    [np.prod(ch[i, i + 1 :] ** bits[:, i + 1 :], axis=1) for i in range(m)]
)
C = sum(Id(len(J))[flips[i]] * left[i, :, None] for i in range(m))
c = np.linalg.norm(C, 2)
c0 = np.max(np.linalg.eigvalsh(np.einsum("si,ijk->sjk", signs, r)))
print("norms", c, c0, np.linalg.norm(ch, 2))
check(abs(c - c0) < 1e-11 and max(c, np.linalg.norm(ch, 2)) <= k * sqrt(m), "norms")
rng = np.random.default_rng(14293)
amp = rng.normal(size=(len(seeds), m * m)) + 1j * rng.normal(size=(len(seeds), m * m))
amp[0, 0] += 21j
amp[4, 0] += 8
amp /= np.linalg.norm(amp)
prob = abs(amp.reshape(-1)) ** 2
xi = amp @ paulis.reshape(m * m, -1) / sqrt(m)
xi = xi.reshape(len(seeds), m, m)
# Maximal-entanglement range selected one label per orbit, with multiplicity.
chosen = np.argmax(abs(amp[:4]) ** 2, axis=1)
ZQ = paulis[chosen[[0, 1, 2, 3, 0]]] / sqrt(m)
v = np.einsum("bae,bae->b", ZQ.conj(), xi)
kept = v[:, None, None] * ZQ
reduced = np.einsum("bae,baf->ef", kept.conj(), kept)
check(np.max(abs(reduced - np.vdot(v, v) * Id(m) / m)) < 1.0e-12, "Q support")
print(
    "coherent Q prob",
    np.vdot(v, v).real,
    "vs Schmidt bound",
    np.linalg.svd(xi.reshape(-1, m), compute_uv=False).sum() ** 2 / m,
)
ns = len(signs)
x0 = np.zeros((2, len(J), ns), complex)
x0[0, 0] = 1 / sqrt(2)
for i in range(m):
    x0[1, 1 << i] = -signs[:, i] / sqrt(2 * m)


def applyC(x):
    return C @ x


def applyH(x):
    y = k * (pops[None, :, None] - np.arange(2)[:, None, None]) * x
    for i in range(m):
        occupied = J[bits[:, i] == 1]
        empty = occupied ^ (1 << i)
        coef = right[i, occupied, None] * signs[:, i]
        y[1, occupied] += coef * x[0, empty]
        y[0, empty] += coef * x[1, occupied]
    return y


# Explicit coherent register, with five sectors (first repeated).
psi = np.zeros((2, len(J), len(seeds), m, m), complex)
psi[0, 0] = xi / sqrt(2)
for i in range(m):
    psi[1, 1 << i] = -seeds[:, i, None, None] * (r[i] @ xi) / sqrt(2 * m)


def fullC(x):
    y = np.zeros_like(x)
    for i in range(m):
        y += x[:, flips[i]] @ r[i]
    return y


def fullH(x):
    y = (
        k
        * (pops[None, :, None, None, None] - np.arange(2)[:, None, None, None, None])
        * x
    )
    for i in range(m):
        occupied = J[bits[:, i] == 1]
        empty = occupied ^ (1 << i)
        mat = seeds[:, i, None, None] * r[i]
        y[1, occupied] += mat @ x[0, empty]
        y[0, empty] += mat @ x[1, occupied]
    return y


for f, v0 in ((fullH, psi), (applyH, x0)):
    check(np.max(abs(f(v0) + sqrt(m) * v0)) < 1e-12, "initial ground")


def ev(x, u, gen):
    t = x
    dx = np.zeros_like(x)
    for n in range(1, 42):
        t = (-1j * u / n / c) * gen(t)
        dx += t
        if np.max(abs(t)) < 1e-24 * u:
            break
    return dx


for u in [1e-10, 0.05, 1.7]:
    du = ev(x0, u, applyC)
    gu = applyH(du) + sqrt(m) * du
    E = (du.conj() * gu).sum(axis=(0, 1)).real / u**2
    P = -2 * (applyC(x0 + du).conj() * gu).sum(axis=(0, 1)).imag / u
    dpsi = ev(psi, u, fullC)
    G = fullH(dpsi) + sqrt(m) * dpsi
    E2 = np.vdot(dpsi, G).real / u**2
    P2 = -2 * np.vdot(fullC(psi + dpsi), G).imag / u
    errs = abs(E @ prob - E2), abs(P @ prob - P2)
    # Diagonal sign dynamics should have exactly even degree at most two.
    z = 1 - 2 * bits
    order = [next(j for j, v in enumerate(signs) if np.all(v == row)) for row in z]
    high = np.max(
        abs(
            ((-1.0) ** (bits @ bits.T))[~np.isin(pops, [0, 2])]
            @ np.stack([E[order], P[order]], axis=1)
            / len(z)
        )
    )
    print(
        "u",
        u,
        "normalized energy and power",
        E2,
        P2,
        "errors",
        errs,
        "higher modes",
        high,
    )
    check(max(*errs, high) < 1e-10, "coherent dynamics")


# A control catches omission of transposition in the explicitly driven spins.
def curvature(x):
    return np.vdot(x, fullH(x) + sqrt(m) * x).real / c**2


correct = curvature(fullC(psi))
wrong = curvature(sum(psi[:, flips[i]] @ r[i].T for i in range(m)))
print("initial gain / u^2, with and without transpose", correct, wrong)
check(abs(correct - wrong) > 0.01, "sensitivity to missing transpose")


def test_grid():
    """Diagonalize one copy of every flag-comparison sector for the four-spin example."""
    m = 4
    k = 1.5
    r = np.array([np.kron(a, b) for a, b in [(Y, I), (Z, I), (I, X), (I, Y)]])
    J = np.arange(1 << m)
    N = np.diag([int(j).bit_count() for j in J])
    raisei = np.array(
        [np.diag(J >> i & 1) @ Id(1 << m)[J ^ (1 << i)] for i in range(m)]
    )
    store = []
    for zz in product((1, -1), repeat=m - 1):
        for xx in product((1, -1), repeat=m - 1):
            row = np.array((1,) + zz)
            col = np.array((1,) + xx)
            count = sum(
                row[i] != row[j] or col[i] != col[j]
                for i in range(m)
                for j in range(i + 1, m)
            )
            h = k * kron(N, I, Id(m)) + 6 * count / m * Id(2 * (1 << m) * m)
            for i in range(m):
                nf = (I - row[i] * Z) / 2
                bdag = nf @ (col[i] * X)
                a = kron(raisei[i], bdag, r[i])
                h = h + a + a.conj().T - (k / m) * kron(Id(len(J)), nf, Id(m))
            eig = np.linalg.eigvalsh(h)
            if not count:
                check(np.max(abs(eig[:m] + 2)) < 1e-10 and eig[m] > -2 + 1e-8, "ground")
                print(
                    "agreement ground dimension in reduced block",
                    sum(eig < -2 + 1e-8),
                    "next level",
                    eig[m],
                )
            else:
                store.append(eig[0])
    check(len(store) == 63 and min(store) > -2 + 1e-8, "excluded")
    print("other syndrome count and lowest energy", len(store), min(store))


def entropy_check():
    """Check the finite correction on spectra with one atom and uniform remainder."""
    from math import log

    def h(x):
        return sum(-t * log(t) for t in (x, 1 - x) if t > 0)

    for j in [4, 8, 16, 32, 64]:
        m = 2**j
        H = log(m)
        dist = [u / 10000 for u in range(10001)]
        dist.extend([b for k in range(1, 256) for b in (2.0 ** (-k), 1 - 2.0 ** (-k))])
        gaps = []
        for v in dist:
            q = min(1.0, (sqrt(v / m) + sqrt((1 - v) * (1 - 1 / m))) ** 2)
            gaps.append((q * H + h(q) - h(v) - (1 - v) * log(m - 1), v, q))
        print(
            "r, largest sampled entropy shortfall, atom, squared root sum", j, max(gaps)
        )


test_grid()
entropy_check()
