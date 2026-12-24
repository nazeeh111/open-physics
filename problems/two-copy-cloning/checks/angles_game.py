"""Direct Bell tests on the equality family and phase controls.

Requires NumPy. These numerical exercises supplement the exact checks.
"""
import numpy as np

if not __debug__:
    raise SystemExit("Use Python without -O")

s = 5.197042499290087
w, t = 4/(s-1), 2/s
e = [2, 1]
I = np.eye(8, dtype=complex)


def slot(x, z):
    return x*2 + (z >> 1)


def pair(parity):
    return parity, parity ^ 3


def basis(parity, ell, twist):
    # ell=0 or 1. Columns of L_v insert the tested bit v.
    z0, z1 = pair(parity)
    rows = [[], []]

    def join(x, a, y, b, phase):
        i = (a >> (1-ell)) & 1
        rows[i].append(I[:, x])
        rows[1-i].append(phase * I[:, y])
        assert ((a ^ b) & e[ell]) != 0

    for z in (z0, z1):
        join(slot(z, z), z, slot(z ^ e[ell], z), z ^ 3, 1.)
    join(slot(z0 ^ e[1-ell], z0), z1, slot(z1 ^ e[1-ell], z1), z0, twist)
    join(slot(z1, z0), z1, slot(z0, z1), z0, 1.)
    L = np.array(rows).transpose(0, 2, 1)
    assert np.allclose(np.concatenate(L, axis=1).conj().T @ np.concatenate(L, axis=1), I)
    return L


def insert(parity, phi, theta, wrong=False):
    A, B = {}, {}
    for j, angle in enumerate((phi, theta)):
        A[j] = basis(parity, j, np.exp(1j*angle))
        B[1-j] = basis(parity, 1-j, np.exp((1j if wrong else -1j)*angle))
    ep = I.T.reshape(4, 2, 8).transpose(0, 2, 1)
    col = []
    for r in range(4):
        i, j = divmod(r, 2)
        col.append(np.hstack([np.kron(ep[r], I), np.kron(A[0][i], B[1][j]),
                              np.kron(A[1][j], B[0][i]), np.kron(I, ep[r])]))
    return np.vstack(col)


def vector(parity, phi, theta):
    # Uses only addresses and phase labels, independently of the gates.
    V = np.zeros((4, 4, 8, 8), complex)
    for z in pair(parity):
        a = slot(z, z)
        for r in range(4):
            V[0, r, slot(r, z), a] += 1
            V[3, r, a, slot(r, z)] += 1
        for u, angle in enumerate((phi, theta)):
            v, f, g = 1+u, e[u], e[1-u]
            b, c = slot(z^f, z), slot(z^g, z)
            V[v, z, a, a] += 1/w
            V[v, z^f, b, a] += 1/w
            V[v, z^g, a, c] += 1/w
            V[v, z^3, b, c] += 1/w
            V[v, z^3, c, b] += t/w
            V[v, z^g, slot(z^f, z^3), b] += t*np.exp(1j*angle*(1-(z >> 1)*2))/w
    return V


def check(parity, phi, theta):
    T = insert(parity, phi, theta)
    V = vector(parity, phi, theta).reshape(4, -1)
    x = V.sum(axis=0)
    h = T.conj().T @ x / (s+4)
    assert np.linalg.norm(T@h-x) < 1e-12
    for k in range(4):
        assert np.linalg.norm(T[:, 16*k:16*k+16] @ h[16*k:16*k+16]-V[k]) < 1e-12
        sv = np.linalg.svd(h[16*k:16*k+16].reshape(
            (2, 8) if k == 0 else (8, 2) if k == 3 else (4, 4)), compute_uv=False)
        expected = [1, 1] if k in (0, 3) else [1/w, 1/w, t/w, 0]
        assert np.allclose(sv, expected)
    gram = x.reshape(4, 64)@x.reshape(4, 64).conj().T
    J = 4*(1+1/w)**2+2+2*((1+t)/w)**2
    K = 4*(1+1/w)**2+2*(t/w)**2
    assert np.linalg.norm(gram-np.diag([J if j in pair(parity) else K for j in range(4)])) < 1e-12
    assert abs(np.linalg.eigvalsh(T.conj().T@T)[-1] - (4+s)) < 1e-11
    assert abs(np.linalg.norm(T.conj().T@x)**2/(16*np.linalg.norm(x)**2) - (4+s)/16) < 1e-13
    return x, (J-K)/(J+K)


def main():
    rng = np.random.default_rng(170817)
    radius = None
    for parity in (0, 1):
        for phi, theta in np.vstack(([0., 0.], rng.uniform(-np.pi, np.pi, (32, 2)))):
            x, radius = check(parity, phi, theta)
        T = insert(parity, phi, theta, wrong=True)
        loss = (4+s)/16 - np.linalg.norm(T.conj().T@x)**2/(16*np.linalg.norm(x)**2)
        assert loss > 1e-5
    print("66 complex examples, including both real references")
    print("Score", (4+s)/16, "radius", radius)
    print("Both conjugation changes rejected")


if __name__ == "__main__":
    main()
