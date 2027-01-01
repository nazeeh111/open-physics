"""Physical examples of output-space extraction, polar rounding and steering."""
from math import sqrt
import numpy as np

rng = np.random.default_rng(421033)
adj = lambda x: x.conj().T


def normal(shape):
    return rng.normal(size=shape)+1j*rng.normal(size=shape)


def unit(shape):
    x = normal(shape)
    return x/np.linalg.norm(x)


def isometry(m, n):
    assert m >= n
    return np.linalg.qr(normal((m, n)), mode="reduced")[0]


def kron(factors):
    product = np.array([1.])
    for matrix in factors:
        product = np.kron(product, matrix)
    return product


def near(x, y, tol=5e-11):
    assert np.max(np.abs(x-y)) < tol


def cat():
    """Columns span the common +1 eigenspace of XXXX and ZZZZ."""
    v = np.zeros((16, 4))
    for j, i in enumerate((0, 3, 5, 6)):
        v[i, j] = v[15-i, j] = 1/sqrt(2)
    return v


def damp(x):
    """Beam splitter with a local complex phase on the environment."""
    w = np.array([[1, 0], [0, sqrt(x)], [0, sqrt(1-x)], [0, 0]], complex)
    w[1, 1] *= np.exp(1j*rng.random()*4)
    near(adj(w) @ w, np.eye(2))
    return w


def extraction():
    # Four code sites, two orthogonal flags and a spare site whose input
    # has dimension one. Its output purifies the discarded two-level factor.
    n = 7
    v = cat()
    l, r = np.eye(4)[:, 0:1], np.eye(4)[:, 3:4]
    blocks = [kron([v[:, :2], l, np.eye(2)]),
              kron([v[:, :3], r, np.eye(2)])]
    y = np.concatenate(blocks, axis=1)
    near(adj(y) @ y, np.eye(10))
    for k in range(n):
        for matrix in np.eye(4).reshape(4, 2, 2):
            x = adj(y) @ kron([np.eye(2)]*k+[matrix]+[np.eye(2)]*(n-k-1)) @ y
            near(x[:4, 4:], np.zeros((4, 6)))
            near(x[:4, :4], np.kron(np.eye(2), x[:2, :2]))
            near(x[4:, 4:], np.kron(np.eye(3), x[4:6, 4:6]))

    for rep in range(4):
        local = [damp((i+1)*(rep+1)/5000) for i in range(6)]
        local += [np.diag([sqrt(.7), sqrt(.3)]).reshape(4, 1)]
        joint = kron(local).reshape([2]*(2*n)+[64])
        axes = list(range(0, 2*n, 2))+list(range(1, 2*n, 2))+[2*n]
        # The first index is the receiver and the second the environment.
        V = joint.transpose(axes).reshape(128, 128, 64)

        def energy(state):
            z = state.reshape([2]*(2*n)).transpose(
                np.argsort(axes[:-1])).reshape([4]*n)
            total = 0.
            for k, val in enumerate(local):
                yz = np.moveaxis(z, k, 0).reshape(4, -1)
                total += np.linalg.norm(yz-val @ (adj(val) @ yz))**2
            return total

        initial = np.column_stack([np.kron(v[:, :2], l), np.kron(v[:, :3], r)])
        u = initial @ unit((5,))
        state = (V.reshape(-1, 64) @ u).reshape(128, 128)
        p = np.linalg.norm(adj(y) @ state)**2
        assert .95 < p < 1
        projected = y @ (adj(y) @ state)/sqrt(p)
        assert energy(projected) <= n*(1-p)+1e-10

        # Pick an auxiliary unit vector by averaging the logical columns.
        choices = []
        for block, d in zip(blocks, (2, 3)):
            z = (adj(block) @ projected).reshape(d, 2, 128)
            for aux in z:
                if np.linalg.norm(aux) > 1e-10:
                    fixed = aux/np.linalg.norm(aux)
                    cost = energy(block[:, :2] @ fixed)
                    choices.append((cost, block, fixed))
        cost, block, chi = min(choices, key=lambda t: t[0])
        assert cost <= energy(projected)+1e-10
        decoder = block @ np.kron(isometry(block.shape[1]//2, 2), np.eye(2))
        ideal = np.einsum('bij,je->bei', decoder.reshape(128, 2, 2), chi)
        W = ideal.reshape(-1, 2)
        near(adj(W) @ W, np.eye(2))
        for u in (unit((2,)) for _ in range(4)):
            near(energy((W @ u).reshape(128, 128)), cost)
        F = V.reshape(-1, 64)
        C = adj(F) @ W
        values, e = np.linalg.eigh(adj(C) @ C)
        assert min(values) >= 1-cost-1e-10
        code = C @ e @ np.diag(values**(-.5)) @ adj(e)
        near(adj(code) @ code, np.eye(2))
        actual = F @ code
        near(adj(W) @ actual, e @ np.diag(np.sqrt(values)) @ adj(e))
        decoded = np.einsum('ljb,bei->ljei', adj(decoder).reshape(2, 2, 128),
                            actual.reshape(128, 128, 2))
        fid = np.linalg.norm(decoded[0, :, :, 0]+decoded[1, :, :, 1])**2/4
        # Failure of the receiver projection can only increase this score.
        assert fid >= min(values)-1e-10 and min(values) >= 1-n*(1-p)-1e-10
        print(f"p={p:.9f}, guaranteed={1-n*(1-p):.9f}, Bell score >= {fid:.9f}")


def effect():
    # A noncommuting rank-one filter on Alice's support. A third
    # dimension has zero marginal probability and can be removed.
    a = np.array([.75, .25, 0.])
    root = np.diag(np.sqrt(a))
    rot = np.diag([1, np.exp(1j*np.pi/8)])
    def depolarize(z):
        z = rot @ z @ adj(rot)
        return (149/150)*z + np.trace(z)*np.eye(2)/300

    A = np.zeros((3, 3, 2, 2), complex)
    for i in range(2):
        for j in range(2):
            A[i, j] = sqrt(a[i]*a[j])*depolarize(np.eye(4)[2*i+j].reshape(2, 2))
    near(np.trace(A, axis1=2, axis2=3), root @ root)
    x = np.array([1., 9j])/sqrt(82)
    P = cat() @ adj(cat())
    results = []
    for vec in [x, x.conj()]:
        output = sum(vec[i].conj()*vec[j]*kron([A[i, j]]*4)
                     for i in range(2) for j in range(2))
        prior = np.trace(output).real
        near(prior, 81/10496)
        results.append(np.trace(P @ output).real/prior)
    near(results[0], (1+3*(149/150)**4)/4)
    assert results[1] < .01 and results[0] > 31/32
    print("Alice effect and the wrong-transpose control passed.")


def inner():
    # h can be below D. Construct decoder first with a near-Bell target
    # and ensure the inner encoder is an isometry even when h<D.
    count = 0
    for d0, h in [(11, 10), (8, 9), (12, 17), (5, 14)]:
        t = 1 << ((d0//2).bit_length()-1)
        for _ in range(6):
            env = 4
            ref = isometry(d0, d0)
            B = np.kron(ref, np.eye(env)[:, :1])
            extra = normal((d0*env, max(0, h-d0)))
            data = np.column_stack([B[:, :h], extra])
            D = np.linalg.qr(data+0.002*normal(data.shape), mode="reduced")[0]
            # Choose the J register near the first basis state but full rank.
            seed = (np.diag([1., .02, .01, .005]) @ isometry(env, env))
            seed /= np.linalg.norm(seed)
            initial = np.kron(np.eye(d0), seed.reshape(-1, 1))
            ideal = np.kron(adj(D), np.eye(env)) @ initial
            left, _, right = np.linalg.svd(ideal, full_matrices=False)
            S = left @ right
            decoded = np.kron(D, np.eye(env)) @ S
            branch = np.einsum("ijei->je", decoded.reshape(d0, env, env, d0))/d0
            fid = np.linalg.norm(branch)**2
            eps = 1.-fid
            assert 0 < eps < .25
            vectors, weights, aux = np.linalg.svd(branch/sqrt(fid))
            keep = min(env, h//t)
            basis = vectors[:, :keep]
            chi = weights[:keep, None]*aux[:keep, :]
            assert np.linalg.norm(chi)**2 >= fid-1e-10
            chi /= np.linalg.norm(chi)
            trunc = np.kron(np.eye(d0), (basis @ chi).reshape(-1, 1))
            err = decoded-trunc
            assert np.linalg.norm(err)**2 <= 2*d0*eps+1e-10
            _, dirs = np.linalg.eigh(adj(err) @ err)
            L = dirs[:, :t]
            cut = adj(D) @ np.kron(L, basis)
            u, _, w = np.linalg.svd(cut, full_matrices=False)
            U = u @ w
            target = np.kron(U, np.eye(env)) @ np.kron(np.eye(t), chi.reshape(-1, 1))
            assert np.linalg.norm(S @ L-target, 2)**2 <= 8*eps+1e-10
            count += 1
    print(f"All {count} receiver compression and polar extension examples passed.")


if __name__ == "__main__":
    extraction()
    effect()
    inner()
    print("All physical matrix tests passed.")
