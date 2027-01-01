"""Independent numerical convention checks. Requires NumPy."""
import itertools
import numpy as np

rng = np.random.default_rng(20270101)
dag = lambda a: a.conj().T
tensor = np.kron
eye = np.eye


def close(a, b, tol=3e-10):
    np.testing.assert_allclose(a, b, atol=tol, rtol=tol)


def positive(x, tol=3e-10):
    close(x, dag(x))
    if np.linalg.eigvalsh(x)[0] < -tol:
        raise ArithmeticError("matrix is not positive")


def random_matrix(m, n):
    return rng.normal(size=(m, n)) + 1j*rng.normal(size=(m, n))


def unitary(n):
    return np.linalg.qr(random_matrix(n, n))[0]


def invroot(x):
    e, v = np.linalg.eigh(x)
    return (v / np.sqrt(e)) @ dag(v)


def basis(n):
    units = eye(n*n).reshape(n*n, n, n)
    out = [eye(n)]
    for j in range(1, n):
        out.append(units[0]-units[(n+1)*j])
        for i in range(j):
            x = units[n*i+j]
            out.extend((x+x.T, 1j*(x.T-x)))
    return np.array(out)


def choi(kraus):
    return sum(np.outer(k.T.ravel(), k.T.ravel().conj()) for k in kraus)


def adjoint(kraus, z):
    return sum(dag(k) @ z @ k for k in kraus)


def gram(kraus, obs):
    # This construction uses only Kraus sums, not block-index shortcuts.
    phi = lambda z: adjoint(kraus, z)
    f = np.block([[phi(dag(x) @ y) for y in obs] for x in obs])
    d = np.block([[dag(phi(x)) @ phi(y) for y in obs] for x in obs])
    positive(d)
    positive(f-d)
    return f, d


def gamma(x, count):
    dim = len(x)//count
    return x.reshape(count, dim, count, dim).transpose(2, 1, 0, 3).reshape(x.shape)


def ad(g):
    return [np.diag([1., np.sqrt(1-g)]), np.array([[0.,np.sqrt(g)], [0.,0.]])]


def damping(g):
    # An explicit simulation through the amplitude-damping environment.
    ks = ad(g)
    sim = ad((2*g-1)/g)
    v = np.stack(ks, axis=1).reshape(4, 2)
    close(dag(v) @ v, eye(2))
    b = basis(2)
    f, d = gram(ks, b)
    u = np.hstack([tensor(x, eye(2)) @ v for x in b])
    y = np.hstack([tensor(eye(2), adjoint(sim, x)) @ v for x in b])
    close(dag(v) @ y, dag(v) @ u)
    close(dag(u) @ u, f)
    positive(f-dag(y) @ y)
    c = (dag(u) @ y + dag(y) @ u)/2
    close(gamma(c, 4), c)
    positive(f-c)
    positive(f+c-2*d)

    # Reverse the proof using a contraction and test the recovered lift.
    up = np.linalg.pinv(u)
    s = dag(up) @ c @ up
    positive(eye(4)-s)
    positive(eye(4)+s)
    close(s @ v, v)
    cols = lambda x: x.reshape(2, 2, 2).transpose(1, 0, 2).reshape(2, 4)
    y1 = s @ u
    for i in range(4):
        w = y1[:, 2*i:2*i+2]
        j = cols(w) @ np.linalg.pinv(cols(v))
        close(j, dag(j))
        close(tensor(eye(2), j) @ v, w)
    positive(f - dag(y1) @ y1)
    close(dag(u) @ y1, c)

    # Direct two-use Kraus calculation vs tensor and partial-transpose formula.
    k2 = [tensor(a, b) for a, b in itertools.product(ks, repeat=2)]
    b2 = [tensor(a, t) for a, t in itertools.product(b, repeat=2)]
    f2, d2 = gram(k2, b2)
    def group(h):
        return tensor(h, h).reshape((4, 2)*4).transpose(
            0, 2, 1, 3, 4, 6, 5, 7).reshape(64, 64)
    close(f2, group(f))
    close(d2, group(d))
    c2 = group(c)
    l, r = f2+c2-2*d2, f2-c2
    positive(l)
    positive(r)
    w = l + gamma(r, 16)
    close(w, f2 + gamma(f2, 16) - 2*d2)
    for _ in range(5):
        z = random_matrix(16, 1).ravel()
        x = sum(a*m for a, m in zip(z, b2))
        p = random_matrix(4, 1)
        phi = lambda y: adjoint(k2, y)
        direct = phi(dag(x)@x+x@dag(x))-2*dag(phi(x))@phi(x)
        zp = tensor(z[:, None], p)
        close(dag(zp) @ w @ zp, dag(p) @ direct @ p)
    print(f"Damping {g}: recovered lift and five complex two-use tests passed.")


def filter_test():
    # A full-rank, nonunital example with simple spectrum after balancing.
    v, w = unitary(2), unitary(2)
    ks = [np.sqrt(p)*v @ x @ w for p, x in zip(
        [.795, .015, .037, .063], [eye(2), *basis(2)[1:]])]
    ks += [np.sqrt(.09)*x for x in ad(.51)]
    j = choi(ks)/2
    tr_a = lambda x: np.einsum('ijil->jl', x.reshape((2,)*4))
    tr_b = lambda x: np.einsum('ijkj->ik', x.reshape((2,)*4))
    purity = lambda x: np.trace(x@x).real
    ext = lambda x: purity(tr_a(x))-purity(x)+4*np.sqrt(max(0, np.linalg.det(x).real))
    close(tr_b(j), eye(2)/2)
    if ext(j) >= 0:
        raise ArithmeticError("expected nonextendibility")
    lo, hi = 0., 1.
    for _ in range(65):
        t = (lo+hi)/2
        x = t*j+(1-t)*eye(4)/4
        if ext(x)>0: lo=t
        else: hi=t
    close(ext(x), 0.)
    witness = tensor(eye(2), tr_a(x))-x+np.sqrt(np.linalg.det(x).real)*np.linalg.inv(x)
    a = invroot(tr_b(witness))
    balanced = tensor(a, eye(2)) @ witness @ tensor(a, eye(2))
    close(tr_a(balanced), eye(2))
    close(tr_b(balanced), eye(2))
    e, z = np.linalg.eigh(balanced)
    if np.min(np.diff(e)) < 1e-6:
        raise ArithmeticError("test requires simple spectrum")
    b = tensor(np.linalg.inv(a), eye(2))
    y = b @ j @ b
    y /= np.trace(y)
    # Dephase in the maximally entangled eigenbasis of the balanced witness.
    diag = z @ np.diag(np.diag(dag(z) @ y @ z)) @ dag(z)
    close(np.trace(balanced @ diag), np.trace(balanced @ y))
    close(tr_b(diag), eye(2)/2)
    close(tr_a(diag), eye(2)/2)
    if ext(diag) >= 0:
        raise ArithmeticError("filter lost nonextendibility")
    print("Nonunital filter: both marginals and strict separation passed.")


def tiles():
    e = eye(3)
    vecs = [tensor(e[0],e[0]-e[1]), tensor(e[0]-e[1],e[2]),
            tensor(e[2],e[1]-e[2]), tensor(e[1]-e[2],e[0]), np.ones(9)]
    q = sum(np.outer(v,v)/(v@v) for v in vecs)
    eta = 1e-6
    base = eye(9)-q+eta*eye(9)
    filt = np.diag([1., 2., 1.])
    j0 = tensor(eye(3),filt) @ base @ tensor(eye(3),filt)
    h = invroot(np.einsum('ikjk->ij',j0.reshape((3,)*4)))
    j = tensor(h,eye(3)) @ j0 @ tensor(h,eye(3))
    ev, u = np.linalg.eigh(j)
    if ev.min()<=0: raise ArithmeticError("Choi rank")
    ks = [np.sqrt(x)*v.reshape(3, 3).T for x,v in zip(ev,u.T)]
    close(choi(ks), j)
    close(adjoint(ks,eye(3)), eye(3))
    close(gamma(j,3), j)
    f,d = gram(ks, basis(3))
    positive(gamma(f,9)-d)
    positive(f+gamma(f,9)-2*d)
    units = eye(9).reshape(9,3,3)
    f0, _ = gram(ks,units)
    def group(x):
        return x.reshape((3,)*6).transpose(0,2,1,3,5,4).reshape(27,27)
    close(group(f0), tensor(eye(3),j))
    invf = np.linalg.inv(filt)
    pull = tensor(invf, tensor(np.linalg.inv(h), invf))
    close(pull @ group(f0) @ pull, tensor(invf@invf, base))
    # Check the reshuffle and the two filter directions on a complex matrix.
    z = random_matrix(27,27)
    reshape = lambda z: z.reshape((3,)*6).transpose(1,3,4,5,0,2).reshape(27,27)
    hinv = tensor(np.linalg.inv(h), tensor(invf, invf))
    close(reshape(hinv @ z @ hinv), pull @ reshape(z) @ pull)
    close(reshape(z @ tensor(q,eye(3))), tensor(eye(3),q) @ reshape(z))
    print("Filtered Tiles: full Choi rank, PPT, W positivity, and reshuffle passed.")


if __name__ == "__main__":
    damping(.5)
    damping(.8)
    filter_test()
    tiles()
