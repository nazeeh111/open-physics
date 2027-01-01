"""Run the Pauli channel directly, then compare with the proof's decompositions."""
import itertools
import math
from pathlib import Path
import re
import numpy as np


I, X, Z = np.eye(2), np.array([[0, 1], [1, 0]]), np.diag([1., -1.])
RNG = np.random.default_rng(20270101)


def trace(matrix):
    return np.trace(matrix).real


def entropy(state):
    eig = np.maximum(np.linalg.eigvalsh(state), 1e-300)
    return -np.dot(eig, np.log(eig))


def tensor(matrices):
    out = np.array([[1.]])
    for matrix in matrices:
        out = np.kron(out, matrix)
    return out


def subset_products(factors):
    """The first tensor factor corresponds to the most significant bit."""
    return np.array([math.prod(x for x, flag in zip(factors, bits) if flag)
                     for bits in itertools.product((0, 1), repeat=len(factors))])


def purification(size, mode):
    rank = 3 if mode == 'rank3' and size > 2 else 2
    if mode == 'sparse':
        state = np.zeros((size, rank), complex)
        state[0, 0] = state[-1, 1] = 1/math.sqrt(2)
        return state
    state = RNG.normal(size=(size, rank)) + 1j*RNG.normal(size=(size, rank))
    if mode == 'uneven':
        state *= np.geomspace(1, 1e-4, size)[:, None]
        return state / np.linalg.norm(state)
    return np.linalg.qr(state)[0] / math.sqrt(rank)


def physical_output(source, q, b):
    """Explicitly sum the 3^n independent errors on the singular face."""
    probabilities = np.column_stack(((1-q+b)/2, (1-q-b)/2, q))
    output = np.zeros((source.size, source.size), complex)
    for error in itertools.product(range(3), repeat=len(q)):
        amplitude = tensor([(I, Z, X)[j] for j in error]) @ source
        prob = math.prod(probabilities[a, j] for a, j in enumerate(error))
        output += prob * np.outer(amplitude, amplitude.conj())
    return output


def sample(q, b, mode):
    n = len(q)
    size, h, p = 2**n, sum(q), 1-q
    source = purification(size, mode)
    rank = source.shape[1]
    r = np.linalg.norm(source, axis=1)**2
    E = source / np.where(r > 0, np.sqrt(r), 1.)[:, None]
    E[r == 0, 0] = 1.
    delta = np.maximum(0, 1-np.abs(E @ E.conj().T)**2)
    A = physical_output(source, q, b)
    witness = np.zeros_like(source)
    witness[:, 0], witness[:, 1] = source[:, 1].conj(), -source[:, 0].conj()
    assert np.linalg.norm(A @ witness.ravel()) < 1e-12

    def partial(matrix):
        return matrix.reshape(size, rank, size, rank).trace(axis1=1, axis2=3)

    B = partial(A)
    d = B.diagonal().real
    Bi = np.linalg.inv(B)
    diff = np.bitwise_xor.outer(np.arange(size), np.arange(size))
    dist = np.vectorize(int.bit_count, otypes=[int])(diff.astype(object))
    assert np.min(d) > 0
    retained = np.prod(1-(2*b*b+4*q*q)/p**2)
    for y in range(size):
        lower = retained*np.diag(d*4.**(-dist[:, y]))
        assert np.linalg.eigvalsh(B-lower)[0] > -1e-12
    assert np.max(d*Bi.diagonal().real) <= 1/retained+1e-10
    blocks = [slice(i*rank, (i+1)*rank) for i in range(size)]
    DA, Q, sigma = [np.zeros_like(A) for _ in range(3)]
    tau = JM = 0.
    M = 1/math.sqrt(h)
    for x, ix in enumerate(blocks):
        DA[ix, ix] = A[ix, ix]
        sigma[ix, ix] = A[ix, ix]/d[x]
        eig, basis = np.linalg.eigh(sigma[ix, ix])
        Q[ix, ix] = np.outer(basis[:, -1], basis[:, -1].conj())
        tau += d[x]*sum(eig[:-1])
        JM += d[x]*sum(eig*np.log((1+M)/(1+M*eig)))
    assert JM >= 0.125*tau-1e-12
    v, clean = subset_products(q), np.prod(p)
    for k in range(1, n+1):
        Ik = np.sum(np.minimum.outer(r, r)*delta*(dist == k)*v[diff])
        if k == 1:
            assert Ik*np.log1p(M) <= 16*JM/clean+1e-12
        else:
            assert Ik <= 4*h**(k//2)*tau/clean+1e-12

    # Reconstruct A by the flip mask factorization and separate the two
    # terms with a shared reference line on each group of unflipped bits.
    C0, Ao, second = [np.zeros_like(A) for _ in range(3)]
    first, split_data = {}, {}
    lam = b/p
    weights = clean*subset_products(q/p)
    ratios = subset_products(lam)
    for f, weight in enumerate(weights):
        m = f.bit_count()
        key = np.arange(size) & ~f
        groups, keys = np.unique(key, return_inverse=True)
        Vf = np.zeros((size*rank, len(groups)), complex)
        for x, ix in enumerate(blocks):
            Vf[ix, keys[x]] = source[x ^ f]
        Kf = ratios[diff[np.ix_(groups, groups)]]
        C0 += weight*Vf @ Vf.conj().T
        Ao += weight*Vf @ (Kf-np.eye(len(groups))) @ Vf.conj().T
        lines = {}
        for g in groups:
            group = source[key == g]
            mat = group.T @ group.conj()
            _, basis = np.linalg.eigh(mat)
            lines[g] = np.outer(basis[:, -1], basis[:, -1].conj())
            for i in range(size):
                D = key[i] ^ g
                if D:
                    mk = (m, int(D).bit_count())
                    miss = max(0., 1-np.vdot(E[i], lines[g]@E[i]).real)
                    split_data.setdefault(mk, []).append(
                        (weight*ratios[D]**2*miss, trace(mat), r[i]))
        for x, ix in enumerate(blocks):
            for y, iy in enumerate(blocks):
                D = key[x] ^ key[y]
                if D == 0:
                    continue
                i, j = x ^ f, y ^ f
                mk = m, int(D).bit_count()
                if mk not in first:
                    first[mk] = np.zeros_like(A)
                block = weight*ratios[D]*np.outer(source[i], source[j].conj())
                line = lines[key[y]]
                first[mk][ix, iy] += (np.eye(rank)-line) @ block
                second[ix, iy] += line @ block-np.trace(block)*Q[iy, iy]
    assert np.allclose(C0+Ao, A, rtol=0, atol=1e-12)
    DB = np.kron(np.diag(d), np.eye(rank))
    B0 = np.kron(B, np.eye(rank))
    Binv = np.kron(Bi, np.eye(rank))
    Ad = C0-DA
    Hd = Ad-np.kron(partial(Ad), np.eye(rank))@Q
    Ho = Ao-np.kron(partial(Ao), np.eye(rank))@Q
    assert np.allclose(sum(first.values())+second, Ho, rtol=0, atol=1e-12)

    def left_norm(Y):
        return trace(Y.conj().T @ Binv @ Y)

    eigsA, VA = np.linalg.eigh(A)
    eigsB, VB = np.linalg.eigh(B0)
    p_variance = np.prod(1/(1-lam**2))-1
    assert left_norm(second) <= 4*p_variance*(1+np.prod(p/(1-2*q)))*tau+1e-11
    z, z2 = np.prod(1+4*q/p)-1, np.prod(1+4*(q/p)**2)-1
    assert left_norm(Hd) <= 4*tau*(z/clean+z2)/retained + 1e-11
    max_gap = 0.
    for t in [0.003, 0.3, 2., 100.]:
        def inverse_norm(Y):
            work = VB.conj().T @ Y @ VA
            return np.sum(np.abs(work)**2 /
                          (eigsB[:, None]+t*np.maximum(0, eigsA)[None, :]))

        for (m, k), Y in first.items():
            cost = max(4**(m+k)/retained, 2**k*np.prod((1+lam**2)/(1-lam**2)))
            rhs = sum(weight*min(mass, ri/t) for weight, mass, ri in split_data[m, k])
            assert inverse_norm(Y) <= cost*rhs+1e-10
        alpha = 1/(1+t)
        eye = np.eye(size*rank)
        D = np.linalg.inv(eye+t*sigma)
        Zt = sigma @ D
        U, W = D-alpha*eye, Zt-alpha*Q
        psi = U@(A-DA)-(B0-DB)@W+alpha*(Hd+Ho)
        assert np.allclose(psi, A-B0@Zt-t*Zt@A, rtol=0, atol=1e-11)
        Jt = alpha-trace(DA@Zt)
        assert trace(U@U@A)/t <= Jt+1e-10
        assert inverse_norm(U@Ao) <= p_variance*Jt+1e-11
        assert left_norm(U@Ad) <= 2*z*tau/retained+1e-11
        assert abs(inverse_norm(psi)-(inverse_norm(A)-trace(DA@Zt))) < 1e-8
        max_gap = max(max_gap, inverse_norm(psi)/(Jt+1e-15))
    ic = entropy(B)-entropy(A)
    assert ic < 0
    return ic, max_gap


def curve():
    """Verify all plotted nodes independently by trapezoidal integration."""
    text = Path(__file__).with_name('main.tex').read_text(encoding='utf-8')
    points = re.findall(r'\(([01]\.\d{2}),(-?\d+\.\d{4})\)', text)
    assert len(points) == 37
    u = np.arange(4001, dtype=float)/1000
    coeffs = 1/(1000*(1+u*u)*np.cosh(np.pi*u/2))
    coeffs[[0, -1]] *= .5
    for x, y in points:
        mu = float(x)
        z = math.exp(-2*mu)
        env = ((1+z)*math.log1p(z)+(1-z)*math.log1p(-z))/2
        rec = coeffs @ np.exp(-3.7*mu*(1+u*u))
        assert abs((env-rec)*1e6-float(y)) < 0.000051
        if x == '1.00':
            print(f'Expected flips 1, limiting gain {env-rec:.11f} nats.')


def repetitions(n):
    """Calculate the two words at finite length with c=q and K=7.4."""
    q = 1/n
    P = (1+math.sqrt(7.4*q)+q)/2
    j = np.arange(n+1)
    # Compute binomial weights by recurrence in logarithms, then normalize.
    logratio = math.log(P/(1-P))
    logw = np.r_[0., np.cumsum(np.log((n-j[:-1])/j[1:])+logratio)]
    weights = np.exp(logw-np.max(logw))
    weights /= sum(weights)
    z = (1-2*q/P)**j
    env = ((1+z)*np.log1p(z)+(1-z)*np.log(np.maximum(1-z, 1e-300)))/2
    rec = np.logaddexp(0., -(2*j-n)*logratio)
    return weights @ (env-rec)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled.')
    curve()
    for n in [1000, 10000, 100000]:
        gain = repetitions(n)
        assert gain > 0
        print(f'c=q, K=7.4, n=1/q={n}, finite gain {gain:.11f} nats.')
    rows = []
    for n in range(1, 5):
        for varying in (False, True):
            q = (np.linspace(0.001, 0.004, n) if varying else np.full(n, 0.002))
            signs = (-1.)**np.arange(n) if varying else 1.
            for K in (2., 2.001, 7.4):
                for mode in ('rank2', 'sparse', 'uneven', 'rank3'):
                    rows.append(sample(q, signs*np.sqrt(K*q), mode))
    print(f'{len(rows)} physical cases, {4*len(rows)} resolvent evaluations.')
    print(f'Largest coherent information {max(v for v, _ in rows):.8g} nats.')
    print(f'Largest pointwise residual to Jt ratio {max(v for _, v in rows):.6f}.')
    print('All numerical checks passed.')
