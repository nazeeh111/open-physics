"""Independent finite tests of the extension map and the qubit flag exponents."""
import os
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"
import itertools as it
from math import comb, log, sqrt
import numpy as np

if not __debug__:
    raise RuntimeError("Run this file with assertions enabled.")


def nodes(L):
    j = np.arange(2*L)
    theta = (2*j+1)*np.pi/(2*L)
    c = (-1.)**j / (4*L*np.sin(theta/2)**2)
    modes = np.arange(-L, L+1)
    residual = np.exp(1j*np.outer(modes, theta)) @ c - 1j*modes
    assert np.max(np.abs(residual)) < 2e-10
    return theta, abs(c)/L


def partial_transpose(matrix, dims, selected):
    k = len(dims)
    perm = list(range(2*k))
    for j in selected:
        perm[j], perm[j+k] = perm[j+k], perm[j]
    return matrix.reshape(dims*2).transpose(perm).reshape(matrix.shape)


def local_test(d, L, epsilon):
    theta, w = nodes(L)
    u = np.cos(theta)**2
    v = np.sin(theta)**2
    T = np.sum(w/v)
    C = epsilon+2*d**2*(d+1)/epsilon
    N = (d+1)**L
    dim = [d]+[d+1]*L
    # Use the occupation basis to integrate the complex unit sphere exactly.
    words = list(it.product(range(d+1), repeat=L))
    groups = {}
    for i, x in enumerate(words):
        groups.setdefault(tuple(x.count(a) for a in range(d+1)), []).append(i)
    R = np.zeros((N, N))
    for counts, ids in groups.items():
        r = L-counts[0]
        eig = comb(L, r)*np.sum((w/v)*u**(L-r)*v**r)/comb(d+r-1, r)
        R[np.ix_(ids, ids)] = eig/len(ids)
    assert abs(np.trace(R)-T) < 1e-10
    J = np.zeros((d, N))
    for j in range(d):
        for p in range(L):
            J[j, (j+1)*(d+1)**p] = 1/np.sqrt(L)
    def rank(x):
        return np.outer(x.reshape(-1), x.reshape(-1))
    pad = epsilon/L*R
    pad[0, 0] += C*L
    choi = rank(J) + np.kron(np.eye(d), pad)
    # Independent one-copy marginal calculation from the Choi matrix.
    reduced = np.trace(choi.reshape(d*(d+1), -1, d*(d+1), N//(d+1)), axis1=1, axis2=3)
    E = np.eye(d+1)[1:, :]
    b = 1-1/L+epsilon*(T-1)/L+C*L
    expected = rank(E)/L+np.kron(np.eye(d), np.diag([b]+[epsilon/(d*L)]*d))
    assert np.max(abs(reduced-expected)) < 1e-10
    least = 0
    for mask in it.product([False, True], repeat=L):
        S = [j+1 for j, f in enumerate(mask) if f]
        # Remove the same-side co-completely-positive summand in the theorem.
        neg = np.zeros_like(J)
        for j in range(d):
            for p in S:
                neg[j, (j+1)*(d+1)**(L-p)] = 1/np.sqrt(L)
        cp = partial_transpose(choi, dim, S)-partial_transpose(rank(neg), dim, [0])
        assert np.max(abs(cp-cp.T)) < 1e-12
        least = min(least, np.linalg.eigvalsh(cp)[0])
    assert least > -1e-10
    print(f"d={d}, L={L}, all {2**L} transpose subsets. Minimum residual Choi eigenvalue {least:.3g}")


def flag_test():
    t = 10127/15000
    q, r = (1-t)/2, (1+t)/2
    D, C = (r-q)*log(r/q), r*log(r/q)
    print(f"t={t:.12f}, D={D:.12f}, D/4={D/4:.12f}, D/2={D/2:.12f}")
    for metric in (1, t, .25):
        a, b = (1+metric**2)/4, (1-metric**2)/4
        K = np.array([[a,b],[b,a]])
        z = (sqrt((t*b)**2+4*r*q*a*a)-t*b)/(2*r*a)
        M = np.diag([1/sqrt(r),1/sqrt(q)])
        lam = np.linalg.eigvalsh(M@K@M)[-1]
        Cw = log(lam)+2*q*log(z)-log(a*(1+z*z)+2*b*z)
        assert Cw >= D-1e-12
        if metric == 1:
            assert abs(Cw-C) < 1e-12
        print(f"metric={metric:.9f}, Cw={Cw:.12f}, equal order limit={Cw*D/(2*(Cw+D)):.12f}")
        # Check the product law and the simple common bound by direct enumeration.
        factor = np.array([[1+metric,1-metric],[1-metric,1+metric]])/2
        for m in range(2,9):
            noisy, law, f = np.ones((1,1)), np.ones((1,1)), np.ones(1)
            for _ in range(m):
                noisy, law, f = np.kron(noisy,factor), np.kron(law,K),np.kron(f,[q/r,1])
            H = np.array([i.bit_count() <= m*(q+.025) for i in range(2**m)],dtype=float)
            normH = np.mean((noisy@H)**2)
            assert abs(normH-H@law@H) < 1e-13
            vals = np.array([r**(m-i.bit_count())*q**i.bit_count() for i in range(2**m)])
            g = normH*(vals@f**2)/np.mean((noisy@f)**2)
            assert log(g) <= -m*(t-.05)*log(r/q)+1e-12
    # Compute actual tails and ranks, independent of the exponential estimates.
    def tails(n, delta):
        cutoff = int(n*(q+delta))
        weights = [1]
        for j in range(n):
            weights.append(weights[-1]*(n-j)//(j+1))
        rank = sum(weights[:cutoff+1])
        masses = np.array([log(w)+j*log(q)+(n-j)*log(r) for j,w in enumerate(weights)])
        missed = np.logaddexp.reduce(masses[cutoff+1:])
        other = np.logaddexp.reduce(masses[n-cutoff:])
        return missed, other, log(rank)
    delta, rate = .025, .275
    for m in (500, 1000, 2000, 4000):
        M = int(m*D/(C+D))
        N = m-M
        missedM, _, rankM = tails(M, delta)
        missedN, other, _ = tails(N, delta)
        wrong = other+2*rate*m
        vacuum = rankM+M*log(q)+2*rate*m
        assert max(missedM,missedN,wrong,vacuum)<0
        print(f"m={m}, normalized log errors", *(round(z/m,6) for z in (missedM,missedN,wrong,vacuum,wrong+vacuum)))
    # Degree six uses a normalized sum of Z flags and a degree-five centered power.
    for n in (50, 100, 200, 400):
        vals = np.arange(n+1)
        weights = np.array([comb(n,j) for j in vals],dtype=float)
        probs = weights*q**vals*r**(n-vals)
        meansq = n*t*t
        moment = probs@((n-2*vals)**2/n)
        assert abs(moment-meansq-(1-t*t)) < 1e-8
        centered10 = (1-2*vals/n-t)**10
        ratio = (probs@centered10)/(weights@centered10*2.**-n)
        assert 0<ratio*n**5<5e4
        print(f"n={n}, degree-one matched ratio={moment/meansq:.6f}, n^5 times empty second moment={ratio*n**5:.3f}")


def adjoint(X):
    return X.conj().T


def metric_data(d, rng):
    """Three label subspaces with a dense complex metric across the labels."""
    m = d*(d+1)+1
    size = 3*d*m
    Z = rng.normal(size=(size,size))+1j*rng.normal(size=(size,size))
    U, _ = np.linalg.qr(Z)
    G = (U*np.geomspace(1., 1.e-6, size)) @ adjoint(U)
    records = []
    for h in range(3):
        window = slice(h*d*m,(h+1)*d*m)
        val, vec = np.linalg.eigh(G[window,window])
        constraints = adjoint(vec[:, -d:]).reshape(d*d,m)
        _, _, vh = np.linalg.svd(constraints,full_matrices=True)
        w = adjoint(vh)[:,-1]
        assert np.linalg.norm(constraints@w)<1e-10
        records.append((val[-d-1],w,vec[:,-d-1:]*np.sqrt(val[-d-1]/val[-d-1:])))
    return d, m, G, records


def balance(data, common, helper):
    d,m,G,records = data
    a,w,_ = records[common]
    b,_,Z = records[helper]
    assert a <= b
    U = np.zeros((3*d*m,d+1),dtype=complex)
    V = np.zeros_like(U)
    U[common*d*m:(common+1)*d*m,:d] = np.kron(np.eye(d),w[:,None])
    V[helper*d*m:(helper+1)*d*m,:] = Z
    R = adjoint(V)@G@U/b
    U0 = U - V@R
    s,W = np.linalg.eigh(np.eye(d+1)-adjoint(U0)@G@U0/b)
    assert min(s)>-1e-10
    out = U0 + (V@W*np.sqrt(np.maximum(s,0))) @ adjoint(W)
    assert np.linalg.norm(adjoint(out)@G@out/b-np.eye(d+1)) < 1e-9
    assert np.linalg.norm(out[helper*d*m:(helper+1)*d*m],2) <= 2+1e-10
    return out.reshape(3,d,m,d+1), int(np.argmax(abs(w)))


def binomial(n,p):
    return np.array([comb(n,i)*p**i*(1-p)**(n-i) for i in range(n+1)])


def tag_probabilities(t, m):
    """The labels 000, 110 and 101 have all pair distances 2m after repetition."""
    p = (1-t)/2
    agree, differ = binomial(m,p), binomial(m,1-p)
    cap = int(2*m*(p+.12))
    k = cap-np.arange(m+1)
    def cdf(prob):
        return np.where(k<0,0.,np.cumsum(prob)[np.clip(k,0,m)])
    good = agree @ (cdf(agree)**2)
    bad = differ @ (cdf(differ)*cdf(agree))
    assert good+2*bad < 1+1.e-12
    return np.eye(3)*good+(1-np.eye(3))*bad


def aux_probabilities(t, selected, m=101):
    # Encode four bits by repetition, then use a deterministic valid label.
    p = (1-t)/2
    wrong = binomial(m,p)[m//2+1:].sum()
    weights = np.zeros(13)
    for word in range(16):
        k = (selected^word).bit_count()
        weights[min(word,12)] += wrong**k*(1-wrong)**(4-k)
    return weights


def extension_weight(d, L, epsilon):
    theta, w = nodes(L)
    T = np.sum(w/np.sin(theta)**2)
    M = epsilon+2*d*d*(d+1)/epsilon
    return L*(1-1/L+epsilon*(T-1)/L+M*L)


def metric_and_channel_test():
    rng = np.random.default_rng(10127)
    for trial in range(4):
        a,b = metric_data(3,rng), metric_data(2,rng)
        i,j,k = next((i,j,k) for i,j,k in it.permutations(range(3))
                     if a[-1][i][0] <= a[-1][j][0] and b[-1][i][0] <= b[-1][k][0])
        A, z = balance(a,i,j)
        B, _ = balance(b,i,k)
        A = A/a[-1][i][1][z]
        assert np.max(abs(A[i,:,z,:]-np.eye(3,4))) < 1.e-12
        if trial != 0:
            continue
        pauli = np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]])
        eps = .01
        # A product test on one qubit. At the target its sign is positive.
        # At t=.82 the same ordinary test is a genuine negative control.
        x = np.array([1,-1j,0,0])/sqrt(2)
        y = np.array([1,0,0])
        def project(vector):
            return np.outer(vector,vector.conj())
        test_a = [(1.,x)]+[(eps/3.,u) for u in np.eye(4)[:3]]
        test_b = project(y)+eps/2*np.diag([1.,1.,0.])
        full_a = test_a+[(extension_weight(3,3,eps),np.eye(4)[3])]
        full_b = test_b+extension_weight(2,4,eps)*np.diag([0.,0.,1.])
        # Trace out the unused register after the metric correction. Different
        # primary words have no cross terms against diagonal flag observables.
        states = np.einsum('himu,uv,hjmv->hij',B,full_b,B.conj())
        for t in (10127/15000,.82):
            def noisy(X):
                return t*X+(1-t)*np.trace(X)*np.eye(2)/2
            def square(Z):
                return noisy(adjoint(Z)@Z+Z@adjoint(Z))
            def at_seed():
                total = 0
                for weight,v in test_a:
                    Z = np.einsum('p,pij->ij',v[:3],pauli)
                    U = noisy(Z)
                    total += weight*np.trace((square(Z)-2*adjoint(U)@U)@test_b[:2,:2])
                return total.real
            def physical(m):
                probs = tag_probabilities(t,m)
                aux = aux_probabilities(t,z)
                total = 0.
                for weight,v in full_a:
                    data = np.einsum('apzu,u,pij->azij',A,v,pauli)
                    for h in (i,k):
                        first = np.zeros((2,2),complex)
                        second = np.zeros_like(first)
                        for g in (i,j):
                            for u in range(13):
                                w = probs[h,g]*aux[u]
                                first += w*noisy(data[g,u])
                                second += w*square(data[g,u])
                        total += weight*np.trace((second-2*adjoint(first)@first)@states[h])
                assert abs(total.imag)<1.e-4*(1+abs(total))
                return total.real
            seed = at_seed()
            long_score = physical(300)
            short_score = physical(3)
            assert abs(seed-long_score)<1.e-4
            assert (seed<0)==(t>.8)
            assert short_score>1 and long_score<1
            print(f"Metric transfer t={t:.9f}. Seed {seed:.7f}, long flags {long_score:.7f}, "
                  f"short flags {short_score:.3g}.")
    print("Complex metric balance and transfer checks passed.")


if __name__ == "__main__":
    for n in range(1, 100):
        nodes(n)
    for d, n in [(2,1),(2,2),(2,3),(2,4),(3,2),(3,3)]:
        local_test(d,n,.2)
    flag_test()
    metric_and_channel_test()
