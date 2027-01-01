"""Finite complex matrix tests for the proofs in main.tex.

Run with python3.13 -B numerical.py. Requires NumPy.
The seed fixes the test generation. No external data are used.
"""
from itertools import product, permutations
import math
import numpy as np

if not __debug__:
    raise SystemExit("Run without Python optimization to enable checks.")

rng = np.random.default_rng(491727)
t = 10127/15000
tol = 2e-10


def complex_array(*shape):
    return rng.standard_normal(shape) + 1j*rng.standard_normal(shape)


def unitary(d):
    return np.linalg.qr(complex_array(d,d))[0]


def vector(d):
    x = complex_array(d)
    return x/np.linalg.norm(x)


def pure(v):
    return np.outer(v,v.conj())


def kron_all(matrices):
    out = np.array([[1.]])
    for m in matrices:
        out = np.kron(out,m)
    return out


def local_map(X,i,operation):
    """Apply one single-site superoperator without building a large matrix."""
    n = (len(X)-1).bit_length()
    B = X.reshape((2,)*(2*n))
    B = np.moveaxis(B,[i,i+n],[0,1])
    return np.moveaxis(operation(B),[0,1],[i,i+n]).reshape(X.shape)


def depolarize(X,retentions):
    out = X
    for i,v in enumerate(retentions):
        def site(B):
            return v*B + (1-v)*np.multiply.outer(np.eye(2)/2,B.trace(axis1=0,axis2=1))
        out = local_map(out,i,site)
    return out


def channel(X):
    return depolarize(X,[t]*((len(X)-1).bit_length()))


def norm(X):
    return np.linalg.norm(X,2)


def matrix_polynomial(z,g,w):
    """The tensor formula using the one-qubit linear map in the paper."""
    def site(B):
        out = np.empty_like(B)
        out[0,0] = B[0,0]
        out[1,0] = (1-w)/math.sqrt(g)*B[1,0]
        out[0,1] = (1-w)/math.sqrt(g)*B[0,1]
        out[1,1] = w*B[0,0]+(1-w)/g*B[1,1]
        return out
    out = pure(z).astype(complex)
    for i in range((len(z)-1).bit_length()):
        out = local_map(out,i,site)
    return out


def subset_tests(z,g):
    """Construct each O_S directly by selecting words supported on S."""
    d = len(z)
    n = (d-1).bit_length()
    words = list(product([0,1],repeat=n))
    v = z*np.array([g**(-sum(word)/2) for word in words])
    tests = []
    for mask in words:
        chosen = [j for j,word in enumerate(words)
                  if all(not a or b for a,b in zip(word,mask))]
        mat = pure(v[chosen])
        unused = n-sum(mask)
        local = np.kron(mat,np.eye(2**unused))
        order = sorted(range(n),key=lambda j:-mask[j])
        inv = list(np.argsort(order))
        full = local.reshape((2,)*(2*n)).transpose(inv+[j+n for j in inv])
        tests.append((mask,full.reshape((d,d))))
    return tests


def subset_average(tests,w):
    return sum(w**(len(S)-sum(S))*(1-w)**sum(S)*O for S,O in tests)


def channel_checks():
    count = 0
    max_residual = 0.
    for n in range(1,6):
        d = 2**n
        wt = np.array([j.bit_count() for j in range(d)])
        for trial in range(10):
            U = unitary(d)
            W = U[:,:d//2]@U[:,d//2:].conj().T
            assert norm(W@W) < tol
            assert norm(W@W.conj().T+W.conj().T@W-np.eye(d)) < tol
            A = channel(W)
            y = np.linalg.svd(A)[2][0].conj() if trial%2 else vector(d)
            s = norm(A@y)
            x = A@y/s
            delta = 1-s*s
            J = np.stack([x,y],axis=1)
            z = (5.**(-wt/2))*y
            z /= norm(z)
            tests = subset_tests(z,5)
            h = np.vdot(y,5.**(-wt)*y).real
            B0 = J.conj().T@subset_average(tests,0)@J
            assert abs(B0[1,1]-h)<tol
            assert abs(np.linalg.det(B0))<tol
            H = 2*B0/np.trace(B0)-np.eye(2)
            assert norm(H@H-np.eye(2))<tol
            assert h <= 2*(10*delta)**(1/25)+tol

            for w in (t,.88,.97,1.,0.,-3/7,2/7+5j/7,.38-.56j,.65+.12j):
                B = subset_average(tests,w)
                residual = norm(B-matrix_polynomial(z,5,w))
                max_residual = max(max_residual,residual)
                assert residual < tol
                assert norm(B) <= 1+tol
                scalar = np.trace(H@J.conj().T@B@J)
                assert abs(scalar)<=2+tol
                if np.isreal(w) and t<=w<=1:
                    conditional_mean = np.zeros_like(W)
                    errors = np.zeros(4)
                    for mask,_ in tests:
                        C = depolarize(W,[0 if p else t/w for p in mask])
                        q = w**(n-sum(mask))*(1-w)**sum(mask)
                        conditional_mean += q*C
                        errors += q*np.array([norm(v)**2 for v in
                            (C@y-x,C.conj().T@x-y,C.conj().T@y,C@x)])
                    assert norm(conditional_mean-A)<tol
                    assert max(errors)<=2*(1-s)+tol
                    assert abs(scalar)<=2*math.sqrt(10*delta)+tol
            count += 1
    print(f"{count} matrix and subset tests passed through five qubits. "
          f"Maximum polynomial discrepancy {max_residual:.2g}.")


def packing_checks():
    for theta,r,g in [(.9,.725,80),(.95,.84,64)]:
        for n in range(1,5):
            d = 2**n
            y = vector(d)
            wt = np.array([j.bit_count() for j in range(d)])
            centers = [[unitary(2) for _ in range(n)] for _ in range(5)]
            K = np.array([[math.prod(theta+(1-theta)*abs(np.vdot(v[:,0],w[:,0]))
                            for v,w in zip(vs,ws)) for vs in centers] for ws in centers])
            p = rng.uniform(.4,1,size=len(K))
            p /= norm(np.diag(np.sqrt(p))@K@np.diag(np.sqrt(p)))
            Rsum = np.zeros((d,d),complex)
            coeff = np.exp(1j*rng.uniform(0,2*math.pi,size=len(K)))
            all_tests = []
            for us,weight in zip(centers,p):
                U = kron_all(us)
                z = (g**(-wt/2))*(U.conj().T@y)
                z /= norm(z)
                Rsum += weight*U@np.diag(theta**(2*wt))@U.conj().T
                tests = subset_tests(z,g)
                all_tests.append([(mask,U@O@U.conj().T) for mask,O in tests])
                Dinv = np.diag(theta**(-wt))
                for w in (-r,1j*r,r,.4*r-.8j*r):
                    assert norm(Dinv@subset_average(tests,w)@Dinv)<=1+tol
            assert norm(Rsum)<=1+tol
            for w in (t,r):
                L = np.zeros((d,d),complex)
                R = np.zeros_like(L)
                for family in zip(*all_tests):
                    B = sum(c*weight*O for c,weight,(_,O) in zip(coeff,p,family))
                    mask = family[0][0]
                    prob = w**(n-sum(mask))*(1-w)**sum(mask)
                    L += prob*B.conj().T@B
                    R += prob*B@B.conj().T
                assert max(norm(L),norm(R))<=1+tol
    print("Both packing rows passed for nonorthogonal centers and complex coefficients.")


def encoder_checks():
    for n in range(1,5):
        d = 2**n
        enc = np.linalg.qr(complex_array(2*d,2))[0].reshape(2,d,2)
        dec = np.linalg.qr(complex_array(2*d,d))[0].reshape(d,2,d)
        def encode(B):
            return sum(e@B@e.conj().T for e in enc)
        def decode(B):
            return sum(e@B@e.conj().T for e in dec)
        basis = np.eye(2)
        blocks = [[encode(np.outer(u,v)) for v in basis] for u in basis]
        logical = [[decode(channel(B)) for B in row] for row in blocks]
        Fbell = sum(logical[i][j][i,j] for i in range(2) for j in range(2)).real/4
        W = sum(e.conj().T@np.outer(basis[1],basis[0])@e for e in dec)
        A = channel(W)
        cross = np.trace(A@blocks[0][1])
        cost = np.trace(blocks[0][0]@A.conj().T@A).real
        assert np.allclose(cross,logical[0][1][0,1])
        assert 2*Fbell-1 <= abs(cross)+1e-10
        assert abs(cross)**2 <= cost+1e-10
        assert 1-cost <= 4*(1-Fbell)+1e-10
    print("Mixed encoder and decoder Bell overlap identities passed")


def entropy_checks():
    def average_entropy(z):
        n = (len(z)-1).bit_length()
        S = 0.
        for cut in range(1<<n):
            order = sorted(range(n),key=lambda i: (cut>>i)&1)
            M = z.reshape((2,)*n).transpose(order).reshape(-1,1<<cut.bit_count())
            vals = np.linalg.svd(M,compute_uv=False)**2
            vals = vals[vals>1e-15]
            S -= vals@np.log(vals)
        return S/len(z)

    def selected_branches(z):
        Z = z.reshape(2,-1)
        U,sv,_ = np.linalg.svd(Z,full_matrices=True)
        lam = sv[1]**2 if len(sv)>1 else 0.
        g = lam*(1-lam)
        F0 = average_entropy(z)
        best,states = -math.inf,None
        test_bases = [U]
        a,b = math.sqrt(1-lam),math.sqrt(lam)
        for phase in [1,-1,1j,-1j]:
            test_bases.append(U@np.array([[a,b],[-b*phase,a*phase]]))
        for basis in test_bases:
            out = basis.conj().T@Z
            vals = np.linalg.norm(out,axis=1)**2
            tilted = [(p,x/math.sqrt(p),i) for i,(x,p) in enumerate(zip(out,vals)) if p>1e-15]
            drop = F0-sum(p*average_entropy(z1) for p,z1,i in tilted)
            if drop>best:
                best,states = drop,tilted
        assert best >= 2*g/15-1e-10
        return states

    def expected_weight(z):
        if len(z)==1:
            return 0.
        states = selected_branches(z)
        return sum(p*(i+expected_weight(z1)) for p,z1,i in states)

    trials = []
    for n in range(2,6):
        trials.extend([vector(2**n),vector(2**n)])
        for select in ([0,2**n-1],[1<<i for i in range(n)],[0]):
            v = np.zeros(2**n,complex)
            v[select] = 1/math.sqrt(len(select))
            trials.append(v)
    for z in trials:
        assert expected_weight(z) <= 15*average_entropy(z)+1e-10
    print("Adaptive entropy decrement passed on product, GHZ, W and random inputs")

    # Treat the last qubit as a purifier. Enumerate all 3! orders and both
    # sides of all cuts. Check the entire construction before Jensen.
    g = 5
    def reduce(z, keep):
        n = (len(z)-1).bit_length()
        order = list(keep)+[i for i in range(n) if i not in keep]
        mat = z.reshape((2,)*n).transpose(order).reshape(2**len(keep),-1)
        return mat@mat.conj().T
    def center(z):
        keep = range((len(z)-1).bit_length()-1)
        k = 0.
        factors = []
        for i in keep:
            val,U = np.linalg.eigh(reduce(z,[i]))
            k += val[0]
            factors.append(U@np.diag([1/g,1])@U.conj().T)
        return k,kron_all(factors)
    for z in (vector(16),np.kron(vector(8),vector(2)),trials[14]):
        F0 = average_entropy(z)
        data = {}
        for perm in permutations(range(3)):
            x = z.reshape((2,)*4).transpose(perm+(3,)).ravel()
            states = [(1.,x)]
            for j in range(4):
                tail = perm[j:]
                dim = 2**len(tail)
                m = np.zeros((dim,dim),complex)
                R = np.zeros_like(m)
                K = 0.
                for prob,s in states:
                    order = tuple(np.argsort(tail))+(len(tail),)
                    s = s.reshape((2,)*len(order)).transpose(order).ravel()
                    k,Rs = center(s)
                    R += prob*Rs
                    K += prob*k
                    m += prob*reduce(s,list(range(len(tail))))
                key = tuple(sorted(tail))
                assert np.allclose(m,reduce(z,key))
                data.setdefault(key,[]).append((K,R))
                if tail:
                    states = [(prob*p,s1) for prob,s in states for p,s1,i in selected_branches(s)]
        data = {k:(np.mean([b[0] for b in v]),np.mean([b[1] for b in v],axis=0)) for k,v in data.items()}
        def comp(I):
            return tuple(i for i in range(3) if i not in I)
        best = min(data,key=lambda k: data[k][0]+data[comp(k)][0])
        A,B = best,comp(best)
        assert data[A][0]+data[B][0] <= 30*F0+1e-10
        R = np.kron(data[A][1],data[B][1])
        weights,U = np.linalg.eigh(R)
        cost = -(U.conj().T@reduce(z,A+B)@U).diagonal().real@np.log(weights)
        assert cost <= (4+30*math.log(g))*F0+1e-10
    print("Conditional ensembles and joint product logarithm passed for pure and mixed inputs")



def circuit_checks():
    # Two physical outputs and two ancillas. The first two projectors have
    # both physical sites in their support. Each of the last two acts only
    # on the ancillas. Enumerate independent site and test marks.
    U = np.kron(unitary(4),unitary(4))
    generators = []
    for i in range(4):
        seed = kron_all([np.diag([1,0]) if j==i else np.eye(2) for j in range(4)])
        generators.append(U@seed@U.conj().T)
    mark = 1-math.sqrt(t)
    mean = np.zeros((16,16),complex)
    for bits in product([0,1],repeat=8):
        q = mark**sum(bits)*(1-mark)**(8-sum(bits))
        sites = [bits[0]|bits[2],bits[1]|bits[3]]
        selected = [a&b for a,b in zip(bits[::2],bits[1::2])]
        assert not any(selected[:2]) or all(sites)
        effect = np.eye(16)
        for choose,P in zip(selected,generators):
            if choose:
                effect = effect@P
        mean += q*effect
    for w in [1-mark**2,0,1,-1,.7+.6j]:
        B = np.eye(16)
        for P in generators:
            B = B@(w*np.eye(16)+(1-w)*P)
        assert norm(B)<=1+tol
        if w==0:
            assert norm(B-pure(U[:,0]))<tol
        if w==1-mark**2:
            assert norm(B-mean)<tol
    print("Circuit selection probabilities and preparation projector passed.")


if __name__ == "__main__":
    channel_checks()
    encoder_checks()
    packing_checks()
    entropy_checks()
    circuit_checks()
