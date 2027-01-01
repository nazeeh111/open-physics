"""Finite matrix and variational checks. Requires NumPy."""
import cmath
import itertools
import math
import numpy as np
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("The checks require assertions to be enabled.")

rng = np.random.default_rng(260107)
positive_checks = []
p = 45381 / 60000
t = 40508 / 60000


def law(x):
    return (x, *((1 - x) / 3,) * 3)


def entropy(x, order=1):
    v = [s for s in law(x) if s > 0]
    if order == 1:
        return -sum(s * math.log2(s) for s in v)
    return math.log2(sum(s**order for s in v)) / (1 - order)


def div(x, y):
    return x * math.log2(x / y) + (1 - x) * math.log2((1 - x) / (1 - y))


def dim(shape):
    rows = [s + 3 - i for i, s in enumerate(shape)]
    vandermonde = math.prod(a - b for a, b in itertools.combinations(rows, 2))
    return (math.factorial(sum(shape)) * vandermonde
            // math.prod(math.factorial(r) for r in rows))


def logdim(shape):
    rows = [s + 3 - i for i, s in enumerate(shape)]
    return ((math.lgamma(sum(shape) + 1) - sum(math.lgamma(s + 1) for s in rows))
            / math.log(2) + sum(math.log2(a - b) for a, b in itertools.combinations(rows, 2)))


def schur_spaces(n):
    # Determine H as the total-spin raising kernel on balanced bit strings.
    h = n // 2
    basis = [i for i in range(2**n) if i.bit_count() == h]
    target = [i for i in range(2**n) if i.bit_count() == h - 1]
    raising = np.array([[(i ^ j).bit_count() == 1 for i in basis] for j in target], float)
    _, values, vh = np.linalg.svd(raising, full_matrices=True)
    assert np.min(values) > 1e-5
    H = np.zeros((2**n, len(basis) - len(target)))
    H[basis] = vh[len(target):].T
    d = H.shape[1]
    assert d == dim((h, h, 0, 0))
    central = np.zeros((d*d, d*d))
    for i, j in itertools.combinations(range(n), 2):
        bits = (1 << i) | (1 << j)
        perm = [x ^ bits if (x & bits).bit_count() == 1 else x for x in range(2**n)]
        trans = H.T @ H[perm]
        central += np.kron(trans, trans)
    # The full swap separates equal-content diagrams of opposite parity at n=6.
    central += np.eye(d*d).reshape(d, d, d, d).swapaxes(0, 1).reshape(d*d, d*d) / 4
    vals, vecs = np.linalg.eigh(central)
    spaces = {}
    for shape in itertools.combinations_with_replacement(range(n + 1), 4):
        if sum(shape) != n or len({x % 2 for x in shape}) != 1:
            continue
        shape = shape[::-1]
        contents = sum(s * (s - 1 - 2*i) for i, s in enumerate(shape)) / 2
        key = contents + (-1)**shape[-1] / 4
        U = vecs[:, abs(vals - key) < 1e-7]
        assert U.shape[1] == dim(shape)
        spaces[shape] = U
    assert sum(block.shape[1] for block in spaces.values()) == d*d
    return H, spaces


def site_swap_test(H, block, n, a):
    # Project only the first k swaps to access the entire polynomial by symmetry.
    d = H.shape[1]
    f = block.shape[1]
    coeff = []
    full = (H @ block.T.reshape(f, d, d) @ H.T).reshape(f, *([2]*(2*n)))
    for k in range(n+1):
        axes = list(range(2*n+1))
        for i in range(1, k+1):
            axes[i], axes[n+i] = axes[n+i], axes[i]
        coeff.append(np.sum(full * full.transpose(axes)) / f)
    m = n - 4*a
    for u, v in [(2., .5), (1.2-.3j, .6+.4j), (0., 1.)]:
        # u on the singlet, v on the triplet.
        actual = sum(math.comb(n, k) * coeff[k] * ((u+v)/2)**(n-k) * ((v-u)/2)**k
                     for k in range(n+1))
        L = m // 2
        expected = (u*v**3)**a * sum(
            math.comb(L, j) * (u*u-v*v)**j * (v*v)**(L-j)
            * (math.comb(2*j, j) / ((j+1)*4**j)) for j in range(L+1))
        assert abs(actual-expected) <= 2e-9 * max(abs(expected), 1), (actual, expected)


def finite_check(n, a):
    H, spaces = schur_spaces(n)
    d = H.shape[1]
    lam = (n-3*a, a, a, a)
    block = spaces[lam]
    f = block.shape[1]
    P = block @ block.T
    Pg = P.reshape(d, d, d, d).transpose(0, 3, 2, 1).reshape(d*d, d*d)
    L = P.reshape(d, d, d, d).transpose(0, 2, 1, 3).reshape(d*d, d*d)/math.sqrt(f)
    omega = Pg @ Pg / f
    assert np.linalg.norm(L @ L.T - omega) < 1e-10
    vals = np.linalg.eigvalsh(omega)
    assert abs(vals[-1] - f/d**2) < 1e-10
    W = {s: np.trace(U.T @ omega @ U) for s, U in spaces.items()}
    for s, U in spaces.items():
        assert np.linalg.norm(omega @ U - W[s]/U.shape[1] * U) < 1e-9
    for rank in sorted({1, 2, max(1, d//3), d-1, d}):
        rand = rng.standard_normal((d, rank)) + 1j * rng.standard_normal((d, rank))
        V = np.linalg.qr(rand)[0]
        J = V @ V.conjugate().T
        Q = np.kron(J, J.conjugate()) / rank**2
        lift = np.kron(J, np.eye(d))
        joint = d / (rank*f) * lift @ P @ lift
        right = np.trace(joint.reshape(d, d, d, d), axis1=0, axis2=2)
        assert abs(np.trace(joint) - 1) < 1e-9
        rhs_joint = rhs_right = 0
        for s, U in spaces.items():
            theta2 = d*d*W[s]/(f*U.shape[1])
            rhs_joint += theta2 * np.trace(U.T @ Q @ U)
            rhs_right += theta2 * np.linalg.norm(U.T @ J.ravel())**2/rank**2
        assert abs(np.linalg.norm(joint)**2 - rhs_joint) < 1e-9
        assert abs(np.linalg.norm(right)**2 - rhs_right) < 1e-9
    site_swap_test(H, block, n, a)
    print("Finite shell", n, a, "dim H", d, "rank", f, "all tests passed")


def target():
    a = 4873
    n = 60000
    m = n - 4*a
    ang = math.acos(2*t-1)
    v = (1-cmath.exp(1j*ang))/2
    u = (3+cmath.exp(1j*ang))/2
    assert abs(abs(u)**2/4 - p) < 1e-15
    z = v*v/(u*u)
    L = m//2
    term = 1.
    series = [term]
    for j in range(L):
        term *= (L-j)/(j+1) * (j+1.5)/(L-j-.5) * z
        series.append(term)
        if abs(term) < 1e-55:
            break
    correction = sum(series)
    assert abs(correction - (1-z)**(-1.5)) < 1e-4
    beta = (math.lgamma(L+.5)-math.lgamma(.5)-math.lgamma(L+2))/math.log(2)
    lower = beta+math.log2(abs(correction))+(n-3*a)*math.log2(abs(u))+3*a*math.log2(abs(v))
    upper = logdim((n//2, n//2, 0, 0)) - logdim((n-3*a, a, a, a))/2
    assert lower < upper and upper - lower < 30
    print("Target n=60000 trace witness and HS ceiling (log2)", lower, upper)
    print("Rate", 1-entropy(p)/2)
    A = math.sqrt(p)
    B = math.sqrt((1-p)/3)
    signs = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])
    expected = 2-math.log2(p)-2*(1-p)/math.log(2)
    phases = np.exp(2j*math.pi*np.arange(8192)/8192)
    for angles in [np.ones(3)]+[np.exp(2j*math.pi*rng.random(3)) for _ in range(20)]:
        lawvals = abs(A + B * (signs @ angles)[:,None] * phases)**2/4
        assert max(abs(lawvals.sum(axis=0)-1)) < 1e-12
        assert abs(-(lawvals*np.log2(lawvals)).sum()/len(phases)-expected) < 1e-12
    print("Entropy rate and right limit", expected, entropy((A+3*B)**2/4))
    s = math.sqrt((1-t*t)/(1+3*t*t))
    gap = -2*div(p, (1+3*s)/4) - math.log2((1+3*s*s)/2)
    assert .10398045552 < gap < .10398045554
    logC = (logdim((n//2, n//2, 0, 0))-n-logdim((n-3*a, a, a, a))
            -beta+n*entropy(p))
    assert 6123.73 < n*gap-2*logC < 6123.74
    print("Collision offset", gap, "finite lower bound", n*gap-2*logC)


def renyi_check():
    def y(x):
        return (math.sqrt(x)+math.sqrt(3*(1-x)))**2/4
    tex = Path(__file__).with_name("main.tex").read_text()
    graph = tex.split("plot coordinates {")[1].split("};")[0]
    points = [tuple(map(float,u)) for u in re.findall(r"\(([\d.]+),([\d.]+)\)", graph)]
    orders = [1.01,1.05,1.1,1.2,1.3,1.5,1.75,2.,2.5,3.,3.5,4.,5.,6.,7.,8.,10.,12.,16.,20.,32.,64.]
    assert len(points)==len(orders)+2
    assert points[0][0]==.5 and abs(points[0][1]-entropy(y(p)))<5.1e-8
    assert points[-1][0]==1 and abs(points[-1][1]-(2-entropy(p)))<5.1e-8
    assert abs(2-math.log2(p)-2*(1-p)/math.log(2)-1.6998488)<5.1e-8
    for a,(abscissa,ordinate) in zip(orders,points[1:-1]):
        assert abs(a/(1+a)-abscissa)<5.1e-7
        c = 2*a/(2*a-1)
        def value(x):
            # At high orders the minimum is extremely close to x=1/4.
            # Compute 1-y without subtracting almost equal numbers.
            tail = (2*(x-.25)/(math.sqrt(3*x)+math.sqrt(1-x)))**2
            moment = (1-tail)**(c/2)+3*(tail/3)**(c/2)
            return math.log2(moment)/(1-c/2) + a/(a-1)*div(p, x)
        # Local minimization, followed by an independent scan and interpolation tests.
        lo, hi = .25, p
        for _ in range(90):
            x, z = (2*lo+hi)/3, (lo+2*hi)/3
            if value(x) < value(z):
                hi = z
            else:
                lo = x
        x = min([.25, (lo+hi)/2, p], key=value)
        optimum = value(x)
        assert abs(optimum-ordinate)<5.1e-8, (a,optimum,ordinate)
        assert min(value(float(u)) for u in np.linspace(.25, p, 1001)) >= optimum-1e-10
        # A global floating-point cross-check, independent of unimodality.
        # The entropy term increases in x and the divergence term decreases.
        todo = [(.25, p)]
        while todo:
            left, right = todo.pop()
            lb = value(left) + a/(a-1)*(div(p, right)-div(p, left))
            if lb < optimum-2e-6:
                assert right-left > 1e-12, (a,left,right,lb,optimum)
                mid = (left+right)/2
                todo.extend([(left,mid),(mid,right)])
        sv = rng.random((20000,4))
        sv /= np.linalg.norm(sv,axis=1)[:,None]
        z = sv.sum(axis=1)/2
        A = (z+np.sqrt(3*(1-z*z)))/2
        B = (z-np.sqrt((1-z*z)/3))/2
        assert min((sv**c).sum(axis=1)-A**c-3*B**c) >= -1e-12
        if a in (1.1,1.5,2.,3.,10.):
            print("Renyi order", a, "x", round(x,10), "rate", round(optimum,10))
    print("All plotted coordinates passed")


def code_fixture(n=8, a=1):
    H, spaces = schur_spaces(n)
    d = H.shape[1]
    P = spaces[n-3*a,a,a,a]
    f = P.shape[1]
    K = P.T.reshape(f,d,d)*(d/f)**.5
    # The complementary map on matrix units.
    C = np.einsum('aij,bik->abjk',K,K).reshape(f*f,d*d)
    # Physical Pauli weights after embedding an abstract input matrix in H.
    I, X, Y, Z = np.eye(2), np.array([[0,1],[1,0]]), np.array([[0,-1j],[1j,0]]), np.diag([1,-1])
    change = np.array([I,X,Y,Z]).reshape(4,4).conjugate()/np.sqrt(2)
    weight = np.zeros((4,)*n, dtype=int)
    for i in range(n):
        weight += (np.arange(4)>0).reshape((1,)*i+(4,)+(1,)*(n-i-1))
    def weights(M):
        x = (H @ M @ H.T).reshape((2,)*(2*n))
        order = [j for pair in zip(range(n),range(n,2*n)) for j in pair]
        x = x.transpose(order).reshape((4,)*n)
        for _ in range(n):
            x = np.tensordot(x, change, axes=[0,1])
        return np.bincount(weight.ravel(), weights=abs(x.ravel())**2)
    # The finite Choi comparison constant from the first axis occupation.
    m = n-4*a
    L = m//2
    first_mass = math.comb(2*L,L)/(4**L*(L+1))
    occ = {}
    for mu,U in spaces.items():
        energy = weights(U[:,0].reshape(d,d))
        assert abs(energy.sum()-1) < 1e-9
        assert energy[:n-mu[0]].sum() < 1e-12 and energy[n-mu[0]] > 1e-9
        value = np.linalg.norm(C @ U[:,0])**2
        if n-mu[0] > 6*a:
            assert value < 1e-12
        assert np.linalg.norm(C.T @ (C @ U) - U * value) < 1e-9
        occ[mu] = value
    assert abs(sum(occ[mu]*U.shape[1] for mu,U in spaces.items())-d) < 1e-8
    code = np.linalg.qr(rng.normal(size=(d,3))+1j*rng.normal(size=(d,3)))[0]
    rho = code @ code.conjugate().T/code.shape[1]
    assert abs(np.trace(rho)-1)<1e-12
    joint_purity = np.linalg.norm(C @ rho.ravel())**2
    diagram_sum = sum(occ[mu] * np.linalg.norm(U.T @ rho.ravel())**2
                      for mu,U in spaces.items())
    assert abs(diagram_sum-joint_purity)<1e-10
    A = 2**n * weights(rho)
    for s in [.351, .4794464023435594, .65]:
        ps = (1+3*s)/4
        gs = (1-s*s)/(1+3*s*s)
        comp = ((1+3*s*s)/4)**n * sum(ak * gs**k for k,ak in enumerate(A))
        ct = d/(2**n*f*first_mass*ps**(n-3*a)*((1-ps)/3)**(3*a))
        assert joint_purity <= ct**2*comp+1e-10
    # Exact convolution for a uniform Pauli word of weight l, with Pauli
    # labels encoded as two-bit words. Brute force only at small sizes.
    l=3*a
    err=[sum(x << (2*i) for i,x in enumerate(word)) for word in itertools.product(range(4), repeat=n)
         if sum(x!=0 for x in word)==l]
    halfdiff = np.array([sum(1 << (2*j) for j in range(k)) for k in range(n+1)])
    es = set(err)
    counter = [sum((x ^ v) in es for x in err) for v in halfdiff]
    def count(k):
        return sum(math.comb(k,2*j)*math.comb(2*j,j)*2**(k-2*j)
                   * math.comb(n-k,l-k+j)*3**(l-k+j)
                   for j in range(k//2+1) if 0<=l-k+j<=n-k)
    assert np.array_equal([count(k) for k in range(n+1)],counter)
    ct = d*len(err)/(2**n*f*first_mass)
    assert joint_purity <= ct**2 * (A @ counter) / len(err)**2+1e-10
    print("Finite code, complement, and Pauli convolution checks passed", n,a)


def weight_threshold():
    s=.351
    c=-2*div(p,(1+3*s)/4)-math.log2((1+3*s*s)/2)
    m=-math.log2((1-s*s)/(1+3*s*s))
    v=.03266
    slack=c+m*v+v*math.log2(v)+(1-v)*math.log2(1-v)
    assert slack>9e-6 and c>.18655561290 and m>.64343970895
    assert math.log2((1-v)/v)>m
    print("Weight threshold slack in bits per qubit",slack)



def matrix_entropy(A):
    vals = np.linalg.eigvalsh(A)
    assert min(vals) > -1e-10 and abs(sum(vals)-1) < 1e-10
    vals = vals[vals > 1e-13]
    return -np.dot(vals, np.log2(vals))


def determinant_fixture(n, a):
    # Form the space of Kraus operators and its adjoint square in two
    # independent ways. Computational indices run input first.
    H, spaces = schur_spaces(n)
    d = H.shape[1]
    block = spaces[n-3*a, a, a, a]
    f = block.shape[1]
    P = block @ block.T
    K = block.T.reshape(f,d,d)*math.sqrt(d/f)
    C = np.einsum("bij,ckj->bcik", K,K).reshape(f*f,d*d)
    pg = P.reshape(d,d,d,d).swapaxes(1,3).reshape(d*d,d*d)
    omega = pg @ pg / f
    back = C.T @ C
    from_omega = (d*d/f)*omega.reshape(d,d,d,d).transpose(0,2,1,3).reshape(d*d,d*d)
    assert np.linalg.norm(back-from_omega) < 1e-9
    def env(X):
        return (C @ X.ravel()).reshape(f,f)
    assert np.linalg.norm(env(np.eye(d))-np.eye(f)*d/f) < 1e-10

    # Real singlet of the two fully symmetric halves.
    h = n//2
    psi = np.zeros(2**n)
    for i in range(2**n):
        if i.bit_count() == h:
            j = (i >> h).bit_count()
            psi[i] = (-1)**j / (math.sqrt(h+1)*math.comb(h,j))
    assert np.linalg.norm(H @ (H.T @ psi)-psi) < 1e-10
    psi = H.T @ psi
    L0 = np.outer(psi,psi)
    D0 = (math.comb(h,a)-math.comb(h,a-1))**2
    reference = np.r_[np.zeros(f-D0),np.ones(D0)/D0]
    assert np.max(abs(np.linalg.eigvalsh(env(L0))-reference)) < 1e-10

    def projected(U):
        r = U.shape[1]
        J = U @ U.conj().T
        sigma = env(J/r)
        Z = U.conj().T @ (back @ (J/r).ravel()).reshape(d,d) @ U
        eig = np.linalg.eigvalsh(Z)
        assert min(eig)>0
        bound = -np.log2(eig).mean()
        collision = -math.log2(np.linalg.norm(sigma)**2)
        assert abs(collision + math.log2(np.mean(eig))) < 1e-10
        assert collision <= bound+1e-10 and bound <= matrix_entropy(sigma)+1e-10
        loc = np.kron(J,np.eye(d))
        filtered = d/(r*f) * loc @ P @ loc
        assert abs(matrix_entropy(filtered)-matrix_entropy(sigma)) < 1e-9
        # Diagram resolution of the entire compression, including the
        # uniform-on-a-subspace threshold in Corollary 9.
        pieces = []
        effects = []
        for V in spaces.values():
            P_mu = V @ V.T
            theta2 = d*d*np.sum(omega*P_mu)/(f*V.shape[1])
            mat = np.einsum('iukv,uv->ik',P_mu.reshape(d,d,d,d),J)/r
            effect = U.conj().T @ mat @ U
            assert np.min(np.linalg.eigvalsh(effect)) > -1e-10
            effects.append(effect)
            pieces.append(theta2*effect)
        assert np.linalg.norm(sum(effects)-np.eye(r)) < 1e-10
        assert np.linalg.norm(sum(pieces)-Z)<1e-10
        B = np.trace(filtered.reshape(d,d,d,d),axis1=0,axis2=2)
        delta = (matrix_entropy(B)-matrix_entropy(filtered))/n
        if delta > 1e-7:
            threshold = 2**(-n*(1-delta/2))
            required = r*delta/(2-delta)
            assert sum(eig>=threshold-1e-10)+1e-10 >= required
            counts = [sum(np.linalg.eigvalsh(z)>=threshold/len(pieces)-1e-10)
                      for z in pieces]
            assert max(counts)+1e-10 >= required/len(pieces)
            positive_checks.append(delta)
        wrong = d*d/(r*r*f) * np.trace(np.kron(J,J) @ omega)
        return abs(wrong - np.linalg.norm(sigma)**2), bound-collision

    errs, gaps = [], []
    for rank in range(1, min(d,7)+1):
        H0 = rng.normal(size=(d,rank)) + 1j*rng.normal(size=(d,rank))
        err, gap = projected(np.linalg.qr(H0)[0])
        errs.append(err)
        gaps.append(gap)
    D = d-1
    G = np.eye(d)-L0
    sub = np.linalg.eigh(G)[1][:,1:]
    k = min(3,D)
    U = np.column_stack([psi,sub[:,:k]])
    projected(U)

    if n == 6:
        # A finite complex projective 2-design in dimension four.
        # The basis has total mass 1/(D+1); the remaining mass is
        # uniform on equal-amplitude vectors with fourth-root phases.
        # Taking the orthogonal complement also tests rank D-1.
        ensemble = [(sub[:,i], 1/(D*(D+1))) for i in range(D)]
        for phases in itertools.product((1,1j,-1,-1j),repeat=D-1):
            x = sub @ np.array((1,*phases))/math.sqrt(D)
            ensemble.append((x,D/((D+1)*4**(D-1))))
        for k in [1,D-1]:
            averaged = np.zeros((d*d,d*d),dtype=complex)
            scalar = 0.
            for x,weight in ensemble:
                L = np.outer(x,x.conj())
                F = L if k==1 else G-L
                averaged += weight*np.kron(F,F.conj())
                scalar += weight*np.trace(env(F)@env(F+L0)).real
            u = k*(k*D-1)/(D*(D*D-1))
            v = k*(D-k)/(D*(D*D-1))
            haar = u*np.kron(G,G.conj())+v*np.outer(G.ravel(),G.ravel().conj())
            assert np.linalg.norm(haar-averaged) < 1e-10
            assert scalar <= d*d*k*k/(f*D*D)+k/D+k*d/(D*f)+1e-10

    if n==8 and a==1:
        # Dropping the conjugation must fail for at least one input.
        assert max(errs)>1e-4
        assert max(gaps)>1e-5
        print("Missing conjugation detected, maximum discrepancy", max(errs))
        print("Largest improvement by the determinant, in bits", max(gaps))
    print("Determinants and flat support passed", n,a)


def phase_fixture():
    I = np.eye(2)
    X = np.array([[0,1],[1,0]])
    Y = np.array([[0,-1j],[1j,0]])
    Z = np.diag([1,-1])
    bell = np.array([I,1j*X,1j*Y,1j*Z]).reshape(4,4).T / np.sqrt(2)
    signs = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])
    A, B = np.sqrt(p), np.sqrt((1-p)/3)
    def rotation():
        q = np.linalg.qr(rng.normal(size=(3,3)))[0]
        q[:,0] *= np.linalg.det(q)
        return q
    uniform = np.exp(1j * math.acos(-B / A)) * np.ones(3)
    for phases in [np.ones(3), 1j*np.ones(3), uniform] + [
            np.exp(2j*math.pi*rng.random(3)) for _ in range(24)]:
        U = rotation() @ np.diag(phases) @ rotation()
        M = np.zeros((4,4),complex)
        M[0,0],M[1:,1:] = A,B*U
        four = (bell @ M @ bell.conj().T).reshape(2,2,2,2)
        crossed = four.transpose(0,2,1,3).reshape(4,4)
        actual = np.linalg.eigvalsh(crossed @ crossed.conj().T)
        expected = np.sort(abs(A+B*signs @ phases)**2/4)
        assert np.linalg.norm(actual-expected) < 1e-11
        if phases is uniform:
            assert np.linalg.norm(actual - 0.25) < 1e-11
        if np.array_equal(phases, 1j * np.ones(3)):
            assert np.linalg.norm(actual - 0.25) > 0.01
    print("Four-qubit crossed spectra and uniformity test passed")


if __name__ == "__main__":
    for args in [(4,1),(6,1),(8,1),(8,2)]:
        finite_check(*args)
        determinant_fixture(*args)
    assert positive_checks
    print("Positive-gain direction tests passed", len(positive_checks))
    target()
    phase_fixture()
    renyi_check()
    code_fixture(4,1)
    code_fixture(6,1)
    code_fixture(8,1)
    weight_threshold()
