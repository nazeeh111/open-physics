"""Seeded finite-dimensional checks for main.tex. Only NumPy is needed."""
from functools import lru_cache
from itertools import product
import math
import numpy as np

rng = np.random.default_rng(1927)
I = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Z = np.diag([1, -1]).astype(complex)
P = [I, X, 1j * X @ Z, Z]


def tensor(matrices):
    out = np.array([1.0 + 0j])
    for a in matrices:
        out = np.kron(out, a)
    return out


def randmat(d):
    return rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))


def randunitary(d):
    return np.linalg.qr(randmat(d))[0]


@lru_cache(maxsize=12)
def channel(t, n):
    d = 2**n
    paulis = list(product(range(4), repeat=n))
    basis = np.stack([tensor(P[j] for j in c).reshape(-1) for c in paulis])
    weights = np.array([t ** sum(j != 0 for j in c) for c in paulis])
    return ((basis.T * weights) @ basis.conj()) / d


def choi(m, d):
    return m.reshape(d, d, d, d).transpose(0, 2, 1, 3).reshape(d*d, d*d) / d


def image(m, y):
    return (m @ y.reshape(-1)).reshape(y.shape)


def signal(m, u, y):
    g = np.linalg.norm(image(m, y) @ u)**2
    p = np.vdot(u, image(m, y.conj().T @ y) @ u).real
    w = np.vdot(u, image(m, y @ y.conj().T) @ u).real
    return g, p, w


def exponent(s):
    return math.log((1+s)/(2*s*s)) / math.log((1+s)/(1-s))


def check(name, unitary, cones, t, discarded=False):
    n = len(cones)
    d = 2**n
    k = max(map(len, cones))
    h = max(sum(bool(a & b) for b in cones) for a in cones)
    s = 1 - 1/(12*h*((1+3*t)/(1-t))**k)
    r = exponent(s)
    assert 0 < r <= 1
    for j, a in enumerate(cones):
        for p in P[1:]:
            op = unitary @ tensor(p if i == j else I for i in range(n)) @ unitary.conj().T
            for l in set(range(n)) - a:
                for q in [X, Z]:
                    w = tensor(q if i == l else I for i in range(n))
                    assert np.linalg.norm(op @ w - w @ op) < 1e-10
    m = channel(t, n)
    mu = np.kron(unitary, unitary.conj())
    theta = m @ mu @ channel(1/s, n) @ mu.conj().T
    j = choi(theta, d)
    assert np.linalg.norm(j - j.conj().T) < 1e-10
    eigenvalue = np.linalg.eigvalsh(j)[0]
    assert eigenvalue > 0
    assert np.linalg.norm(image(theta.conj().T, np.eye(d)) - np.eye(d)) < 1e-10
    assert np.linalg.norm(theta @ mu @ channel(s, n) - m @ mu) < 1e-10
    # Exact exponent at the input before the remaining channel.
    zero = np.eye(d)[:, 0]
    y = np.zeros((d, d))
    y[-1, 0] = 1
    g, p, w = signal(channel(s, n), zero, y)
    # Use the exact diagonal probability q**n, avoiding subtraction of O(1)
    # terms when s is very close to 1.
    rhs = (((1+s)/2)**n)**(1-r) * (((1-s)/2)**n)**r
    assert abs(g - rhs) < 1e-10
    for _ in range(6):
        start = tensor(randunitary(2)[:, 0] for i in range(n))
        x = tensor([randmat(d//2), I]) if discarded else randmat(d)
        y = unitary.conj().T @ image(theta.conj().T, x) @ unitary
        g, p, w = signal(m, unitary @ start, x)
        g0, p0, w0 = signal(channel(s, n), start, y)
        assert abs(g-g0) < 1e-9
        assert p0 <= p + 1e-9 and w0 <= w + 1e-9
        assert g <= p**(1-r) * w**r + 1e-9
    print(f"{name:24s} t={t:.8f} K={k} h={h} r={r:.9g} min_Choi={eigenvalue:.9g}")


def phase_circuit(n, edges):
    phases = []
    for c in product(range(2), repeat=n):
        phases.append(np.exp(1j*sum(c[i]*c[j]*angle for i,j,angle in edges)))
    u = np.diag(phases) @ tensor(randunitary(2) for _ in range(n))
    cones = [{i} for i in range(n)]
    for i,j,_ in edges:
        cones[i].add(j)
        cones[j].add(i)
    return u, cones


def circuits():
    t = 10127/15000
    check("one wire", randunitary(2), [{0}], t)
    check("arbitrary two-wire gate", randunitary(4), [{0,1}]*2, t)
    chain = phase_circuit(3, [(0,1,math.pi), (1,2,math.pi)])
    check("three-wire CZ chain", *chain, t)
    check("chain with one discard", *chain, t, discarded=True)
    ring = phase_circuit(4, [(i,(i+1)%4,0.72+i*.24) for i in range(4)])
    check("four-wire non-Clifford", *ring, t)
    check("four-wire non-Clifford", *ring, .25)
    unitary = tensor([I,randunitary(4),I]) @ tensor([randunitary(4),randunitary(4)])
    check("two overlapping layers", unitary,
          [{0,1,2},{0,1,2},{1,2,3},{1,2,3}], t, discarded=True)
    # Negative control. Removing too much noise from a channel already
    # unmixed by an entangling gate need not preserve complete positivity.
    u, _ = chain
    mu = np.kron(u, u.conj())
    invalid = channel(t,3) @ mu @ channel(1/t,3) @ mu.conj().T
    assert np.linalg.eigvalsh(choi(invalid,8))[0] < -1e-3
    print("Negative control passed.")


def trace(a):
    return np.trace(a).real


def outer(u,v=None):
    if v is None:
        v = u
    return np.outer(u,v.conj())


def random_unit(d):
    x = randmat(d)[:,0]
    return x/np.linalg.norm(x)


def close(left, right, tol=5e-10):
    assert np.linalg.norm(left-right) < tol * (1+np.linalg.norm(left)), (left,right)


def power(a,s):
    vals, vecs = np.linalg.eigh(a)
    assert vals.min() > 0
    return (vecs * vals**s) @ vecs.conj().T


def angle_form(m,u,r):
    """Gram matrix of the map in the dual criterion."""
    a = image(m, outer(u))
    left, right = power(a,-r/2), power(a,(r-1)/2)
    columns = np.array([(left @ image(m, outer(v,u)) @ right).reshape(-1)
                        for v in np.eye(len(u))]).T
    gram = columns.conj().T @ columns
    close(gram @ u,u)
    return gram


def test_two_words(t):
    a, b, r = (1+t)/2, (1-t)/2, 1/16
    for d in range(2,5):
        m = channel(t,d)
        for p in [0, .002, .13, .5, .87, .999]:
            q = 1-p
            u,v = np.zeros((2, 2**d))
            u[0], u[-1] = np.sqrt(p), np.sqrt(q)
            v[0], v[-1] = np.sqrt(q), -np.sqrt(p)
            gram = angle_form(m,u,r)
            gram0 = angle_form(m,u,0)
            assert np.linalg.eigvalsh(gram)[-1] <= 1+1e-10
            close(gram[1:-1], np.diag(np.diag(gram))[1:-1])
            z, delta, e = a**d+b**d, a**d-b**d, t**d
            spread = np.sqrt((p-q)**2*delta**2+4*p*q*e**2)
            top = (z+spread)/2
            ratio = (z+spread)/(z-spread)
            gain = e**2*(ratio**r-1)/(4*top) * (
                (delta/spread+1)**2-ratio**(1-r)*(delta/spread-1)**2
            )
            close(v @ (gram-gram0) @ v, gain)
            # Check the entire nonextreme score rather than one diagonal.
            for j in range(1,d):
                c, w = t*t/a, (t/a)**2
                bound = (a/b)**(r*d) * (c**j+c**(d-j) -
                         a**d*w**d*(2-w**j-w**(d-j))/(1-w**d))
                assert max(gram[i,i].real for i in range(2**d)
                           if i.bit_count()==j) <= bound+1e-11
    print("Two-word dual matrices, corner changes and short-length bounds passed.")


def test_products(t):
    # A Bell pair and a two-site single-excitation state form a joint
    # input with four occupied words. Compare the full dual matrix with
    # the product of the individual matrices, then test a joint X.
    n, r = 2, 1/25000
    u = np.array([1.,0.,0.,1j])/np.sqrt(2)
    v = np.array([1.,1j,1.,0.])/np.sqrt(3)
    w = np.kron(u,v)
    local = channel(t,n)
    full = channel(t,2*n)
    close(angle_form(full,w,r),
          np.kron(angle_form(local,u,r),angle_form(local,v,r)))
    a = image(full,outer(w))
    for _ in range(4):
        x = randmat(len(w))
        g,p,q = signal(full,w,x)
        weighted = trace(power(a,r)@x@power(a,1-r)@x.conj().T)
        assert g <= weighted+1e-10 and weighted <= p**(1-r)*q**r+1e-10
    print("Tensor products and unrestricted joint matrices passed.")


def test_separation(t):
    """Check both orders in the off-diagonal identity for complex matrices."""
    n, k, r = 4, 1, .03
    m = channel(t, n)
    d = 2**n
    p = (1+t)/2
    q = 1-p
    omega = t*t/(p**(1-r)*q**r)
    for i,j in [(1,6),(0,4),(2,7)]:
        u, v = [tensor([np.eye(2**(n-k))[word],random_unit(2**k)])
                for word in (i,j)]
        y,z = randmat(d),randmat(d)
        lam = .42
        x = (1-lam)*y+lam*z
        f = lambda y: image(m,y)
        t12 = lambda a: np.vdot(u,f(a)@v)
        t21 = lambda a: np.vdot(v,f(a)@u)
        mi,mj = np.vdot(u,f(x)@u),np.vdot(v,f(x)@v)
        yi,zi,xi = [a-mi*np.eye(d) for a in (y,z,x)]
        yj,zj,xj = [a-mj*np.eye(d) for a in (y,z,x)]
        total = t12((1-lam)*y.conj().T@y+lam*z@z.conj().T) - np.vdot(f(x)@u,f(x)@v)
        main = ((1-lam)*t12(yi.conj().T@yj)+lam*t12(zi@zj.conj().T)
                -np.vdot(f(xi)@u,f(xj)@v))
        correction = lam*((mj-mi).conjugate()*t12(z)+(mi-mj)*t21(z).conjugate())
        close(total,main+correction)
        assert abs(correction) > 1e-5
        # The weighted localization inequality is checked against the
        # exact fractional norm, independent of the above decomposition.
        b = f(outer(u))
        h = trace(power(b,r) @ xi @ power(b,1-r) @ xi.conj().T)
        w = (f(xi)@u).reshape(2**(n-k),2**k)
        assert sum(omega**(-(a^i).bit_count())*np.linalg.norm(block)**2
                   for a,block in enumerate(w)) <= h+1e-8
    print("Separation identity, mean corrections and weighted decay passed.")


def dilation(t,n,u):
    a,b = (1+t)/2, (1-t)/2
    d1 = np.diag([a,b])
    r = np.array([[0.,0.],[t/a,0.]])
    c = np.diag([np.sqrt(b/a),np.sqrt((a*a-t*t)/(a*b))])
    d = tensor([d1]*n)
    bits = range(2**n)
    raises = [tensor(r if s & (1<<(n-1-i)) else I for i in range(n)) for s in bits]
    diagonals = [tensor(c if s & (1<<(n-1-i)) else I for i in range(n)) for s in bits]
    polys = [sum((u[j]*raises[j^s] for j in bits if s&j==s),
                 np.zeros_like(d,dtype=complex)) for s in bits]
    out = np.hstack([poly @ np.sqrt(d) @ cs for poly,cs in zip(polys,diagonals)])
    return d,out,polys


def check_growth_strip(base, U, V, s, max_weight, value):
    """Check (27), including the complex boundary phase and the kernel of E."""
    A = U @ U.conj().T
    W = U.conj().T @ power(A,-.5)
    close(W.conj().T @ W, np.eye(len(A)))
    E = U.conj().T @ U
    close(E, W @ A @ W.conj().T)
    # Compute powers on the support only. In particular E^0 is W W*.
    def e_power(z):
        return W @ power(A,z) @ W.conj().T
    def strip(z):
        return power(A,-s*(1-z)) @ power(base,s*(1-2*z)) @ V @ e_power(s*z)
    close(np.linalg.norm(strip(.5))**2, value)
    close(e_power(0) @ (np.eye(len(E))-W @ W.conj().T),np.zeros_like(E))
    second = np.linalg.norm(power(base,-s) @ V @ e_power(s))**2
    assert second <= np.linalg.norm(power(base,-.5)@V@U.conj().T)**(4*s)+1e-8

    # This bound controls every phase. It uses the orthogonality of
    # weight blocks within each residue class, even after A^(-s).
    n = len(A).bit_length()-1
    blocks = []
    weights = np.array([j.bit_count() for j in range(2**n)])
    for j in range(n+1):
        block = power(A,-s) @ power(base,s) @ ((weights==j)[:,None]*V)
        for i in range(j):
            if (j-i) % (max_weight+1) == 0:
                close(np.vdot(blocks[i],block),0)
        blocks.append(block)
    bound = (max_weight+1)*sum(np.linalg.norm(block)**2 for block in blocks)
    Av = V @ V.conj().T
    first_trace = trace(power(base,1+4*s) @ power(A,-4*s))
    second_trace = trace(power(base,-1) @ Av @ Av)
    assert bound <= (max_weight+1)*np.sqrt(first_trace*second_trace)+1e-8
    assert value**2 <= bound*second+1e-8
    phases = []
    for y in [0., .5, -3.2, 7., 16.]:
        left = np.linalg.norm(power(A,-s) @ power(base,s-2j*s*y) @ V)**2
        phases.append(left)
        assert np.linalg.norm(strip(1j*y))**2 <= left+1e-8
        close(np.linalg.norm(strip(1+1j*y))**2,second)
        assert left <= bound+1e-8
    return phases


def test_noncommuting_order(t):
    # The two unphased boundary matrices cannot simply be paired:
    # D^s A^(-s) D^(-s) need not equal A^(-s).
    u = np.ones(2)/np.sqrt(2)
    base,U,_ = dilation(t,1,u)
    A = U @ U.conj().T
    assert np.linalg.norm(A @ base - base @ A) > .1
    s = 1/24
    es = U.conj().T @ power(A,s-1) @ U
    old_pairing = np.vdot(power(A,-s) @ power(base,s) @ U,
                          power(base,-s) @ U @ es)
    score = np.vdot(u,angle_form(channel(t,1),u,s) @ u).real
    close(score,1)
    close(old_pairing,.9999433297749569,1e-12)
    assert abs(old_pairing-score) > 5e-5
    phases = check_growth_strip(base,U,U,s,1,score)
    assert phases[-1] > phases[0] + .05
    print(f"Noncommuting control: unphased pairing {old_pairing.real:.12f}, "
          f"strip midpoint squared {score:.12f}.")


def test_excitations(t):
    a,b = (1+t)/2, (1-t)/2
    for n,k in [(2,0),(3,1),(4,2)]:
        m = channel(t,n)
        for weak in (False,True):
            d = 2**n
            u = random_unit(d)
            for i in range(d):
                if i.bit_count() > k:
                    u[i] = 0
                elif weak and i.bit_count() == k:
                    u[i] *= 1e-5
            u /= np.linalg.norm(u)
            v = random_unit(d)
            v -= u*np.vdot(u,v)
            v /= np.linalg.norm(v)
            base,U,p = dilation(t,n,u)
            _,V,q = dilation(t,n,v)
            A = image(m,outer(u))
            close(U@U.conj().T,A)
            close(V@U.conj().T,image(m,outer(v,u)))
            for i,j in [(0,d-1),(1,2),(d//2,1)]:
                close(p[i]@q[j],q[j]@p[i])
                close(np.trace(base @ p[i] @ q[j]),u[i]*v[j])
            gram = angle_form(m,u,0)
            val = np.vdot(v,gram@v).real
            c = t*t/a
            tail = sum(abs(v[j])**2 * sum(
                math.comb(j.bit_count(),s)*(1-c)**s*c**(j.bit_count()-s)
                for s in range(min(k,j.bit_count())+1)) for j in range(d))
            assert val <= tail+1e-10
            factor = (b/a)**k/(2*(1+t*t/b)**k)
            assert 1-val+1e-10 >= factor*sum(
                abs(v[j])**2 for j in range(d) if j.bit_count() <= k)
            nu = 1/(k+2)
            lhs = trace(power(base,1+nu/2) @ power(A,-nu/2))
            assert lhs <= 1+2*(k+1)*(a/b)**k
            # Evaluate the boundary estimate before replacing norms by
            # worst-case constants, with an independent expression for E^s.
            s = nu/8
            exp = U.conj().T @ power(A,s-1) @ U
            value = np.vdot(v,angle_form(m,u,s)@v).real
            close(value,trace(V.conj().T @ power(A,-s) @ V @ exp),1e-8)
            check_growth_strip(base,U,V,s,n,value)
            # A strict weight cutoff exercises the repeated residue classes.
            limited = random_unit(d)
            for j in range(d):
                if j.bit_count() > 1:
                    limited[j] = 0
            limited /= np.linalg.norm(limited)
            _,V1,_ = dilation(t,n,limited)
            limited_score = np.vdot(limited,angle_form(m,u,s)@limited).real
            check_growth_strip(base,U,V1,s,1,limited_score)
    print("Excitation matrix model, gap, negative moment and strip estimates passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    t = 10127/15000
    circuits()
    test_two_words(t)
    test_separation(t)
    test_products(t)
    test_noncommuting_order(t)
    test_excitations(t)
