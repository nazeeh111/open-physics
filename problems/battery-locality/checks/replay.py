"""Finite stress tests for the square-root commutator estimate. Python 3.11+, NumPy."""
from itertools import combinations, product
from math import exp, prod, sqrt
import numpy as np

I, X, Y, Z = (np.array(a, complex) for a in (
    [[1, 0], [0, 1]], [[0, 1], [1, 0]],
    [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]))
rng = np.random.default_rng(6104)
EPS = 2e-10


def check(ok, where):
    if not ok:
        raise AssertionError(where)


def norm(a):
    return np.linalg.norm(a, ord=2)


def close(a, b, where, tol=EPS):
    d = np.max(np.abs(a-b))
    check(d <= tol, (where, d))


def tensor(xs):
    out = np.ones((1, 1), complex)
    for a in xs:
        out = np.kron(out, a)
    return out


def fc(a, f):
    lam, u = np.linalg.eigh(a)
    return (u * f(lam)) @ u.conj().T


def comm(a, b):
    return a @ b - b @ a


def mathew(m):
    # The first two examples fit in dense matrices. At m=2 use two labelled
    # stars on the same site. If the support must be unique, see the paper.
    pairs = list(combinations(range(m), 2))
    n = len(pairs)
    r = m//2
    aux = max(1, r//2)
    ab = np.eye(2**aux)
    hs = [np.zeros((2**(n+aux),)*2, complex) for _ in range(2)]
    for a in range(m):
        for which in range(2):
            star = [I if a not in e else (Z if which and e[1] == a else X)
                    for e in pairs]
            hs[which] += np.kron(tensor(star), ab)
    c = np.zeros_like(hs[0])
    for j in range(r):
        spin = tensor(Y if e == (2*j, 2*j+1) else I for e in pairs)
        gamma = [Z]*(j//2)
        if len(gamma) < aux:
            gamma += [X if j%2 == 0 else Y]
        gamma += [I]*(aux-len(gamma))
        c += np.kron(spin, tensor(gamma))
    close(c @ c, r*np.eye(len(c)), 'charger square')
    close(hs[1] @ hs[1], m*np.eye(len(c)), 'noncommuting battery square')
    for j, expected in enumerate((2*sqrt(2*m), sqrt(2)*m)):
        a = comm(hs[j], c)
        close(norm(a), expected, 'raw commutator')
        close(norm(a)/(2*norm(c)), (2, sqrt(m))[j], 'ratio')
    print(f'M={m}: operator norms and both ratios verified')


def herm(d):
    a = rng.normal(size=(d, d)) + 1j*rng.normal(size=(d, d))
    a += a.conj().T
    return a/norm(a)


def sites(s, n):
    return [i for i in range(n) if s >> i & 1]


def local(a, s, n):
    """Embed a matrix acting on the ordered set of bits s."""
    order = sites(s, n) + sites(((1 << n) - 1) ^ s, n)
    perm = np.argsort(order)
    b = np.kron(a, np.eye(2**(n-s.bit_count())))
    return b.reshape((2,)*(2*n)).transpose(*perm, *(perm+n)).reshape(b.shape)


def clusters(n, terms, t):
    """Invert the connected expansion using exact subsystem exponentials."""
    allsites = 2**n-1
    eye = np.eye(2**n)
    R, A, scalar = {0: eye}, {}, {0: 1.}
    for v in range(1, allsites+1):
        hv = sum((h for s, h in terms if s & v == s), np.zeros_like(eye))
        R[v] = fc(t*hv, np.exp)
        root = v & -v
        co = [u for u in A if root & u and u & v == u]
        a = R[v]-R[v ^ root]
        for u in co:
            a -= A[u] @ R[v ^ u]
        close(a, a.conj().T, 'cluster hermiticity')
        A[v] = (a+a.conj().T)/2
        scalar[v] = scalar[v ^ root] - sum(norm(A[u])*scalar[v ^ u] for u in co+[v])
        check(scalar[v] > 0, 'partition positivity')
    return A, scalar, R[allsites]


def labels_and_masks(n, k, A, scalar):
    """Construct the positive sum and enumerate its supported flag vectors."""
    labels = []
    eye = np.eye(2**n)
    for s, h in A.items():
        a = norm(h)
        if a < 1e-14:
            continue
        lam, u = np.linalg.eigh(h + a*eye)
        last = 0.
        for j, val in enumerate(lam):
            if val-last > 1e-14:
                p = (val-last)*exp(s.bit_count()/k)
                labels.append((s, val-last, p, u[:, j:] @ u[:, j:].conj().T))
                last = val
    for i in range(n):
        check(sum(p for s, _, p, _ in labels if s >> i & 1) <= 1/(4*k)+EPS,
              'site load')
    masks = []
    def extend(start, used, mask, b, w, P):
        c = b*scalar[(2**n-1)^used]
        masks.append((mask, c, c/w, P))
        for j in range(start, len(labels)):
            s, bj, pj, proj = labels[j]
            if not s & used:
                extend(j+1, used | s, mask | (1<<j), b*bj, w*pj, P @ proj)
    extend(0, 0, 0, 1., 1., eye)
    return labels, masks


def flags(n, supports, q, adim, *, cancel=False):
    k = max(s.bit_count() for s in supports)
    terms = [(s, local(herm(2**s.bit_count()), s, n)*(j+1))
             for j, s in enumerate(supports)]
    if cancel:
        terms = terms + [(s, -h) for s, h in terms]
    g = max(sum(norm(h) for s, h in terms if s>>i & 1) for i in range(n))
    terms = [(s, h/g) for s, h in terms]
    H = np.kron(sum(h for _, h in terms), np.eye(adim))
    t, y = 1/(128*k), 1/(2*sqrt(k))
    A, scalar, R = clusters(n, terms, t)
    labels, masks = labels_and_masks(n, k, A, scalar)
    close(sum(c*P for _, c, _, P in masks), R, 'positive resolution')
    # Exact Pauli support, including identity on the battery.
    components = {}
    for code in product(range(4), repeat=n):
        s = sum(1<<i for i, j in enumerate(code) if j)
        if s.bit_count() <= q:
            h = np.kron(tensor([I, X, Y, Z][j] for j in code), herm(adim))
            components[s] = components.get(s, 0) + h
    C = sum(components.values())
    scale = norm(C)
    C /= scale
    for s in components:
        components[s] /= scale
    # Implement the interval-vector overlap by an explicit Gram matrix.
    ds = np.array([d for _, _, d, _ in masks])
    gram = np.minimum.outer(ds, ds)/np.sqrt(np.outer(ds, ds))
    check(np.linalg.eigvalsh(gram)[0] > -EPS, 'Gram positivity')
    B = fc(R, lambda x: 1/np.sqrt(x))
    blocks = [np.kron(sqrt(c)*P@B, np.eye(adim)) for _, c, _, P in masks]
    close(sum(w.conj().T@w for w in blocks), np.eye(len(C)), 'isometry')
    hit = {s: [j for j, (u, *_rest) in enumerate(labels) if u & s] for s in components}
    # Compute the full compression by pairs, without the triangular selection shortcut.
    def evaluate(z, normalized=True, omit_gram=False, weights=None):
        matrices = []
        for _, _, p, _ in labels:
            ratio = sqrt(p)/(2*y)
            u, v = ratio*(y+1j*z), ratio*(y-1j*z)
            mat = np.array([[1, u], [v, v*u]])
            matrices.append(mat/(1+v*u) if normalized else mat)
        result = np.zeros_like(C)
        for s, c in components.items():
            if weights is not None:
                c = weights[s]*c
            touched = sum(1<<j for j in hit[s])
            for l, (left, *_) in enumerate(masks):
                for r, (right, *_) in enumerate(masks):
                    if (left ^ right) & ~touched:
                        continue
                    mult = prod(matrices[j][(left>>j)&1, (right>>j)&1] for j in hit[s])
                    if not omit_gram:
                        mult *= gram[l, r]
                    result += mult*(blocks[l].conj().T @ c @ blocks[r])
        return result
    desired = fc(t*H/2, np.exp) @ C @ fc(-t*H/2, np.exp)
    close(evaluate(1j*y), desired, 'imaginary evaluation')
    close(evaluate(-1j*y), desired.conj().T, 'reverse evaluation')
    if labels and not cancel:
        check(norm(evaluate(1j*y, omit_gram=True)-desired) > 1e-8, 'negative control')
    for x in [-2., -1., -.25, 0., .25, 1., 2.]:
        f = evaluate(x)
        check(norm(f) <= 1+EPS, 'real contraction')
        close(f.conj().T, f, 'real Hermitian')
    # A label touching several sites of one exact component contributes once.
    # Check the cleared compression in both directions away from the diameter.
    for z in [.3+.6j, -.8+.1j, 1j]:
        m = [1+p*(y*y+z*z)/(4*y*y) for _, _, p, _ in labels]
        for i in range(n):
            local_ids = [j for j, (u, *_) in enumerate(labels) if (u >> i) & 1]
            check(sum(abs(m[j]-1) for j in local_ids) <= 5/16+EPS, 'load')
            check(sum(abs(1/m[j]-1) for j in local_ids) <= 5/11+EPS, 'inverse load')
        once = {s: prod(m[j] for j in hit[s]) for s in components}
        inverse = {s: 1/mult for s, mult in once.items()}
        close(evaluate(z, False), evaluate(z, weights=once), 'clearing')
        close(evaluate(z), evaluate(z, False, weights=inverse), 'restoring')
        if any((u & s).bit_count() > 1 for u, *_ in labels for s in components):
            repeated = {s: prod(m[j]**((labels[j][0] & s).bit_count()) for j in hit[s])
                        for s in components}
            check(norm(evaluate(z, weights=repeated)-evaluate(z, False)) > 1e-8,
                  'repeated-hit negative control')
    # DFT over enough roots to detect all higher-degree coefficients.
    m = max(2*q+3, 2*len(labels)+1)
    coeff = np.fft.fft([evaluate(np.exp(2j*np.pi*l/m), False)
                        for l in range(m)], axis=0)/m
    close(coeff[2*q+1:], 0, 'degree of the numerator', 1e-9)
    # Evaluate the log-resolvent multiplier independently in an eigenbasis.
    eig, basis = np.linalg.eigh(H)
    gap = t*(eig[:, None] - eig[None, :])
    factors = np.ones_like(gap)
    np.divide(gap, 2*np.sinh(gap/2), out=factors, where=gap != 0)
    check(np.linalg.eigvalsh(factors)[0] > -EPS, 'positive log kernel')
    diff = basis.conj().T @ (desired-desired.conj().T) @ basis
    close(basis @ (factors*diff) @ basis.conj().T, t*comm(H, C), 'log recovery')
    print(f'n={n}, k={k}, q={q}, aux={adim}, labels={len(labels)}, '
          f'masks={len(masks)}, cancellation={cancel}: all identities verified')


def moments():
    # Independent circle representation of f -> m*f(1)+(1-m)*f(0).
    # The manuscript proves its norm estimate by Schwarz's lemma.
    z = np.exp(2j*np.pi*np.arange(8192)/8192)
    for m in [1, .97+.05j, 1-.02j, .55, 1.25+.1j]:
        if m == 1:
            continue
        L = 1+2*abs(m-1)
        density = 1+2*(m/(L*z-1)).real
        check(np.min(density) > -EPS, 'density nonnegative')
        close(density.mean(), 1, 'density mass')
        for d in range(1, 10):
            close(np.mean(density*(L*z)**d), m, 'moment')
    print('Positive-order moments 1 through 9 verified by quadrature')


if __name__ == '__main__':
    mathew(2)
    mathew(4)
    moments()
    flags(1, [1], 1, 1)
    flags(1, [1], 1, 2, cancel=True)
    flags(2, [1, 2], 2, 2)
    flags(2, [1, 2, 3], 1, 3)
    flags(3, [3, 6], 2, 2)
    flags(3, [3, 5, 6], 3, 1)
