"""Finite tests for paper/layouts.tex. Run with ./run experiments/pressure.py."""
from itertools import product, permutations
from math import exp, log, tanh
import numpy as np
from tapes import field

I = np.eye(2)
X = I[::-1]
Z = np.diag([1., -1.])
beta = 1.3
n = 4
axes = [X, X, X, Z]
sites = [(0, 1), (2, 3), (0, 1, 2, 3), (0, 1, 2, 3)]
cost = np.array([2., 3., 1., 1.])
frames = np.array(list(product((0, 1), repeat=2*n)))
synd = np.stack([frames[:, np.array(t)+(0 if j < 3 else n)].sum(axis=1) % 2
                 for j, t in enumerate(sites)], axis=1)

def tensor(ms):
    a = np.ones((1, 1))
    for b in ms:
        a = np.kron(a, b)
    return a

def conditional(mask, first, second):
    """Probability of each observed output bit, one vector per complete frame."""
    weights = np.full(frames.shape, .5)
    for offset, order in ((0, first), (n, second)):
        for q in order:
            choices = [j for j, t in enumerate(sites)
                       if (mask >> j) & 1 and (j < 3) == (offset == 0)
                       and max(t, key=order.index) == q]
            if choices:
                diff = (2*synd[:, choices]-1) @ cost[choices]
                weights[:, q+offset] = 1/(1+np.exp(beta*diff))
    return weights

def normalized_check():
    orderings = list(permutations(range(n)))
    err = 0.
    for mask, first, second in product(range(16), orderings, orderings):
        w = conditional(mask, first, second).prod(axis=1)
        err = max(err, abs(1-float(w.sum())))
    assert err < 5e-14
    print(f"normalized choices={16*len(orderings)**2}, 256 frames each, largest residual={err:.3g}")

    # Matrix reference with two physical qubits per pair, a logical qubit,
    # a redundant X relation and an untouched reference.
    checks = [tensor([a if j in support else I for j in range(n)])
              for a, support in zip(axes, sites)]
    target = np.eye(2**n)
    for s in checks:
        target = target @ ((np.eye(2**n)+s)/2)
    assert np.isclose(np.trace(target), 2.)
    proj = np.kron(target, I)
    ground = np.linalg.eigh(proj)[1][:, -4:]
    e = np.array([tensor([Z if x else I for x in v[:n]]) @
                  tensor([X if x else I for x in v[n:]]) for v in frames])
    e = np.array([np.kron(m, I) for m in e])
    after = e @ ground
    for j, s in enumerate(checks):
        assert np.max(np.abs(np.kron(s, I) @ after - (1-2*synd[:, j, None, None])*after)) < 1e-12
    w = conditional(15, tuple(range(n)), tuple(range(n)))
    p = w.prod(axis=1)
    tau = np.einsum("k,kij,klj->il", p, after, after, optimize=True)/4
    reference = np.zeros_like(target)
    for s in set(map(tuple, synd)):
        joint = np.eye(2**n)
        for op, b in zip(checks, s):
            joint = joint @ ((np.eye(2**n) + (-1)**b*op)/2)
        weight = 1.
        for g in ((0,), (1, 2), (3,)):
            a = sum(float(cost[j])*s[j] for j in g)
            b = sum(float(cost[j])*(1-s[j]) for j in g)
            weight *= 2/(1+exp(beta*(a-b)))
        reference += weight*joint
    assert np.isclose(np.trace(reference), 2**n)
    assert np.max(np.abs(np.kron(reference/(2**n), I/2)-tau)) < 1e-12
    off = np.trace(reference @ reference)/2**n
    assert off > 1.1
    print(f"matrix trace={np.trace(reference):.12g}, normalized trace at twice design beta={off:.8f}")

    # Joint probability of observing two complete frames with common uniforms,
    # except for seed i which is independently resampled.
    lo, hi = np.where(frames==0, 0., 1-w), np.where(frames==0, w, 1.)
    both = np.maximum(0, np.minimum(hi[:, None], hi[None])-np.maximum(lo[:, None], lo[None]))
    cond = []
    for i in range(2*n):
        joint = np.delete(both, i, axis=2).prod(axis=2) * np.outer(w[:, i], w[:, i])
        assert np.max(np.abs(joint.sum(axis=1)-p)) < 1e-13
        cond.append(joint)

    rng = np.random.default_rng(101)
    maxerr = 0.
    margins = []
    for rep in range(12):
        op = rng.normal(size=(32, 32))+1j*rng.normal(size=(32,32))
        f = e.transpose(0, 2, 1) @ op @ after
        avg = np.einsum("k,kij->ij", p, f, optimize=True)
        y = np.einsum("irjs,ji->rs", op.reshape(16,2,16,2), reference/16, optimize=True)
        maxerr = max(maxerr, np.max(np.abs(avg-np.kron(np.eye(16), y) @ ground)))
        centered = op - np.kron(np.eye(16), y)
        norm = np.trace(tau @ centered.conj().T @ centered).real
        var = (p @ (np.abs(f-avg)**2).sum(axis=(1,2)))/4
        maxerr = max(maxerr, abs(norm-var))
        flat = f.reshape(len(f), -1)
        gram = (flat @ flat.conj().T).real/4
        distances = np.diag(gram)[:,None] + np.diag(gram)[None] - 2*gram
        es = .5 * np.sum(np.sum(cond, axis=0)*distances)
        assert es >= var-1e-9
        margins.append(es/var)
    assert maxerr < 1e-9
    print(f"12 complex reference tests, largest variance or mean residual={maxerr:.3g}, min resampling ratio={min(margins):.7g}")

def tilt_check():
    # Layout a uses (Zi,Zi) at each site, d uses (Zi,Zi+1).
    # Both have exactly the same spectrum before tilting.
    size, delta, b = 8, .07, 1.2
    z = np.array(list(product((-1., 1.), repeat=size)))
    checks = np.stack([np.stack([z, w], axis=2) for w in (z, np.roll(z, -1, axis=1))])
    penalties = np.ones((size, 2))
    def weights():
        energies = ((1-checks)*penalties/2).sum(axis=(2, 3))
        return np.exp(-b*energies)
    initial = weights()
    assert np.allclose(initial[0], initial[1])
    t, q = tanh(b*delta/2), 1/(1+exp(b*2*(1+delta)))
    bound = log(1+q*(t/(1+t))**2)
    for i in range(size):
        pre = weights()
        p = pre / pre.sum(axis=1, keepdims=True)
        opts = []
        for u in product((-1., 1.), repeat=2):
            f = (p * (1+t*checks[:, :, i]*np.array(u)).prod(axis=2)).sum(axis=1)
            opts.append((log(f[0]/f[1]), u))
        gain, choice = max(opts)
        assert gain >= bound-1e-13
        penalties[i] += delta*np.array(choice)
        assert np.isclose(gain, np.log(weights().sum(axis=1)/pre.sum(axis=1)) @ [1, -1])
    realized = np.log(weights().sum(axis=1)) @ [1, -1]
    print(f"eight-site isospectral probe, log ratio={realized:.9g}, required lower bound={size*bound:.9g}")

def sheets_check():
    # Real comparator words. Compare overwrite by flat words in both directions.
    # For these sheets z is free, keeping the 3D checks exact with small arrays.
    L = 256
    f, _ = field(L)
    counts = []
    for r in (4, 8, 16, 32, 64):
        u = slice(40, 40+r)
        changed = np.zeros_like(f, dtype=bool)
        changed[:, u, u] = f[:, u, u]
        perimeter = 0
        for mask, step in zip(changed, ((0,1),(1,0),(1,-1),(1,-2),(-2,1))):
            perimeter += 2*mask.sum()
            perimeter += r*np.count_nonzero(mask ^ np.roll(mask, step, axis=(0,1)))
        assert perimeter <= 40*r*r
        assert int(changed.sum())*r > r**3
        counts.append((r, int(perimeter), int(changed.sum())*r))
    print("actual dyadic comparator (side, erased boundary, changed controls)", counts)

# The exact flat-word pressure example also obeys the wall
# estimate on every binary row, including intermediate damage.
def all_rows():
    delta=0.73
    f=lambda j:log(1+exp(-delta*j))
    count=0
    for n in range(3,9):
        for c in product((0,1),repeat=n):
            walls=sum(c[j]!=c[j-1] for j in range(n))
            z=sum(f(2-c[j]+c[j-1]) for j in range(n))
            assert abs(z-n*f(2)-walls*(f(1)+f(3)-2*f(2))/2)<2.e-12
            count+=1
    print("Row pressure identities",count)

if __name__ == "__main__":
    normalized_check()
    tilt_check()
    sheets_check()
    all_rows()
