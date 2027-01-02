"""Direct finite matrix tests for the commuting targets in the gauge perturbation proof.

This tests the algebra at a branch, independently of the geometric grouping.
Three edges form a binary triangle, with a fourth, defective edge at its root.
One child move vanishes on nontrivial flux. The other is always active.
"""
from itertools import combinations, product
import numpy as np
import scipy.linalg as la


def adj(x):
    return x.conj().T


def mx(x):
    return np.max(abs(x))


def comm(a, b):
    return a @ b - b @ a


n = 16
row = np.arange(n)
eye = np.eye(n)


def shift(mask):
    return eye[row ^ mask]


def clock(mask):
    return np.diag([(-1)**(int(i & mask).bit_count()) for i in row])


d, x, y, u = 1, 2, 4, 8  # defect, two tree edges and the third triangle edge
flux = clock(x | y | u)
flat = (eye + flux) / 2
rng = np.random.default_rng(220185)
phase = np.diag(np.exp(1j * rng.uniform(-2, 2, n//2).repeat(2)))
root = phase @ shift(d | x | y) @ flat @ adj(phase)
a = phase @ shift(x | u) @ flat @ adj(phase)
b = phase @ shift(y | u) @ adj(phase)
h = .71*root + .37*clock(d) + .19*shift(d)
k = -.65*a + .35*b - .42*a@b + .27*flux
w, wp = la.expm(-k - h), la.expm(-k)

assert max(mx(comm(c, z)) for c in [a, b, flux] for z in [root, clock(d), shift(d)]) < 1e-12
assert mx(comm(a,b)) < 1e-12 and mx(comm(k,h)) < 1e-12
assert mx(comm(root, clock(d))) > 1
for parent in [root, clock(d), shift(d)]:
    for label in [flux, clock(d), clock(x), clock(y)]:
        assert min(mx(parent@label - s*label@parent) for s in [1, -1]) < 1e-12
native_bad = mx(comm(shift(d | x | y), a))
assert native_bad > .5


def left(a):
    return np.kron(a,eye)


def right(a):
    return np.kron(eye,a.T)


def kernel(generators):
    """HS-orthonormal columns spanning the commutant."""
    L = np.zeros((n*n,n*n),dtype=complex)
    for z in generators:
        q = left(z) - right(z)
        L += adj(q) @ q
    vals, vectors = la.eigh(L)
    assert vals[0] > -1e-11 and not np.any((vals > 1e-10) & (vals < 1e-6))
    return vectors[:, vals < 1e-10]


def proj(basis):
    return basis @ adj(basis)


def target(coefficients, checks):
    """Span of the commutant multiplied by the commuting checks' projectors."""
    joint = [eye]
    for check in checks:
        vals, vectors = la.eigh(check)
        polys = [proj(vectors[:, np.isclose(vals,v,atol=1e-7,rtol=0)])
                 for v in np.unique(np.round(vals,9))]
        joint = [v for r, t in product(joint,polys) if mx(v := r@t) > 1e-8]
    assert mx(sum(joint)-eye) < 1e-9
    span = np.hstack([left(p) @ coefficients for p in joint])
    return la.orth(span,rcond=1e-8)


pa, pb = kernel([a,clock(x)]), kernel([b,clock(y)])
nb_a, nb_b = target(pa,[a]), target(pb,[b])
parent_move = [root,clock(d),shift(d)]
parent_coord = [clock(d),flux]
p = [proj(nb_a), proj(nb_b), proj(kernel(parent_move)), proj(kernel(parent_coord))]
g = right(wp)
whole = right(w)
pair_err = max(mx(comm(E,F)) for E,F in combinations(p,2))
ortho_err = max(mx(comm(E,g)) for E in p)
assert pair_err < 1e-10 and ortho_err < 1e-10
assert max(mx(comm(p[2],proj(child))) for child in (pa,pb)) < 1e-10
assert mx(comm(g,proj(pa))) > 1e-3
assert mx(comm(p[2],whole)) > 1e-3

full = kernel(parent_move + parent_coord + [a,b,clock(x),clock(y)])
nt = target(full,[h,a,b])
P = proj(nt)
assert mx(comm(whole,P)) < 1e-10
assert mx(comm(g,P)) < 1e-10
inter = np.linalg.multi_dot(p)
con_err = mx(P@inter-inter)
assert con_err < 1e-10
assert np.real(np.trace(inter)) > 1.5
mats = [t.reshape(n,n) for t in nt.T]
assert max(mx(comm(U,V)) for U,V in combinations(mats,2)) < 1e-10

# Test the weighted recursive inequality on every operator, not only random inputs.
ident = np.eye(n*n)
lhs = whole @ (ident-P)
rhs = np.exp(la.norm(h,2))*g @ sum(ident-E for E in p)
loss = la.eigvalsh((rhs-lhs + adj(rhs-lhs))/2)
assert loss[0] > -1e-9

print("Joint target rank", len(mats), "intersection rank", round(np.trace(inter).real))
print("Largest projection residual below 1e-10", bool(max(pair_err,ortho_err,con_err) < 1e-10))
print("All-operator test on", n**2, "coordinates passed")
print("Untwisted parent, discarded check, retained parent residuals",
      *(f"{value:.6f}" for value in
        [native_bad,mx(comm(g,proj(pa))),mx(comm(p[2],whole))]))
