# Normality of pairs and local compactness

The Stack+ packet **671c19288661851e8dfeedfc78e635b89efcf251f755f7e18c22971c3c786046** verified against stress-independence.tex SHA-256 **697035ac6b7502f7c35221982cf49ad23f88f70b0dc38d927070fb2059bd11d9** in work/trace-resume.

**Decision.** Sections 5 and 6 pass under the stated hypotheses. I checked the way the preceding estimates enter these sections, including the unequal-radius restriction and exclusion of a larger inclusion claim. This audit does not establish the stress hypothesis for the continuum Wilson theory.

## Bidual support

The normal extension to the bidual of each represented maximal tensor product has weakly closed two-sided ideal as kernel. Its range is the weak closure of the original image. For the latter assertion Kaplansky density in the image and weak-star compactness of the bidual ball suffice. If using lifts from the C-star image one may use lifts of norm at most one plus a vanishing error by the quotient norm. The complementary central support therefore identifies the represented von Neumann algebra. An ordinary functional normal relative to this representation has its unique normal extension to the bidual supported there. For a vector state in the second representation this is equivalent to the vector lying in the range of the second normal extension of that support projection. This range is closed and reducing. Orthogonal central supports would give distance two by testing the difference on their difference in the bidual. The strict inequality yields a nonzero normal part, and cyclicity prevents its projection of the vacuum from vanishing.

## Transition to smaller radii

The time translation interval is strict and nonempty. If $|t|<r-r'$, both translated smaller generating algebras lie in the respective larger ones by covariance and isotony. For finite separation the spatial displacement defining the second algebra commutes with this common translation. For the product representation the corresponding conjugation is by the time unitary on both tensor factors. In either case the inclusion of the represented von Neumann algebras follows by weak closure of these concrete label inclusions. Conjugating the smaller representation by the negative time and evaluating the given normal functional on the larger one is a normal pullback. It agrees on every simple tensor and hence on the full smaller maximal product with the desired vector functional. No inclusion of abstract maximal tensor products or preservation of their norms is needed.

Positive energy makes each scalar orbit matrix element analytic on the open upper half-plane and continuous on its boundary. Orthogonality to the smaller normal-vector subspace on the specified open interval therefore holds on the entire real line. The projection of the orbit's time average onto the invariant subspace is a nonzero multiple of the vacuum. This uses simplicity of the zero eigenvalue for both the physical and product generators, the latter because both energies are nonnegative. The closed reducing subspace now contains a cyclic vector. Hence its support is the full smaller representation. Reversing the roles gives equality of the two smaller central supports. Mere overlap on the larger product would be insufficient without this propagation.

## Comparison of regions

The bounded derivative on every compact interval of separations strictly exceeding twice the larger radius gives a finite chain of strict overlaps there. Under the summability condition the last state can be taken close enough in norm to the product. Each transition shrinks from the same larger radius to the target radius, so there is no accumulating radius loss in composing the normal isomorphisms. The compact-interval part indeed yields equivalence between any two finite separations without the summability condition.

For the unequal, time-displaced regions, first enclosing the second by a cone at the common time costs the absolute time displacement. Moving the two centers apart by the respective radius increments preserves inclusion and leaves strict separation at the enlarged common radius. Restriction of the established normal isomorphism gives precisely the spatial tensor product of these concrete smaller subalgebras since the restricted images generate the target by normality. The original spacelike pair is cyclic, and separating follows by cyclicity of its common spacelike complement in any one sufficiently distant cone. The spatial product is also standard because each concrete side has a cyclic separating vector. Uniqueness of standard form implements the isomorphism spatially. This supplies a type I factor for the pair. Replacing the second algebra by the whole commutant of a larger cone would require an additional argument.

## Compactness

On bounded sets weak operator convergence of simple tensors follows first on finite sums of elementary vectors. It extends to all vectors by boundedness. Equivalently on this ball it gives ultraweak convergence, so the pulled-back vacuum functional tends to zero. For the analytic passage in time, the logarithm of the modulus clipped from below at minus L is bounded between minus L and zero and is subharmonic. Mapping to a disc and taking the radial limit away from the single boundary point at infinity justifies the Poisson estimate. The nonempty interval has positive harmonic measure. The limit in the sequence is taken first at fixed L, then L tends to infinity. The second analytic continuation uses the spectral cone on the open strip of width twice the heat time on either side. Its norm bound follows directly from $|\mathbf P\cdot\mathbf e|\le H$. Every subsequential holomorphic limit vanishes on the same real interval and hence at zero. The weakly compact metrizable local ball therefore maps to a relatively norm-compact subset. Multiplication by the bounded energy-cutoff inverse of the heat map gives the second assertion. Neither nuclearity nor a spectral hole follows.

## Discriminating tests

The script checks 600 exact examples on three central atoms with strict state overlap and unequal central supports. Identifying the two unshared atoms by restriction then gives coincident supports, while disjoint-support examples have distance exactly two. These examples distinguish the initial overlap from the final equivalence. The second test checks a finite analogue of positive-energy orbit uniqueness by exact complex-rational Vandermonde determinants for 36 finite spectra and arbitrarily short sample intervals within the tested family.

```python
"""Exact central-support and positive-energy continuation controls."""
from fractions import Fraction as Q
from itertools import product, permutations

def merge(p,block):
    return tuple(sum(p[i] for i in b) for b in block)
def distance(p,q):
    return sum(abs(x-y) for x,y in zip(p,q))
def support(x):
    return tuple(i for i,w in enumerate(x) if w)
seen=0
for a,b,c in permutations(range(3)):
    for m,n in product(range(1,11),repeat=2):
        p=[Q(0)]*3
        q=p.copy()
        p[a]=Q(m,11); p[b]=1-p[a]
        q[c]=Q(n,11); q[b]=1-q[c]
        assert distance(p,q)==2-2*min(p[b],q[b])<2
        assert support(p)!=support(q)
        # Restrictions to coordinates a and c identified have
        # the same faithful central support.
        block=((a,c),(b,))
        assert support(merge(p,block))==support(merge(q,block))==(0,1)
        # Disjoint supports have exactly distance two.
        assert distance(p,tuple(int(i==c) for i in range(3)))==2
        seen+=1

def unit(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)
def cmul(u,v):
    return u[0]*v[0]-u[1]*v[1],u[0]*v[1]+u[1]*v[0]
# The orbit of a nonzero projection of the vacuum cannot stay
# inside a proper hyperplane on an open interval. Check the finite
# nonnegative integer energy analogue by the Vandermonde determinant.
count=0
for k in range(1,10):
    for scale in (1,10,100,1000):
        z=[unit(Q(i+1,k*scale)) for i in range(k)]
        det=(Q(1),Q(0))
        for i in range(k):
            for j in range(i):
                det=cmul(det,(z[i][0]-z[j][0],z[i][1]-z[j][1]))
        assert det!=(0,0)
        count+=1
print("strict overlap without equal support",seen)
print("positive energy orbit Vandermonde examples",count)
```
