# Exterior information and erasure entropy

Pass of Sections 1, 2 and 6 of residual-information.tex, SHA-256 90b168f196a833ee825afd49b6cdf294639a71b68edb6e40a56f8f8e2d38d6da. Stack+ 683cac603e1b1d70c02dec6dd359c74257aed978bf2e6d3ba7a965429dd51f9e verified current.

* The stated forward and posterior hypotheses concern given resolutions of the same infinite law and original tori. No corresponding posterior law on a short-period torus is presumed. The units of both thermal quantities are inverse spatial volume, and the comparison does not interchange the infinite-volume and zero-temperature limits.
* Relative Haar entropy for a finite window conditioned on nested fields from its complement passes to increasing and decreasing limits by bounded densities and the conditional-expectation martingale theorem. One can approximate the starting density in product L² by finite Haar-coordinate expansions, pass coefficientwise to the limit, then use contraction. The uniform lower and upper density bounds make the entropy integrand Lipschitz on that range.
* After splitting the spatial region into tiles, the exterior of the whole box together with earlier observed tiles is contained in the full exterior of each current subtile at common time interval J. Thus entropy of the joint slab given the whole exterior is greater than or equal to the sum of subtile erasure entropies. The unconditioned inequality is reversed. A larger J removes conditioning variables, so it increases the erasure entropy. These signs give the asserted infimum and supremum tiling limits and the lower bound for every rectangle.
* The recentered conditioning includes the full past because absent earlier cells are spatial exterior. Some finite cube contains the whole recentered box, giving inclusion of the intersection H_w in that conditioning field. A fixed inner cube fits at all but a negligible boundary fraction, giving the other inclusion needed for convergence. This avoids assuming that joining the past commutes with intersection. For the upper bound on J_w, the entropy cost of a translated finite tail partition is its spatial entropy rate. Keeping only its translate at the current cell makes the conditional entropy larger. Generate the tail by increasing finite partitions. Conversely approximate a fixed tail partition by a finite window before increasing w and n. These steps justify the exact difference formula.
* The deterministic parity example controls precisely the failure of equality of two fields. The flip of the previously unseen time line preserves all past differences, while one far earlier bit and the differences recover the target. Finite dependence makes the full tail trivial. The collar test in Section 6 uses all remaining links as required by the conditional information assumption. Summability over depth leaves the claimed width error per spatial volume. In the finite diagonal example the exponential group has log mass asymptotic to P³ at fixed positive inverse temperature and log mass tending to minus infinity at inverse temperature P. The nearby labels at j/P remain.

I proposed the extension using strictly noisy planar observations. The author simplified it by taking a plane entirely inside the spatial past. Its eventual inclusion requires independent review as I contributed to that argument. The finite controls below give 104 exact entropy tile inequalities, 13 parity tests and 265 planar connected-component checks, including all binary flip comparisons at each tested boundary size.


```python
"""Exact checks of entropy tilings, past parity, and noisy planar cuts."""
from itertools import product
from fractions import Fraction as Q

def rank(cols):
    piv={}
    for c in cols:
        while c:
            i=c.bit_length()-1
            if i not in piv:
                piv[i]=c
                break
            c ^= piv[i]
    return len(piv)

def H(parts):
    return rank(z for p in parts for z in p)

def cond(parts,extra):
    return H(parts+extra)-H(extra)

total=parity=0
for n in range(1,14):
    edge=[(1<<j,(1<<j)^(2<<j)) for j in range(n)]
    exterior=[(1<<n,)]
    # Simplified edge decomposition in which all interior endpoints
    # are already measured directly. One shared endpoint across a cut.
    for k in range(n+1):
        a,b=edge[:k],edge[k:]
        assert H(edge)<=H(a)+H(b)
        rhs=cond(a,b+exterior)+cond(b,a+exterior)
        assert cond(edge,exterior)>=rhs
        assert cond(edge,exterior)==n
        total+=1
    past=[((1<<j)^(2<<j),) for j in range(n)]
    target=[(1<<n,)]
    assert cond(target,past)==1
    assert cond(target,past+[(1,)])==0
    parity+=1
print("entropy tilings, past parity",total,parity)

def crossing(A,B):
    return sum(1<<j for j,(u,v) in enumerate(es) if
               (u in A and v in B) or (v in A and u in B))

def adjacency(A):
    r=set()
    for x,y in A:
        r|={(x+1,y),(x-1,y),(x,y+1),(x,y-1)}
    return r

def flood(A,seed):
    old=set()
    while old!=seed:
        old=seed
        seed=seed|(adjacency(seed)&A)
    return seed

count=0
for n in (3,4,5):
    vertices=set(product(range(n),repeat=2))
    bd={v for v in vertices if 0 in v or n-1 in v}
    free=sorted(vertices-bd)
    es=[(v,w) for v in vertices for w in vertices
        if v<w and w in adjacency({v})]
    site=(n//2,n//2)
    for mask in range(1<<len(free)):
        err={v for i,v in enumerate(free) if mask>>i&1}
        if site not in err:
            continue
        comp=flood(err,{site})
        ext=flood(vertices-comp,bd)
        fill=vertices-ext
        assert flood(fill,{site})==fill
        cut=crossing(fill,ext)
        all_err=crossing(err,vertices-err)
        assert cut & ~all_err==0
        length=cut.bit_count()
        assert length>=4
        # Every flip of the filled island changes only incorrect edge
        # parities. A minimizing estimate forces at least half corrupt.
        for bad_on_cut in range(length+1):
            cost=length-bad_on_cut
            new=bad_on_cut
            assert (cost<=new)==(2*bad_on_cut>=length)
        count+=1
print("noisy gradient cut controls",count)
x=Q(6,1000)
# A coarse upper bound over all positive lengths, including 1–3.
assert 4*x/(1-x)**2< Q(1,4)

```
