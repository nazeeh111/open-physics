# Conditional gauge domain and positive expansion review

The Stack+ packet **ae233615d9f15129f4ca8f846d8418ecdd92faad53f96cb290f280ca98d6c66a** verified against posterior-distance.tex at SHA-256 **aa6b4b8431098d1e4443c38eadb6807612c9b27d3fdf44b32b9a9c3362dfb369** in work/trace-resume. I checked Sections 1–2 and 5, the free-coordinate interface to Section 6 and the finite-volume recovery in Section 7 against the inputs of posterior-information.tex.

**Decision.** These steps pass under the explicit hypotheses. This is an estimate of conditional information averaged over the original observation. It does not assert uniformity over all particular conditioning values. The independent geometric sparse-family and signed-walk estimates in Sections 3–4 are used as inputs in this audit.

## Gauge coordinates and the allowed branch domain

The root gauge fixes every embedded coarse site. Conditioning on the tree variables, the non-tree transformation preserves product Haar and leaves the full input density and observation law unchanged. Thus the original trees are independent of the joint transformed field, not just of its marginal. A projected link needs only its transformed coordinate and the two endpoint tree paths. Initial displacements of these paths are bounded by a multiple of the polylogarithmic block size. At distance $2D$ with $D\ge b^{30}$, the two original tree lists are disjoint, and data processing recovers the desired bound by summing over the non-tree links. The same recovery for observation of coarse data loses only the first tree list. The one-link oscillation for the likelihood uses the last positive independent draws and a bounded number of affected neighboring choices. It makes no assumption on continuity of the random branch selection.

The chart variable lives in the exponential cube about its own background, including an identity background for an interior link. The two copies agree on all backgrounds influencing unfrozen links. In the second observation case the first varying coarse data are at distance at least D, whereas the exterior frozen region begins at D/10. The large margin makes all tests crossing the boundary of the observation set part of the exterior component. Revealed non-tree links remain common and fixed; such a link may occur on an otherwise free site. At any site outside the exceptional union every available link can range over the full cube, and the other fixed links there already pass their individual tests.

Off a polylogarithmic neighborhood of the exceptional union the full regular test applies throughout these cubes. In particular $K H^{4/5}/\sqrt b<H/(C_0\sqrt b)$ for large enough b. A bad plaquette, and every box containing it, are wholly inside a frozen component because $q=o(\rho)$. The same holds for its identifying flags. All potentially nondeterministic frame and prediction choices are deep inside the initial components and their dependencies are disjoint between these components. Holding a link at the edge of a frozen area fixed does not force its still deterministic likelihood to be independent of the free data. That term belongs to the local potential. Each regular neighborhood sees only one frozen component, since the retained read diameter is $O(r_0)=o(\rho)$. This verifies the domain for the quoted Hessian estimate even with additional arbitrary previously revealed holes.

## Unordered values and activation

At each prescribed initial geometry all tests are invariant under exchanging a complete frozen component between the two copies. The remaining free cubes have identical backgrounds, and independent choices in those cubes leave the tests unchanged. This concerns the union of the two exceptional sets and the common marked boxes. It does not require the exceptional set in each individual copy to remain the same. For reference evaluations in the logarithmic expansion it is enough that the bad sets be contained in the prescribed common marks. Setting two components to the common smaller reference can remove marks without invalidating the signed comparison. The exterior reference may contain coarse coordinates, but only the gauged fine links enter the signed sum.

The deterministic order and the references are unchanged by whole-component exchanges. At a free-link base increment the flags are fixed and remote. Each further dyadic increment is a four-corner mixed difference in the current variable and the newly included previous variables. Their supports are at distance greater than the previous radius, as required. An exceptional walk starting at a site of the current support has scale at least half that radius. The added ball therefore reaches all earlier actual reads of this increment, after which the whole relevant components are attached. References at all other sites are invariant. In the additive expansion the possible reads include selector and flag dependence, even at a value where they make the term vanish. A contribution with only exterior reads is invariant as a pair. The radius and summability estimates for the rest follow by expanding the row squares and grouping by total length before an activation. The sign of the discarded action is reversed in the log density, as required.

For a bounded log term the two summands in the activation identity have a constant inactive weight and a nonnegative active weight. The conditional activation probability is used only to bound the geometry. Its normalization is not retained as another variable factor when integrating. All reads of a retained active term lie in the new frozen region, and simultaneous exchange there exchanges the two evaluations while preserving the references. The exceptional and always-active terms are kept without asking that they be small. Terminal groups and finitely many scales beyond the period can be combined with the indicated geometric budget. Since both replicas have the same Haar base for exposed coordinates and the chart Jacobian depends only on the local coordinate, holding the unordered lists and averaging over their orientations is valid even at equal pairs. After expansion the integrand involving the remaining free variables is precisely the product of the two local potential weights. This supplies the exact sign comparison in the next section.

The final exchange in Section 7 uses the integrated data and a sign-independent component selection, which is necessary. The conditional density ratios at the root are bounded in either revealing order. Their symmetrized relative entropy loses only the polynomial logarithmic oscillation. It is absorbed since $\sqrt{D/\rho}\ge b^3$.

## Discriminating check

The script below uses an explicit positive density with a signed contribution and a separate additive tail. It realizes successive radius increments as exact ratios with fixed references. There are 256 paired data sets, 8,192 component exchanges and 1,536 remaining-free-coordinate perturbations. Exact rational arithmetic confirms both reconstruction and invariance. In 480 inactive-label controls retaining the original signed factor would have left unwanted free-coordinate dependence.

```python
"""Exact finite paired expansion with an explicitly signed input."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

space=list(product((0,1),repeat=4))
K=Q(4)  # K=exp(2 epsilon), deliberately not optimized.

def gas(x):
    # One signed summand changes the ratio when either remote input changes.
    a,b,c,d=x
    return Q(32+2*a+b+2*c-d-4*a*d+3*b*c-5*a*b*c*d,32)
def additive(x):
    return Q(10+2*x[1]*x[3],10)

@lru_cache(None)
def terms(ref,x):
    # References for the two free coordinates are zero. Reveal exterior a,
    # frozen b, free c and d in order. Distance is linear site distance.
    def inc(i,r):
        y=list(ref)
        for j in range(i):
            if i-j<=r:
                y[j]=x[j]
        g0=gas(y)
        y[i]=x[i]
        return gas(y)/g0
    base=gas(ref)*inc(0,0)*inc(1,1)
    vals=(inc(2,1),inc(2,2)/inc(2,1),inc(3,1),
          inc(3,3)/inc(3,1),additive(x))
    w=base
    for v in vals:
        assert Q(1,2)<=v<=2
        w*=v
    assert w==gas(x)*additive(x)
    return base,vals

reads=((1,2),(0,1,2),(2,3),(0,1,2,3),(1,3))
def factors(ref,x,y):
    b,u=terms(ref,x)
    c,v=terms(ref,y)
    return b*c,tuple(K*p*q-1 for p,q in zip(u,v))

def swap(x,y,block):
    return tuple(y[i] if i in block else x[i] for i in range(4))
def flip(x,k):
    return tuple(a^(i==k) for i,a in enumerate(x))

def product_weight(base,vals,act):
    w=base/K**len(vals)
    for t in act:
        w*=vals[t]
    return w

counts=flips=free=broken=0
for x,y in product(space,repeat=2):
    ref=(min(x[0],y[0]),min(x[1],y[1]),0,0)
    base,vals=factors(ref,x,y)
    assert min(vals)>=0
    total=Q()
    for mask in product((0,1),repeat=len(vals)):
        act=[i for i,m in enumerate(mask) if m]
        w=product_weight(base,vals,act)
        total+=w
        block={0,1}  # retain first two together, plus all active reads.
        for i in act:
            block.update(reads[i])
        X,Y=swap(x,y,block),swap(y,x,block)
        b0,v0=factors(ref,X,Y)
        assert product_weight(b0,v0,act)==w
        flips+=1
        for k in set(range(4))-block:
            b1,v1=factors(ref,flip(x,k),y)
            assert product_weight(b1,v1,act)==w
            free+=1
            # Keeping the original gas after an inactive label would
            # leave a spurious dependence on the still free links.
            if not act and gas(x)!=gas(flip(x,k)):
                broken+=1
    assert total==gas(x)*gas(y)*additive(x)*additive(y)
    counts+=1
assert broken
print("paired data",counts,"component flips",flips)
print("free-coordinate checks",free,"inactive-label negative controls",broken)
```
