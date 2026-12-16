# Fixed-period tilted continuations and growth conditions

Stack+ packet **9aa037079f1996b806c7e2191cad161776e51106ff6977112b730d0c3b3996e4** verified in work/infrared-resume at tilted-continuation.md SHA-256 **174bce5059fcb05bd072f440b1f39f4a0da64cc350e2f8c9b76d3637d7aa4652**.

**Decision.** The argument passes with the indicated fixed-period hypotheses and $P/2$ on the grid for the stated choice of spectators. The latter is automatic for the Wilson periods with integral reciprocal spacing. For a general dense grid one may instead choose a grid time close to $P/2$, but the final Hilbert–Schmidt pairing then has two different positive padding times. There is no inference of the postulated tilted interpolation or growth estimate for the actual trajectory from this review.

## Crossing and trace

At the moving point the two projected coordinates depend on $2h$ and $2k$ separately. For $d\le P/8$ the projected gaps from the other pair near the opposite side are larger than the required margin, and the same-pair gaps remain at least $d/2$ even on the larger real disks in the proof. Work on dense grids on both sides of the possible time tie and extend by the common uniform Cauchy bounds. Each fixed grid row and column sees a dense set of permissible points, so its boundary value at the missing tie is unique. Local joint continuity follows by passing through intermediate grid positions avoiding finitely many tie conditions and bounding the two increments independently. Montel gives the same holomorphic row and column bounds for all real base points. After scaling, the major semiaxis of the outer ellipse is $13/12<2$. The minor semiaxis of the inner ellipse is $11/60>1/8$ and the product of its two parameters is $36/25<3/2$. Shifting a separate Chebyshev contour in the larger index thus gives a convergent joint expansion on the indicated product. The substitution $(z/2,-z/2)$ uses a dense set of real z, with no need to divide the original grid by two.

For the negative branch the potentially growing heat factor is adjacent to the external thermal pad by cyclic permutation. On both branches the unbounded intermediate energy receives a decaying factor at fixed nonzero real displacement. For external bands l and m and a large intermediate k the Sylvester inverse has norm at most the reciprocal gap between disjoint bands. Integration by parts in the smeared field's real time and repeated inversion give the stated stretched exponential in the energy difference. The adjacent bands use a crude bound. In the sum over k, write the growth exponent as a constant times the two external exponents plus a constant times the exponent of the difference from the smeared endpoint. The difference is absorbed by the Gevrey decay. No intermediate dimension factor is needed for operator-norm convergence. External traces are summable because the finite heat trace for all positive times bounds each band multiplicity by an exponential with arbitrarily small rate. Thus one may remove the real displacements inside the weighted trace after integration.

At the second boundary integration the test is conjugated. The commutator of the adjoints is the negative adjoint of the first commutator. The two equal pads therefore give minus the Hilbert–Schmidt norm squared as claimed. In this calculation the difference of boundary values, not a single analytic continuation of the bare ordered operator, is needed. Vanishing of the weighted matrix forces every bounded-energy entry to vanish. Time translation by b and the change of variable in $f(\cdot+b)$ give the two-test commutator on the stated support range. The same argument applies with each label replaced by its formal adjoint provided the tilted estimates cover these lists too.

## The weighted domain

The assumed band estimate for growth exponent $1/8$ is absorbed by the order-two Gevrey decay for off-diagonal blocks, also after multiplication by each fixed output weight. Summing with a slightly higher input weight gives continuity on the intersection domain. The time orbit is differentiable there since each polynomial energy factor is absorbed by increasing the weight. All vector averages are well defined in its complete topology.

For the first derivative form estimate, on the set where the bump is at least $\exp(-K(j+1))$ the derivative divided by the bump is bounded by $C_K(j+1)^2$. On the complement the square-root bound times the crude squared norm is uniformly bounded once K is fixed sufficiently large. The derivative estimates of all orders follow from Cauchy's formula in a disc of a small fixed fraction of the distance to the support endpoint, then optimizing the exponential. The two-step cutoff difference has uniformly bounded rescaled support and Gevrey constants since neighboring widths have uniformly bounded ratios. The first term in the telescope leaves the cutoff below energy one, hence the sum is one on the intended spectrum.

The near-band orbit estimate costs $j^2/j^7=j^{-5}$. The indicated Fourier split at $j^4$ makes the exterior tail pay the crude exponential and leaves an integrable first moment on the interior. For the far terms order $c\max(j,l)^{7/2}$ in the iterated commutator absorbs the derivative factorial and the crude exponential. Weights $e^{mj}$ change by at most a fixed factor on the neighboring bands, while $e^{-Nj}$ pays every fixed weight on the far terms. The Galerkin estimate with the next integer weight then sums since on the support the eighth root of the energy differs from j by at most one. The proof by weak limits on finite bands and the graph argument of strong-locality.tex Section 4 transfer to these complete domains. This proves cross commutation of the bounded polar operators. It gives no claim of self-adjointness of the original fields.

## Stronger growth estimates supplied to the author

A power growth bound $\exp(C E^\delta)$ works for every $0<\delta<1/2$. Choose Gevrey order $q>1$ with $2q\delta<1$ and center the bands at $j^{1/\delta}$. With the bump $\exp(-(1-t^2)^{-1/(q-1)})$ the first relative commutator factor is $O(j^q)$ and the width is comparable to $j^{1/\delta-1}$. Put $a=1/\delta-1-q>q-1$. For Fourier variable s, the translated form bound grows as $\exp(C|s|j^{-a})$. Split at $|s|=A j^q$ for a large constant A. Below this split the growth is absorbed by half the Fourier decay, since $|s|^{1-1/q}j^{-a}\le C_A j^{q-1-a}\to0$. Above the split use the crude norm bound and the remaining Fourier tail. This proves a vanishing $O(j^{-a})$ near coefficient. The distant exponent $(1/\delta-1)/q$ exceeds one and pays every fixed exponential weight.

A further extension is to $\exp(C\sqrt E/\log^q(2+E))$ with $q>1$. Choose $1<p<q$, set $a=1/(p-1)$ and use the bump
\[
               f(t)=\exp\big(-\exp((1-t^2)^{-a})\big)
\]
on its interior, normalized after any required dilation. For $d=1-|t|$, a Cauchy circle of radius $c d^{a+1}$ keeps the inner exponent within a small bounded complex distance of its real central value. Thus the absolute value of the function on the circle is at most $\exp(-c'\exp((1-t^2)^{-a}))$. Optimizing the resulting Cauchy estimate gives
\[
          \|f^{(m)}\|_\infty\le C^{m+1} m!
                              \log^{pm}(2+m).
\]
Indeed with $u=(1-t^2)^{-a}$ the extra factor to optimize is bounded by $C^m u^{pm}\exp(-c'\exp u)$, maximized at $u=O(\log(2+m))$. Integration by parts yields Fourier decay $\exp(-c |s|/\log^p(2+|s|))$. On $f\ge \exp(-K j)$ the logarithmic derivative is $O_K(j\log^p(2+j))$. The complement again admits the square-root bound.

Use bands at $R_j=j^2\log^{2q}(2+j)$, adjusting the first band if necessary, with widths comparable to $j\log^{2q}(2+j)$. The inverse function of the center map is comparable at infinity to $\sqrt E/\log^q(2+E)$ and has oscillation at most two over a cutoff support. Use its exponentials for the domain seminorms. The near-band orbit cost is now $O(\log^{p-2q}(2+j))$ per unit Fourier time. Split the integral at $A j\log^p(2+j)$. Below the split the ratio of the growth exponent to the Fourier decay exponent is $O_A(\log^{2p-2q}(2+j))=o(1)$. Above the split take A large enough to absorb the crude norm bound. The far estimate has exponent at least $c j\log^{2q-p}(2+j)$, which also pays every fixed exponential weight. For the original real-time smearings use a Gevrey order strictly below two if the off-diagonal estimate needs extra slack, or use order two with the stated logarithmic gain.

## Checks

The script verifies 240 rational projection-gap and ellipse controls, 60 finite KMS sign controls and 49 sets of strict growth inequalities. The finite matrices test the negative-adjoint sign independently of any assumed analytic continuation.

```python
"""Rational interpolation and finite KMS-pair controls."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from math import log

def gap(lst,p):
    return min(min((x-y)%p,(y-x)%p)
               for i,x in enumerate(lst) for y in lst[i+1:])

n=0
for P in (8,10,12,24):
    # d=1. Even on real row/column neighborhoods of width d/8 all
    # projected gaps clear d/2. The other coordinate is fixed.
    for h,k,v in product((-Q(1,8),-Q(1,16),Q(0),Q(1,16),Q(1,8)),
                         (-Q(1,8),Q(0),Q(1,8)),
                         (-Q(1,32),Q(1,32))):
        for sign in (-1,1):
            proj=[1+h+k+sign*(h-k),0,
                  1+sign*(Q(P,2)+v),sign*Q(P,2)]
            assert gap(proj,P)>=Q(1,2)
            n+=1
r=Q(6,5)
assert r*r<Q(3,2)
assert (r-1/r)/2>Q(1,8)
R=Q(3,2)
assert (R+1/R)/2<2

def matmul(a,b):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def sub(a,b):
    return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]
def adj(a):
    return [[z.conjugate() for z in col] for col in zip(*a)]
def comm(a,b):
    return sub(matmul(a,b),matmul(b,a))
rng=Random(190399)
kms=0
for dim in range(2,7):
    def mat():
        return [[complex(rng.randint(-3,3),rng.randint(-3,3)) for _ in range(dim)]
                for _ in range(dim)]
    for _ in range(12):
        a,b=mat(),mat()
        v=[complex(rng.randint(-3,3),rng.randint(-3,3)) for _ in range(dim)]
        # Smeared matrix entries. The test in the conjugate commutator
        # is exactly conjugate transpose after reversing indices.
        smeared=[[a[i][j]*(v[i]-v[j].conjugate()+1j) for j in range(dim)]
                 for i in range(dim)]
        c=comm(smeared,b)
        d=comm(adj(smeared),adj(b))
        weight=[2**(-k) for k in range(dim)]
        trace=sum(weight[i]*d[i][j]*weight[j]*c[j][i]
                  for i,j in product(range(dim),repeat=2))
        norm=sum(weight[i]*(c[i][j]*c[i][j].conjugate()).real*weight[j]
                 for i,j in product(range(dim),repeat=2))
        assert trace==-norm and norm>0
        kms+=1
# Near, far and tail exponent requirements for all tested exponents.
for i in range(1,50):
    d=Q(i,100)
    q=(1+1/(2*d))/2
    a=1/d-1-q
    assert q>1 and a>q-1 and (1/d-1)/q>1
print("tilted grid and contour controls",n,"KMS sign controls",kms)
print("strict sub-square-root exponent controls",49)
```

### Linked article check

I verified Stack+ packet 97599394eb5d8f982832d5a15fd532dd2dcf4c38ce4171881ac01b418ab6cb0d at source SHA d8f2bf041d7322f286d8e9b35b30de96c63eb491c1c8bb79f06696180c9a6bf1. This audit covers the then-current §§1–5. My earlier logarithmic endpoint suggestion is used in §§4–5.

* The admissible grid contains P/2. The two signed projections of the new operator are d+2h and d+2k. The real cross remains inside both seam margins d/2 by the explicit bounds on h,k. Common rows and the Lipschitz bound extend the crossing, including real time ties.
* The growth variable is the inverse of j²(log(e+j)/log(e+1))^{2q}, q>1. Its concavity gives subadditivity. In particular r(l+2)≤r(k+1)+r(1+|l−k|) and r(E)=o(√E). Exterior heat beats every fixed product of the asserted band bounds. The separated-spectrum Sylvester inversion on non-neighboring bands accumulates precisely the Gevrey-2 derivative factors (m!)².
* Both boundary values are paired with the reversed conjugate commutator. Their four signed traces yield the negative Hilbert–Schmidt norm square after inserting strictly positive exterior heat on each side. This suffices on each external energy subspace without assuming a dense family of spectator configurations.
* The near commutator error has order ℓ(j)^{p−2q} for 1<p<q. Splitting the Fourier integral at Ajℓ(j)^p leaves the far cutoff exponent jℓ(j)^{2q−p}. The two strict inequalities needed for the summable cutoff derivatives and for suppression of the growth factor hold simultaneously. The resulting local continuation remains conditional on the stated matrix growth and Euclidean continuation inputs.

Pass on these sections. Later application sections and source changes after this packet are outside this finding.
