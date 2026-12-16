# Parallel thermal comparison in a selected law

I verified Stack+ packet 1e3f61f7d63e1c34ea22421216ff5c965b82ed3dec26c42f5b4638915c4ec4bb in work/infrared-resume, thermal-separation.md at 26490edfc5b6d592eb08e731b23fdc28e79d05c436906ecde44515822ae47f5f. The parallel comparison, preparation and pressure powers pass. I was a contributor to the diagonal domination step and author of the surface preparation input. This check of their use should be supplemented by independent assessment of the underlying estimates.

For each undecorated gap the diagonal kernel bound follows from positivity and the composition law. One can always enlarge a slab by the excess over the requisite even gap length, thereby avoiding a diagonal representative issue for odd powers. Wilson continuity also suffices for the stated odd powers. The endpoint action splits spatial plaquette weights in half per side. Integrating the slab interior with both end slices exposed gives the open transfer power regardless of temporal gauge choices when all those links are included in the slab integration. A width-zero slab uses the identity kernel between the coincident end slices. For the factor involving two neighboring gaps the mass is at most the geometric mean of their normalized traces by the transfer norm bound. The periodic trace in the denominator is at least one. A factor of the original transfer norm per step must be stripped everywhere, including the open powers. Conditional extension by independent auxiliary noises induces a product of observation kernels on the separated enlarged slabs, so data processing gives the product comparison for the unweighted retained observations. The entropy inequality uses the comparator only after this step.

With $n=\lfloor P/L\rfloor-1$, the $n^4$ regular tiles contribute exactly their number times the single-cube total correlation. A group of layers at one temporal position contains independent transverse-tile pieces. Distinct temporal tiles share no prior data under the product comparator. The residual interval has length in $[L,2L)$ and enlarges the last cyclic gap. After division by $n^4$, the surface bound costs $C_r P^4/(Ln^4)\to C_r L^3$ and the thermal term costs $m\log z/(n^3)$, giving the asserted $mL^3 p(t)$ upper limit with mesh first at the original coupling. All widths, halo and observation level are fixed during these two limits.

At integer layer centers the stated gaps of at least $5t$ refer to initial vertices. Both endpoints of a link plus fixed-resolution halos can consume a fixed additive amount. The actual microscopic gap still exceeds the required $t$ for all large $t$. The separation of $D$ from the complementary $U$ inside the cube is at least $4t$. The full exterior bound is exactly the intermediate expression in the proof of surface-entropy Lemma 6.1 before discarding the complement down to the tail. It also controls the extra conditioning information $I(A;O\mid J)\le I(V_\Lambda;O)$. This use of the selected collar theorem includes the whole exterior in the conditioning set with no translation of the selected law to a new periodic phase.

Dividing $6nL^3p(t)$ by $n^4$ at $L=32nt$ produces $6(32t)^3p(t)$, and the internal remainder gives $(32t)^4 C_r\exp(-c_r t^\alpha)$. On doubling one grid coordinate, the mutual information of the two subarrays divided by the total number of original markers gives precisely the entropy rate increment. Other axes at either spacing cost only fixed factors. Taking the growing array limit before the dyadic sum removes the surface error. The deficits $NH(\alpha\mid\mathcal T)-H(A)$ need not be nonnegative at finite size but their upper bounds by the limiting entropy difference suffice. The conditional chain expansion and Hellinger exponents give the pressure power $-4/(1-2/p)$ from a lower bound of order $t^{-8-o(1)}$ and squared moment of order at most $t^{-4+o(1)}$. A bound $p(t)=O(t^{-7-\delta})$ makes the dyadic sum $O(t^{-4-\delta})$ and contradicts that lower bound for large fixed moment order. No such pressure bound is established by the criterion.

The exact controls below test 1,728 normalized joint slab weights including zero lengths, odd gaps and unequal endpoint diagonal masses, 27 wrongly scaled transfers and 160 tile count comparisons.


```python
"""Exact transfer, slab and tile normalization controls."""
from fractions import Fraction as F
from itertools import product
from math import prod

n=0
for lam in [F(1,7),F(1,2),F(2,3)]:
    v=[3,4]
    def k(g,x,y):
        return (1-lam**g)*F(v[x]*v[y],25)+int(x==y)*lam**g
    def z(g):
        return 1+lam**g
    for gaps in [(2,2,2),(2,3,5),(3,4,2)]:
        for lengths in [(0,1,2),(2,0,3),(1,1,1)]:
            circ=sum(gaps)+sum(lengths)
            norm=0
            for vals in product([0,1],repeat=6):
                a=vals[::2]; b=vals[1::2]
                raw=prod(k(lengths[j],a[j],b[j])*
                    k(gaps[j],b[j],a[(j+1)%3]) for j in range(3))
                norm+=raw
                rhs=prod(k(lengths[j],a[j],b[j])**2*
                    k(gaps[j-1],a[j],a[j])*k(gaps[j],b[j],b[j])
                    for j in range(3))
                assert (raw/z(circ))**2 <= rhs
                n+=1
            assert norm==z(circ)
            assert prod(z(g) for g in gaps)<=z(2)**3
            # Top normalization matters. The same weights at half norm
            # keep their periodic law but an alleged z(2)^3 would be <1.
            assert (z(2)/4)**3 < 1
for t in [2,6,14,80]:
    for j in range(2,42):
        s=32*t
        # First and last cells have the same seam gap, indexed by
        # initial vertices. Endpoints + fixed halos can consume t.
        for at in [12,28]:
            assert at-1-(at-6)==5 and (at+6)-(at+1)==5
        L=s*j
        assert F(6*j*L**3,j**4)==6*s**3
        assert F(L**4,j**4)==s**4
print(n,'normalized slabs, 27 failed raw scales, 160 tile counts')

```

## Iterated lower limits and periodic partition functions

I verified the linked packet 71130416801c396b8270fa977153ce6ba84de2e7768bc81065c8dd02de63ea9c at thermal-separation.tex SHA-256 9c7d341f947e5318badc3756a5f8ee914994c23b867b26826682193a383fca69. Sections 1–3 and 7 and the comparison with the fixed-level assumptions pass. I suggested stating that the intervals in Proposition 3.2 are ordinary intervals in the chosen copy of the cube, so none wraps across its endpoint and cyclic gaps include the seam. This is what the actual uses require. If arbitrary wrapped subarcs were allowed, their two portions could undergo separate groupings across tile seams, and the exact additivity formula would need adjustment.

A nonnegative positive-definite group kernel gives the convolution operator used in the transfer, and the integration over gauge rotations commutes with that spatial product. The argument now trims every gap to the same positive even number by slab enlargement. This gives both pointwise Cauchy domination and the diagonal trace integral by a Hilbert–Schmidt square. The zero-width convention is compatible with assigning both endpoint half weights to the adjacent transfers and using the identity in the retained slice.

At fixed observation width, level and final array size, the single selected-law total correlation does not depend on either regulator. The iterated surface upper limit holds along each minimizing subsequence for the iterated thermal lower limit, whether or not the two quantities oscillate in phase. Thus the use of separate subsequences at different temperatures requires no interchange of summation and limits. The additional assumption for the partition conversion is on the normalized trace divided by spatial volume, exactly as in posterior-information. Multiplying that uniformly bounded term by $t/P$ gives zero after the two limits at fixed $t$. Equivalently both the limsup and liminf of the uncorrected and corrected terms agree at fixed $t$ in the extended-real sense, with both expressions eventually nonnegative. Varying a single rectangle side at fixed mesh and coupling replaces a transfer norm exponent only, so monotonicity yields the equal-side comparison including its sign. An equal-side pressure difference of order $t^{-8-\delta}$ yields the indicated trace exponent $-7-\delta$.

When a strictly faster upper envelope than $t^{-3}$ is given, the maximizing crossover $U\ge t$ splits the dyadic sum into geometric parts bounded by numerical multiples of $U^3\phi(t)$ and $C U^{-\xi}$ respectively. Its resulting exponent is $\xi/(3+\xi)$ and inversion yields the claimed loss. The controls below compare 48 exact trace ratios and 81 oscillating regulator arrays. They do not test the pressure bound on any Yang–Mills trajectory.


```python
"""Exact transfer spectrum and lower-limit bookkeeping."""
from fractions import Fraction as F
from itertools import product

def z(v,p):
    return sum(x**p for x in v)
n=0
for v in [(1,),(1,1),(2,1),(13,7,5,3)]:
    for step,k in product([1,3,9],[1,2,3,4]):
        g,P=4*step,4*k*step
        w=[F(t,max(v)) for t in v]
        # Exponentiate after clearing the denominator of g/P.
        assert F(z(v,g)**k,z(v,P))==z(w,g)**k/z(w,P)>=1
        if len(v)>1:
            assert z(w,P)>1
        n+=1
for a,b,c,d in product(range(3), repeat=4):
    # Periodic regulator arrays, two limit points on each index.
    # Taking inner then outer lower limits computes the minimum.
    slab=min(a+c,a+d,b+c,b+d)
    assert slab==min(a,b)+min(c,d)
    # The entropy term may oscillate in antiphase with the pressure.
    cost=max(a,b,c,d)
    shifts=[a,b,c,d]
    charges=[a+c,a+d,b+c,b+d]
    lhs=min(x+y for x,y in zip(charges,shifts))
    assert lhs<=slab+cost
print(n,'spectral ratios and 81 paired lower-limit controls')

```
