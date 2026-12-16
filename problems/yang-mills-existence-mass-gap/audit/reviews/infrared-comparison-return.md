# Independent review of the infrared comparison fields

I checked Stack+ packet `d1855af8f0d64c382090c30d3d54120ab26a425b1b771c881011ec71d505aca4`, manuscript SHA-256 `ef966a6dab5398de40d440ece814983761ec2a04e8975ffa795ddc6ec3723cf0`, Sections 4–6 and the related scope statements. The separate Wilson cluster calculation was outside this assigned review.

## Verdict

I found no blocker in these sections. The families can depend on the prescribed finite list. The moment construction reaches all nonnegative integer powers and first logarithmic derivatives simultaneously, with arbitrary fixed additional negative orders and the stated higher multiplicities. The version with an atom at zero retains total mass and the positive integer orders only. The stress-generation theorem uses this second version and the finite-data and asymptotic comparisons concern the curl family and its Wick polynomials, excluding the independent total stress. In particular this does not identify the example scalar with a Yang–Mills stress trace.

## Section 4, interpolation

* Summability of $(1+h_j)q^{-j}$ gives locally uniform convergence of the entire product. The principal part of the nearest pole of its reciprocal has order $1+h_{-M}$, and subtracting it leaves a larger disk, yielding the stated coefficient bound. The Taylor truncation makes the origin in $A_k$ removable. Applying $(\log q)^a(z\partial_z)^a$ to $A_k-z^{-k}$ at $q^j$ gives exactly the coefficient for $(\log s)^a$, including the sign $(-k)^a$ at the low atom.
* For a fixed circle of radius $R>1$ one may bound $R^{i-k}$ by one for $i<k$. The resulting exponential growth in $k$ is dominated by $\exp(-q^k)$. Cauchy on arbitrarily large circles proves absolute convergence for every fixed positive power on the high support. All negative powers on the low support are also integrable. There is no assertion of a single exponential moment in $s$.
* Scaling the high correction to $mq^n$ leaves the zero moments intact by the binomial expansion of the logarithm. The double sum in the inversion formula is absolutely convergent since each analytic test decreases exponentially in $\sqrt{s}$ on this support. The annihilator argument in the finite-dimensional test space is valid. Real analyticity propagates the vanishing from $m\ge1$ to the positive axis. In the second case use continuity at zero, with $(1-z)\Phi_1(z)$ for the high corrections. The remaining unchanged low part ensures the signed measure is nonzero and both Jordan parts have the same finite strictly positive mass. The geometric high supports are locally finite, even if some progressions overlap.
* The inverse-power obstruction is the essential-supremum limit of the $L^n$ norms. Equality on an open interval of exponents also gives equality on its complex strip by domination using two real exponents on either side of each smaller compact interval. Uniqueness on a vertical line recovers the exponentially tilted log-mass law.

## Section 5, angular factors and the exact threshold

Uniform polynomial bounds on curl polarization sums hold as $s\downarrow0$ because antisymmetrization removes the $pp/s$ term. The graph argument directs edges in Wightman word order, so internal energies cannot exceed the sum of the absolute external energies on any preceding cut. Wick ordering removes internal loops at one vertex. Bounded external momentum sets therefore give polynomial bounds for all edge integrations, including derivative multipliers, uniformly through the infinite species sums. Finite truncations give positive local moments. Each positive atom can be isolated by a smooth mass filter on bounded momentum sets, and the extra Maxwell atom in the second version is isolated as well. Thus one-particle cyclicity follows from the on-shell polarizations. Products with the lower contractions removed then give Fock density.

Separated Euclidean differentiated kernels are analytic in $s>0$ by the heat integral. At zero the scalar heat integral is integrable at infinity, and additional spatial derivatives preserve integrability. At large $s$ one can extract a factor $\exp(-c\sqrt{s})$ with the remaining integral finite. At small $z=sr^2$ the integer-order series for $K_1$ has just the constant and positive powers times at most one logarithm after scaling. Angular derivatives and $z\partial_z$ preserve the stated form. For $z\ge1$ the claimed global remainder follows from exponential decay and the finite truncated polynomial. The moment equalities therefore cancel each term in each differentiated kernel. Products are handled by telescoping, which does not require matching products of logarithms in the same mass variable. Equal-time products with distinct spatial endpoints and fixed padding use separated cross correlations, so the same finite-data comparison applies.

For $G_0(r)=1/(4\pi^2r^2)$, the angular coefficients are $-2G'_0/r=1/(\pi^2r^4)$ and $-(G''_0-G'_0/r)=-2/(\pi^2r^4)$. The heat formula gives strict negativity of the latter coefficient at every $r$ after averaging. With ordered indices $a<b$, the angular quadratic difference is $2\sum_a F_{1a}F_{2a}$. Four Wick choices give $4(-2)\cdot2=-16$ in the normalization of the paper. The companion graded-shear computation gives $-4$ because its scalar has an extra factor $1/2$ at each point. The isotropic part cancels at coincidence and the bounded padded quartic part vanishes after multiplication by $r^4$. No distinct-particle normalization is lost in this angular step.

For a massive species at rest the $01,02$ angular difference is one and both electric factors are nonzero. Using opposite Maxwell momenta along axis three makes the electric and magnetic terms add with the same sign under Euclidean continuation. Open momentum neighborhoods preserve nonzero norm, and the orthogonal quartic component cannot cancel it. Thus the exact edge is twice the infimum species mass, even if the infimum is zero without an atom. Every inverse power of the total energy of a created tensor is bounded by the corresponding inverse power of its first mass, which suffices using the uniform padded shell bounds in the no-atom model. The contradiction with an eventual polynomial doubling bound uses a large integer starting time and its dyadic multiples only.

## Section 6, local total stress

In the creation–annihilation matrix element the two field strengths contribute opposite derivative phases. Transversality eliminates the mixed terms, the potential piece cancels the polarization tensor and the two trace contributions cancel. The ordered coefficient is $2p_\mu p_\nu$ on equal physical polarizations, with $p_\nu$ covariant. The invariant density cancels $2p_0$ at the spatial integral. At opposite spatial momenta the pair creation and pair annihilation coefficients of $T_{0\nu}$ vanish by conservation. The independent rational test below includes every massive polarization, including longitudinal, and both transverse massless ones.

In the second version the number of species below any energy cutoff is bounded by a constant times $1+\log(2+R)$. Unweighted canonical stresses thus converge in all the mixed Wick graph distributions by the external-energy estimate. Every positive species in this version has $s\ge1$, so potential polarization denominators are controlled and the one Maxwell species uses only curls. The stress is summed with unit coefficients, since a spectral weight would change the translation generator on the corresponding species. At each finite truncation send the spatial cutoff outward in the charge calculation after testing on smooth packets. Locality stabilizes the commutator already at the fixed cutoff specified by the supports. Pass the species limit at that fixed support by tempered convergence. This order supplies the compact translation-charge identity without requiring convergence of unbounded charges as operators on the entire Hilbert space.

A possible further restriction, communicated separately to the author, is that the necessity argument of the companion wedge-angle paper appears adaptable to exclude a full jointly local stress in the infinite-light model. For the $F_{23}$ component and longitudinal boosts along axis one, the shell polynomial is $p_2^2+p_3^2$, independent of rapidity. In scaled transverse packets it is bounded away from zero. The degree-two numerator suggests using power $\ell=1$ there. The frozen paper makes no such claim and does not need this extension.

## Prior comparisons and scope of novelty

The underlying indeterminate moment problem is established prior work, including [Berg on variable support edges](https://link.springer.com/article/10.1007/s40065-025-00554-8) and [Ostrovska and Turan on discrete Stieltjes classes](https://arxiv.org/abs/1808.03086). The use of generalized free fields and the stress issue also have prior treatments, for example [Dütsch and Rehren](https://arxiv.org/abs/math-ph/0209035). For the integer Bessel expansion I checked [DLMF Section 10.31](https://dlmf.nist.gov/10.31), and for the massive-field context [Mund, Rehren and Schroer](https://arxiv.org/abs/1703.04407).

The existing local sweep-spectrum example matches finitely many susceptibility derivatives. The trace-spectrum example has tails with every individual inverse moment finite and an exponentially small large-momentum comparison. The graded-shear paper has the pure Maxwell contraction and a different massive plus massless stress counterexample. The additional statement here is the simultaneous prescribed geometric low tail, repeated-log conditions, exact finite measurements, and conversion to two curl theories with matching separated small-distance expansions to every order and nonzero shear activation. The local total stress comparison covers the alternative with an actual massless species. I have not established priority over all outside literature.

## Independent checks

The frozen test script passed. This separate Python 3 standard-library calculation gave 440 Proca and Maxwell tensor checks, 128 angular checks, and 120 repeated moment and logarithm conditions, all in rational arithmetic. The finite products test the interpolation algebra and do not replace the infinite-product argument.

```python
from fractions import Fraction as Q
from itertools import product,combinations
from random import Random
I=range(4)
g=(1,-1,-1,-1)
def mdot(x,y): return sum(g[i]*x[i]*y[i] for i in I)
def curl(p,e): return [[p[i]*e[j]-p[j]*e[i] for j in I] for i in I]
def pol(m,E,k):
    return [(0,1,0,0),(0,0,1,0)]+([(k/m,0,0,-E/m)] if m else [])
def stress(p,e,q,f,s,pair):
    A,B=curl(p,e),curl(q,f)
    tr=Q(1,2)*sum(g[i]*g[j]*A[i][j]*B[i][j] for i,j in product(I,I))
    return [[(-1 if pair else 1)*(-mdot(A[i],B[j])-mdot(B[i],A[j])+
             (i==j)*g[i]*tr)+s*(e[i]*f[j]+f[i]*e[j]-(i==j)*g[i]*mdot(e,f))
             for j in I] for i in I]
checks=0
for m,r in product((Q(0),Q(1),Q(3,2)),range(2,12)):
    E,k=(m*(r+Q(1,r))/2,m*(r-Q(1,r))/2) if m else (r,r)
    p=(E,0,0,-k)
    assert mdot(p,p)==m*m
    for a,e in enumerate(pol(m,E,k)):
        for b,f in enumerate(pol(m,E,k)):
            T=stress(p,e,p,f,m*m,False)
            assert all(T[i][j]==2*p[i]*p[j]*(a==b) for i,j in product(I,I))
            T=stress(p,e,(E,0,0,k),pol(m,E,-k)[b],m*m,True)
            assert all(T[0][j]==0 for j in I)
            checks+=2
rng=Random(7173)
for _ in range(128):
    F=[[0]*4 for _ in I]
    for i,j in combinations(I,2):
        F[i][j]=rng.randint(-9,9)
        F[j][i]=-F[i][j]
    def angular(sign):
        return Q(1,2)*sum((F[1][a]+sign*F[2][a])**2 for a in I)
    shear=sum(F[1][a]*F[2][a] for a in I)
    assert 4*(-2)*(angular(1)-angular(-1))==-16*shear
# Holomorphic inversion at finitely many repeated positive and negative nodes.
def mul(a,b):
    y=[Q(0)]*(len(a)+len(b)-1)
    for i,j in product(range(len(a)),range(len(b))):
        y[i+j]+=a[i]*b[j]
    return y
Phi=[Q(1)]
for j in range(-2,4):
    for _ in range(2+abs(j)%2):
        Phi=mul(Phi,[1,-Q(2)**(-j)])
inv=[Q(1)]
for k in range(1,8):
    inv.append(-sum(Phi[j]*inv[k-j] for j in range(1,k+1)))
mom=0
for k in range(1,9):
    f=mul(Phi,inv[:k])
    assert f[:k]==[1]+[0]*(k-1)
    A=[-c for c in f[k:]]
    for j in range(-2,4):
        for d in range(2+abs(j)%2):
            assert sum(c*Q(2)**(i*j)*i**d for i,c in enumerate(A))==Q(2)**(-k*j)*(-k)**d
            mom+=1
print(checks,"Proca and Maxwell tensor checks",128,"shear",mom,"Hermite conditions")
```

## Further review of the fixed double cones

I independently checked Section 6.1, lines 931–1033, in Stack+ packet `3395ff7b5319dc31194e271dd25eee4e4284463ebc0565356f3ea64b37cabacf` at manuscript SHA-256 `6f12b8fca7660cb701e4389fbd1d95fab34b36043536f6a78aa7ff6f92df070d`. This addition resolves the potential local stress issue noted above by a direct argument for the sparse spectrum. I find no blocker.

At mass zero and displacement along the second spatial axis the derivatives $\partial_2^2G_0=6/(4\pi^2r^4)$ and $\partial_3^2G_0=-2/(4\pi^2r^4)$ give the kernel $-1/(\pi^2r^4)$, whose outward derivative is positive. Small compact nonnegative bumps preserve a strict positive lower bound for sufficiently small masses. The Cauchy circle used to bound the bump derivatives lies in $\Re(1/z)\ge2/(9t)$. The factor $j!(2/t)^j\exp(-2/(9t))$ is bounded by $C^{j+1}(j!)^2$ by maximizing in $1/t$.

The geometric high supports have $O(1+\log R)$ zeros below $R$ and $\sum_{s>R}R/s=O(1)$. The canonical product estimate therefore gives $|c_j|\le C\exp(-cj^2)$ on choosing $R=\exp(\delta j)$ with $\delta$ small. The order-$2j$ derivative cost at each fixed higher seminorm, including the $4^j$ absolute coefficient sum of the wave operator power, is at most $\exp(O(j\log(j+2)))$. Hence the modified tests converge in the smooth topology on the same compact support. Their shell values are multiplied by $P(s)$ since the symbol of $-\Box$ is $s$. All high masses are annihilated exactly before the second polynomial approximation. The remaining isolated atoms admit the stated approximation on their union with zero by real polynomials. The cost can grow with the chosen label, harmless for the order of limits used here.

One-particle convergence, also for the derivative, follows from the uniform shell bounds on the compact light mass set. By Wick's rule centering removes the scalar contraction, leaving a symmetric two-particle tensor. Such tensors for distinct chosen atoms become orthogonal in the limit. At each finite stage the centered product is symmetric by spacelike commutation of Hermitian factors. The bound on the expectation of its commutator with a symmetric $L$ is twice $\|L\Omega\|$ times its vacuum vector norm. The right side of the alleged identity is the corresponding mixed derivative since $[L,B_i]=0$. Passing first to the test limit at fixed finite $n$ uses no operator-domain convergence of $L$. The lower bound of order $n$ contradicts the upper bound of order $\sqrt n$. The compact smear for a putative common stress can cover the causal shadow of the first very small cone while staying spacelike to the second. This establishes the stated exclusion in two fixed cones under the exact hypothesis.

An optional extension does not require isolated light atoms. In an analogous finite low-mass measure with infinite support accumulating at zero, choose disjoint compactly supported real functions in $(0,1)$ normalized in its $L^2$. Approximate each divided by $P$ uniformly on $[0,1]$ after extending by zero near the endpoints. The same mixed derivative is the average of $d_s$ against the squared normalized function, while the two-particle vectors from disjoint mass intervals are orthogonal. I sent this optional point to the author. It is not needed for the frozen result.
