# Independent review of three-time sampling and low-energy recovery

I inspected Stack+ packet `b8a2575b1f8881dde8f7f01140762c33dce17385432552be8833247f16321848` under `work/scale-anomaly`, manuscript SHA-256 `25356b61a6dd0737b4891fc364004e9d29d635335cca1bea46b655489c386614`. My scope was the three-time sampling and power law, recovery of low-energy distributions at a fixed level, and the same-phase reading. I used the frozen selected-phase input and reviewed the sign and spectral conventions against the companion sources. The separate proof of the real-time $O(1/R)$ charge estimate is outside this return.

## Decision

Pass for these sections subject to the explicit hypotheses. No blocker found. The rate in the sampling theorem is a clipped spectral measurement. The estimate still needed in the chosen Wilson phase is decay of the signed sample sum by some positive power of $1/L$. The late-sample polynomial reconstruction alone does not imply it. The number and coefficient size of the displayed samples exclude the separate cost of polarizing the phase, approximating local projections, or choosing the period and final mesh.

A low-risk clarification at lines 1195–1200 would be to take the second joint moment of the actual conditional insertion and its conjugate at $r+1$ explicitly, then bound its first absolute moment by Cauchy--Schwarz. This avoids confusing the bound with a uniform absolute first moment of the bare cutoff observable itself.

## The three Euclidean times

* With $U(\mathbf x)=\exp(-i\mathbf x\cdot\mathbf P)$ the gap Fourier factors are $\exp(-i\mathbf p\cdot(\mathbf y-\mathbf x)-i\mathbf q\cdot(\mathbf z-\mathbf y))$. The conjugate left profile and right profile therefore supply the stated two symbols and the middle transfer $\mathbf p-\mathbf q$. The outer spatial stress labels continue as $-T^E_{ij}$, the mixed label as $iT^E_{02}$ by EveryPhase/Tensor. The time coordinate in the original convention is the last one by Space/Index. The Ward sign yields the **negative** integrated mixed component for the positive $P_2$ expectation. The leading minus sign of the sampled statistic is consistent.
* Each padded first or last point contributes half the associated slab on the inner side. The empty time is $t-2d$ on each side of the middle slab. In each gap the total heat length is $t$. The difference after applying the two cutoff factors costs $O(\exp(-Bt))$ uniformly in the three spatial positions, with a fixed padding-dependent constant. Continuing the two gaps independently before the inverse Fourier integrations is legitimate on the open heat half-planes. The profile extension on the spacelike side is smooth, has only polynomial seminorm cost, and agrees with the heat formula to all orders on the cone boundary. These details matter for Wightman distributions of positive order.
* Compact closure in $p_2>0$ keeps the projection of $e_1$ onto the transverse plane nonzero. The transverse traceless norm-one tensor is fixed by the canonical spatial boost from rest. This kills the scalar and null components and leaves the spin-two rest coefficient one. The momentum weighting $p_2$ is positive on the patch.
* The three shifted grids use distinct residue classes on every axis. At $t=an$ and the radius $\lfloor n/4\rfloor$ the three block observables fit in disjoint time slabs for sufficiently large $n$. The componentwise reciprocal spacing $K=2\pi/(3a)>8B$ excludes aliases for each cut exterior momentum of norm at most $2B$, since the profile has support of radius at most $P<B$. The transferred middle momentum has norm at most $4B$. There is room for the auxiliary cutoff through $5B$, and all shifts $Km$ with $m\ne0$ have a fixed margin. Differentiating $R^3\widehat g(R(k+Km))$ any fixed number of times still permits arbitrary inverse powers by choosing the Schwartz order sufficiently high. The inverse transform of the cut difference has the claimed $L^1$ bound. Testing first on finite partitions of the compact spectral ranges and then using dominated convergence is valid for each fixed $R$ and bounded insertion. This argument avoids a claim of bounded total variation for a two-momentum kernel.
* Each outer volume-weighted absolute sum is $O((1+t)^6 e^{tP})$. Its discarded spatial tail is smaller than every fixed inverse power of $L$ after increasing the derivative order. The middle sum costs $O(R^3)$. The two error exponents satisfy the strict bounds $\kappa(B-2P)>5$ and $\kappa(c_r/a-2P)>5$, respectively. These absorb $L^3$ and the logarithms even after the time rounding. The full support gives $O(L^9)$ samples and polynomial coefficient cost $O(L^{3+2\kappa P}(\log L)^{12})$ for large $L$. The cutoff tail on the positive spectral integral decays at least as $\exp(-2(t-t_0)(B-P))$. The energy-momentum measure has physical mass dimension nine after the factor $p_2$, as does the spatially smeared three-point quantity before dividing by $p_*^9$.
* Below the prescribed mass cutoff the lower support follows by taking an open subpatch arbitrarily close to the supremal radius and a fixed positive-measure mass neighborhood. No uniform lower bound on their weight is needed. For $M_2<\mu$ the logarithmic exponent is strictly below the floor exponent, itself strictly below one. Thus the $L^{-1}$ error with powers of $\log L$ cannot alter the limit. For $M_2\ge\mu$ the floor is required. At $M_2=0$ this argument also proves eventual positivity of the signed sum and growth after multiplication by any fixed positive power of $L$.

## Fixed-level recovery of finite-order distributions

The map $x_i=\exp(-aE_i-1/h)$ stays below one throughout a fixed thickening of the product cone. The factor $\exp(-a n_0\sum E_i)$ gives Schwartz decay there. Consequently the damped functional is continuous for a finite derivative order on the cube times the torus. Inverting the spatial angles on the principal branch is legitimate near the common test support on the cone since $kaB<\pi$ and $\sum E_i<B$ with each $E_i\ge0$. In particular a different spatial representative cannot lie in that cone at the same energies. The strict margins allow a neighborhood, as required for derivatives of distributions.

The monomial of degrees $d_i$ samples gaps $a(n_0+d_i)$ with spatial increments $a(\mathbf1+k\ell_i)$. Every proper consecutive run of $r$ increments, $1\le r<k$, is congruent to $r$ modulo $k$ in each component. Therefore no pair ties occur. The built-in factor $\exp(-\sum d_i/h)$ is bounded by $\exp(-\min d_i)$ even for unequal gaps. This supplies the additional one in $\xi=\exp(-1-c_r)$. The support satisfies $u\ge b=\exp(-1-aB)>\xi$. At equality the filter proof would fail.

For the binomial filter, $b^q>10\xi^q$ yields
$\log(1+3\xi^q)-b^q(\log2)/2\le-(\log2/2-0.3)b^q<0$.
All constants can be tiny but are fixed before $L$ varies. Fourier truncation after the cosine substitution gives algebraic polynomials by coordinatewise evenness. For an excluded frequency its largest coordinate dominates the phase derivative on the amplitude support. Repeated integration by parts gives every inverse power of the frequency times fixed powers of $L$ and $\log L$. A derivative of the Chebyshev basis on the cube costs a polynomial of fixed degree, so the claimed $C^m$ approximation follows by summing the tail for sufficiently many integrations. The monomial coefficient norm grows at most exponentially by the recursion. Multiplying by the late filter keeps every fixed derivative error smaller than every inverse power, using the separate Chebyshev bounds on $[0,1]$ and $[b,1]$. Each additional degree in $u$ increases all gaps together. Choosing $D$ with $cD>C_1$ offsets the coefficient cost regardless of the initial distribution order. Combining monomials gives $O(L^{4h})$ possible sample indices. This is an exact asymptotic construction for any fixed finite order with the stated compact test bounds. It is potentially ill-conditioned.

## One selected phase and the regulators

The frozen phase-blocks theorem, lines 266–313, supplies both factorization and ordinary $L^p$ localization with the stated dependence on arity, label bounds and order. Use a common raised depth before choosing cutoff representatives, and include the required subsets, adjoints and translates on the countable list. Time gaps alone imply the required max-distance separation. For fixed level $r$ the tail supremum of $a_j B_j^2$ for $j\ge r$ is finite. Hence sufficiently large $n$ gives all finer-level spacings. Iterative splitting followed by singleton localization costs at most a constant times $\exp(-c_r n)$ with a fixed fraction of the original exponent. The factor $1/4$ and integer rounding are harmless. The displayed $c_r/a_r$ tends to infinity. No growth in arity is hidden in the choice of moment orders.

At each fixed sample and finite link patch take $J>r+1$ for the selecting cylinder. Its dependence is on the finer part of the trajectory. Thus conditional on $V_{r+1}$ the coarse draws still have the given kernel. The patch density and derivatives are controlled at fixed $D,r$. For the inserted density the conditional multiplier is the **weighted** conditional moment of the actual mark at $r+1$, integrable uniformly along the selection by the joint moment assertion. Equicontinuity and convergence against cylinder tests give uniform convergence on the compact link products, and the uniform positive lower bound permits division. This justifies ordinary local projection products before passing to samples with larger support. At each $L$ the test list is fixed before removal of the regulators with errors relative to the selecting mean. The mesh limit at fixed period precedes the increasing-period limit, and the list-dependent regulator choices use the outer approximation before choosing the mesh. Neither selecting weights at zero individual probability nor growing coefficient norms are treated as having uniform unnormalized errors.

The ultraviolet counting coefficient differentiates to $\dim\mathfrak g/(80\pi^2)$ in the normalized squared mass variable. The spatial shell measure and $p_2$ give three more powers of the energy scale. Near zero the change $u=E-|\mathbf p|$ cancels the denominator $2E$ exactly, and $\int_0^\infty4|\mathbf p|^2u^2 e^{-2tu}\,\mathrm du=|\mathbf p|^2/t^3$. These normalizations give neither a power bound in $L$ nor exclusion of timelike accumulation by themselves.

## Independent tests

The frozen script passed all 315 projector, 402 grid, 167 polynomial and 166 threshold controls. The following additional Python 3 standard-library check uses a nonsymmetric three-point matrix over a prime field. It returned the same value 758 before and after valid sampling. Reversing the middle sign returned 265 and an actual reciprocal-grid alias changed the sampled value to 647. The 90 residue tests, eight filter cases and thirty unequal-gap cases also passed.

```python
from fractions import Fraction as Q
from math import comb
from itertools import product

# A finite Fourier calculation with a nonsymmetric three-point matrix.
prime=1009
period=63
root=next(w for w in range(2,prime)
          if pow(w,period,prime)==1 and all(pow(w,n,prime)!=1 for n in range(1,period)))
exp=lambda m:pow(root,m%period,prime)
def sample(f,shift=None):
    sites=range(period) if shift is None else range(shift,period,3)
    return sum(f(s) for s in sites)*pow(len(sites),-1,prime)%prime
def run(alias=False,reversed_sign=False):
    left = {1:2,2:5,3:3}
    right = {1:7,2:4,3:9}
    mid = {0:6,1:2,-1:8}
    if alias:
        mid[21]=1
    def eval3(shifts):
        total=0
        for p,q in product(range(-4,5),repeat=2):
            l=sample(lambda x:sum(c*exp((p-i)*x) for i,c in left.items()),shifts[0])
            m=sample(lambda y:sum(c*exp((i+(p-q if reversed_sign else q-p))*y)
                                    for i,c in mid.items()),shifts[1])
            r=sample(lambda z:sum(c*exp((i-q)*z) for i,c in right.items()),shifts[2])
            total+=l*m*r*(13+4*p-3*q+p*q)
        return total%prime
    return eval3((None,None,None)),eval3((0,1,2))
x,y=run()
assert x==y
assert run(alias=True)[1]!=x and run(reversed_sign=True)[1]!=x
for k in range(2,8):
    for shift in range(-7,8):
        v=[j*(1+k*shift) for j in range(k)]
        assert len({n%k for n in v})==k

# Independently expand P_n by upward binomial recursion.
def combine(row):
    out=[0]*(len(row)+1)
    for j,c in enumerate(row):
        out[j]+=c
        out[j+1]-=c
    return out
for b,xi,q in ((Q(19,20), Q(9,10),50),(Q(4,5),Q(3,5),10)):
    assert b**q>10*xi**q
    for n in (6,9,18,33):
        cut=-(-n*b**q//2)
        row=[0]*(n+1)
        for j in range(cut,n+1):
            p=[comb(n,j)]
            for _ in range(n-j):
                p=combine(p)
            for r,c in enumerate(p):
                row[j+r]+=c
        assert sum(row)==1 and not any(row[:cut])
        assert sum(abs(c)*xi**(q*j) for j,c in enumerate(row)) < 1
        assert sum(map(abs,row))<=3**n
        for f in (b,(b+1)/2):
            value=sum(c*f**(q*j) for j,c in enumerate(row))
            assert 0<=1-value<=Q(2**(cut-1))*(1-f**q/2)**n
# Late-sample split with a fixed product loss and finite lists of unequal gaps.
for h in range(1,7):
    for j in range(1,6):
        ds=[h*(j+i) for i in range(h)]
        z=Q(1,2)
        assert z**(sum(ds)//h)<=z**min(ds)
print("triple",x,"wrong sign",run(reversed_sign=True)[1],"with alias",run(alias=True)[1],
      "90 residue, 8 filter and 30 unequal-gap cases passed")
```
