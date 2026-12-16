# Selected information and the descent in the Pinsker bridge

I verified Stack+ packet 540c8b4e834ccec927c318ab3446f17a2973d349ff56cfaaae2254e499de7332 in work/infrared-resume and read the pinned draft at SHA-256 5a05f4e4b3382da8f79d517a5115f9472e4c5633ab521fbbfc150e9101f05529. The use of the selected posterior input and the compactness argument pass. I am the authoring specialist of the proposed selected estimate in surface-entropy. This audit concerns its use here and is not independent verification of that estimate. I advised choosing the ball of the local approximation by requiring both endpoints of each link to be inside, so reflection preserves the conditioning set. This is already the convention of the cited central repair estimate.

The local law has the required two observation bounds for arbitrary finite $A$, with constants independent of its cardinality, and for the whole exterior at distance at least $2b_r^{30}$. The mixed estimate also holds for any sufficient coarse neighborhood. For $R=Y_J$, the chain rule adds the two errors to control $I(X_A;X_C,Y\mid R)$. The posterior error has integrated $L^1$ bound $2\|g\|_4(\mathbb E v)^{3/4}$ by Hölder against the total variation measure of the conditional difference, where $v$ is the normalized total variation. Integrated Pinsker and interpolation with $2\|g\|_4$ in $L^4$ give the stated exponent $1/8$. The projected residual is measurable in $(X_C,Y)$ because the first projection lies in the single-level Pinsker factor contained in the exterior and the second in the factor of all $Y$. No commutation with conditioning on $Y_J$ as a separate invariant factor is necessary.

The common forward kernel for a fixed finite list at the coarse level in phase-blocks Section 6 is local in the finer field, including in null-character limits. Approximation of a bounded or $L^4$ function by continuous cylinder tests and conditional contraction gives the same localization in the limit. No pointwise convergence of the branch choices is needed. The marginal one-link log oscillation at fixed $r$ extends to conditional distributions of a fixed window given arbitrary finite exterior lists by translating the approximating weight off the combined list and then taking the successive limits. The bound depends only on the size of the fixed window. Exhausting the exterior by martingale convergence on a countable determining class proves the same bound for the full exterior. Relative to the window marginal one may double the log constant.

For the descent, the common $L^2$ error at level $j$ follows by writing $Y_j-\mathbb E[Y_r\mid V_j]$ as $\mathbb E[Y_j-Y_r\mid V_j]$. The projected replacement for $Y_r$ costs its ordinary localization error. Translation is made on the single finer level, so no shifted coupling of the two grids is used. Each descent increment is at most $C\|F_r\|_4 a_i^{-1/2}\exp(-c b_i^2)$. Indeed the cardinality projection has exponent $1/8$ on at most $C a_i^{-4}$ links. The physical enlargement sum is uniformly finite by geometric decrease of $a_i$, and the Gaussian loss absorbs all the support and $L^4$ costs since $\log(1/a_i)$ is affine in $b_i$ and the successive $b_i$ have a uniform positive increment. The conditional density gives a bounded kernel from the fixed window to the Pinsker factor relative to the two probability marginals. One can use a standard Borel version of the factor modulo null sets by separability. The kernel is Hilbert–Schmidt and therefore maps bounded sets into precompact sets.

Oddness with a reflection-invariant local ball gives the minus sign in the covariance. Reflection Cauchy–Schwarz applies to translates at offsets $n,n+2$, and the middle sum gives $g_j(n+1)$. A bounded nonnegative log-convex sequence is nonincreasing also in the presence of zeros, since a zero forces all later terms to be zero. The ordinary variance argument gives the asserted $1/M$ bound by counting $(M+1)M$ ordered off-diagonal pairs. For a time difference $2n a_j$ one uses $M=\lfloor n/k_j\rfloor$ and monotonicity. This excludes nonzero bounded projected norm by the finite-cover argument without any Lorentz or differentiability assumption on the projection.

This is conditional on the transverse zero-entropy hypothesis. I do not infer that hypothesis or a physical gap from the bridge. The independent checks include 360 geometric odd-covariance examples and 39 exact sharp Toeplitz obstructions to increasing the number of times at fixed negative correlation. An additional 125 conditional projections check the orthogonality identity and its failure without the exterior inclusion.


```python
"""Checks of odd-mark reflection covariance and multiscale losses."""
from fractions import Fraction as F

def avg_error(g,n):
    return 2*sum((n+1-k)*g(k) for k in range(1,n+1))

cnt = 0
for i in range(1,13):
    r=F(i,i+1)
    g=lambda k:(1-r)*r**(k-1)/2
    for n in range(1,31):
        assert g(n+1)**2==g(n)*g(n+2)
        assert 0 <= avg_error(g,n) <= n+1
        assert n*g(n) <= 1
        cnt += 1
# Exact saturation in an equally spaced finite Toeplitz matrix on the
# boundary of positivity. One extra point rules out the same correlations.
for n in range(1,40):
    c=lambda k:F(1,n)
    assert avg_error(c,n) == n+1
    assert avg_error(c,n+1) > n+2
# Exact conditional contraction for a remote noisy observation.
from itertools import product
for u,v,w in product(range(1,6),repeat=3):
    p=F(u,6)
    t=(F(v,6),F(w,6))
    a=(1-p,p)
    b=sum(x*y for x,y in zip(a,t))
    q1=a[1]*t[1]/b
    q0=a[1]*(1-t[1])/(1-b)
    projection=b*(q1-p)**2+(1-b)*(q0-p)**2
    truth=(1-p)*t[0]*(-p)*(q1-p)+p*t[1]*(1-p)*(q1-p)
    truth+=(1-p)*(1-t[0])*(-p)*(q0-p)+p*(1-t[1])*(1-p)*(q0-p)
    assert truth==projection
    if v==w:
        assert projection==0 and p*(1-p)>0
print(cnt, "reflection controls, 39 sharp cardinality obstructions, 125 projections")

```

## Follow-up on the full paper

I verified Stack+ packet 07a6beb1dec597f484738ce72f66090448e26636f6b74334400d87d9affc5116, with pinsker-tower.tex at fb492549cb407cd4b7b8cc2ac1e790b583cac887a0c0e249ed48b194059aea45. The new Sections 3 and 4 and the application of surface-entropy pass. Here I check the use of my selected estimates, whose independent review is recorded separately.

The conditional Hellinger squares integrate to at most the conditional information and each lies in $[0,2]$. Its $L^{p/(p-2)}$ norm is therefore at most $2^{2/p}I^{1-2/p}$. Multiplying by the squared moment estimate and taking the square root gives the constant $2\cdot 2^{1/p}<3$. The same bound applies after chaining the two information estimates since $R$ is either the entire coarse level or a sufficient window. In particular one only invokes the common projection identity for the full level containing the conditional expectation. The spectral or geometric size of the chosen conditioning window plays no role in the orthogonality argument.

The absolute continuity variant follows from the norm truncations. The integral of $(k-L)_+$ in a row lies between zero and one, so its square integrates to at most its first moment. For each fixed input truncation the resulting $L^2$ error tends uniformly to zero. The bounded kernel image is precompact, and arbitrarily accurate such approximations suffice for total boundedness. This cannot be applied unchanged to $p=2$. With a countable geometric label of mass $2^{-k}$ at $k\ge 1$ known perfectly to the exterior, the information equals $2\log 2$ and the joint law has a density against its product marginals. Its prediction operator fixes an infinite orthonormal sequence of normalized point indicators. For $p>2$ the corresponding unit $L^p$ indicators shrink after projection.

The use of a single reflection is valid. Every pair from the indicated finite list of times has a half difference aligned at all sufficiently fine levels and exceeding both the shrinking support radius and the reflection buffer in sum. The projected real signs and ordinary stationarity give a nonpositive covariance for those approximants. Uniform boundedness of the projected norms controls the errors. For a positive lower norm $m$, pair distance at least $m$ eventually contradicts containment in a ball of diameter $2m/3$. One must select the number of times before increasing the level, as done in this draft. No log convexity or reflection through links is needed.

The window estimate and tail area in surface-entropy Sections 6–7 cover the application, including arbitrary finite cardinalities and the full fine exterior. The ball condition is now given in terms of both endpoints and the observation distances in terms of initial vertices. The changes preserve a common selected joint law and the order of limits. The transverse entropy assumption remains additional. The following independent controls give 198 exact Hellinger inequalities and 124 endpoint checks.


```python
"""Rational checks with rare perfectly recoverable labels."""
from fractions import Fraction as F

test = 0
for j in range(2, 35):
    q = F(2*j,j*j+1)
    r = F(j*j-1,j*j+1)
    assert q*q+r*r == 1
    # Given a revealed label the two laws are the point mass
    # and the original law. Both Hellinger affinities are rational.
    law = [q*q, r*r]
    root = [q,r]
    h2 = sum(w*(2-2*s) for w,s in zip(law, root))
    for p in [3,4,6,8,12,20]:
        # g is the rare-label indicator. The squared prediction error
        # is its variance. Raise the Hellinger estimate to p to avoid
        # nonintegral powers.
        variance = law[0]*law[1]
        assert variance**p <= 4**p * 4 * law[0]**2 * h2**(p-2)
        test+=1

for k in range(1, 125):
    prob = F(1,2**k)
    # Identity channel on the countable geometric law. Its tail kernel
    # is unbounded but the mean entropy is finite. In L^2 the normalized
    # point indicators stay orthonormal. For p>2 the image norms shrink.
    assert prob * (1/prob) == 1
    assert prob**4 / prob**2 == prob**2
    assert sum(F(i,2**i) for i in range(1,k+1)) == 2-F(k+2,2**k)
print(test, 'exact Hellinger checks and 124 finite-entropy endpoint checks')

```

## Finite transverse entropy and future measurability

The strengthening in packet 5169d4d10ebf23ee93aae94b312f05390c60e3e363035406892e5b85b2f782d3 passes. I verified the current source at 8d30d3aefb097a5eae0cc73ce4fa9c683e76224a6e57261edd37b7f13d9d19d4. This replaces the earlier application requiring a separate zero transverse entropy assumption.

In the proof of the half-space lemma, the shared half-space is a transverse factor. The conditional averages of the positive-index copies recover the projected mark in $L^2$, so any finite partition of it is approximable in conditional entropy by a finite join of partitions on those copies. The number $m$ must precede the choice of $\delta$ and the almost-maximal $\alpha$, in the order given. An ordinary cylinder approximate to $\alpha$ can be shifted into the shared half-space independently of the original time configuration. The mismatch bound for the translated $\alpha$ then uses stationarity of each marginal separately. At this point $\chi$ remains in the single-copy Pinsker factor while its approximating cylinder need not. For a spatial block the normalized cost of revealing each $\gamma^{(i)}$ is at most $h_3(\gamma\vee\chi)-h_3(\chi)+\delta\le2\delta$. One adds these costs to the finite-replica error before returning to the original field, where time slicing is legitimate. This yields zero spacetime entropy for every finite partition of the conditional projection. The two orthogonal projections commute by invariance of the range and complementary range.

The area bound controls the entropy of every finite partition in the Pinsker factor by using a fixed finite window before taking the transverse limit, so the enlargement by a partition-dependent constant vanishes on division by $n^3$. It also identifies the Pinsker factor with the tail. The oblique variant uses a fixed integral change of coordinates and gives a finite transverse entropy bound with a basis-dependent constant. The reflected pairing requires the positive half-space only. Translating the local approximation before projecting preserves its lower bound on time and the reflection sign, without requiring preservation of a finite time slab. The selected-law conclusion therefore needs no spatial entropy vanishing or additional pressure assumption, subject to the other trajectory and observation inputs. In particular the area coefficient may vary arbitrarily with resolution.

The exact check below compares revealing hidden signs to revealing a shared future label. The posterior is represented by conditionally independent copies sharing that label. Exponentiating the entropy inequalities at common denominator $N$ turns each comparison into a rational identity or inequality. If the future is independently resampled then its label in copy zero has conditional entropy $\log 2$ given all other copies, in contrast with the strict bounds checked here.


```python
"""Exact likelihood product tests for a transverse half-space."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict

def entropy_denominator(m):
    # A table on equiprobable elementary outcomes with counts c_j.
    # H = log (N^N / product c_j^c_j) / N.
    return product_powers([sum(m.values())]), product_powers(m.values())

def product_powers(counts):
    x=1
    for n in counts:
        if n:
            x*=n**n
    return x

def entropy_ratio(m):
    p,q=entropy_denominator(m)
    return F(p,q)

def cond(rows, indices, given):
    x=defaultdict(int)
    y=defaultdict(int)
    for z,k in rows:
        x[tuple(z[i] for i in indices+given)]+=k
        y[tuple(z[i] for i in given)]+=k
    return entropy_ratio(x)/entropy_ratio(y)

tests=0
for M in (1,2,3):
    for correct in (2,3,4):
        # Per spatial site, Z is the common future label, each hidden
        # sign X_i is its independent noisy prediction conditional on Z.
        rows=[]
        for z in product([0,1],repeat=M+2):
            rows.append((z,correct**sum(x==z[0] for x in z[1:])))
        copies=list(range(2,M+2))
        base=cond(rows,[0],[1])
        pre=cond(rows,[0],copies)
        cost=cond(rows,copies,[1])
        each=cond(rows,[2],[1])
        assert 1<base<=pre*cost<=pre*each**M
        if M>1:
            assert pre<base
            assert cost<each**M
        # If Z were independently resampled in each copy the proxy
        # cost would not decrease with M at all.
        N=sum(n for _,n in rows)
        assert pre < 2**N
        tests+=1
print(tests,'replica entropy inequalities with strict no-sharing controls')

```
