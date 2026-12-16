# Fixed-coupling pressures and the periodic observation kernel

Verified Stack+ packet **d205b84a14f45471caa901ebb0cc64012ccc2800e3f0d3e21da37518ee0875e9** at periodic-pressure.tex SHA-256 **8b0889b76e4e9cca14daf0ed7d580f3dd81bd4929954f28765aaf67a8af075af**.

**Decision.** Sections 1–3 and the kernel identity of §6 pass. The pressure and thermal statements hold as implications from the stipulated original trajectory and the deterministic comparisons. There is no sector identification or infrared lower spectral estimate in this argument.

## Scope of inputs

I compared the assumptions with posterior-information.tex and the pinned construction source at revision 319ecd5274241200b27bb5b143a59133fd670ea6, in particular RG/History, RG/Patch, RG/Block, Lattice/Scale and OPE/Therm/Request. My separate review of the posterior chart addresses the detailed clipping, support, derivative, uniformity and scale requirements. Here the observation step from $V_i$ to $V_{i-1}$ uses the original $\beta(N,p,i)$. The denominator in every posterior is determined pointwise by pushing the full original density through the original kernel. All later values on the repeated fields concern this version. The finite Haar integrals and positive final noise give the required strict positivity.

The exact original period can be any member of the specified list. The short physical lengths $s=4a_k$ and $v=4a_{k+1}$ need no history of their own. Each is an even multiple of $a_{i-1}$ at all used $i\ge k+3$. All pressures in the reflection argument are computed in physical volume at the original bare coupling. For the auxiliary probabilities the assumptions include the same translated local rules and the dependence radii of their evaluations on the short torus. In RG/Patch the minimizing choices are unique on the activated branches. The other frame uses local axial paths selected by local finite tests, and the other prediction reads a local weighted connector. In RG/Block all site probabilities are taken first, followed by the conditional product over bonds. A separate primitive uniform variable can be used for each finite choice. Neither full-period coupling equality under reshooting nor a pushed action on the short torus is required.

The local truncation error is a difference on a specified number of changed links. It does not grow in proportion to the full original volume. The deterministic convexity statement extends to arbitrary numbers of free links by the same local estimates and uniformly bounded overlap. The weighted covariance argument costs a factor $Cb^4F$ from the gradient norms with $F$ free links. Taking regularity as the open test preserves the strict small-field estimates since $H^{1/5}$ eventually exceeds every fixed power of $\log b$.

## Pressure interpolation and marks

The cut planes are through vertices. Tangential plaquettes are shared by the two neighboring slabs and the marked insertion is strictly interior. Repeating the adjoint pair yields one operator independent of the varied directional length. A normalized pressure at $s$ therefore uses weights
\[
 \frac{P(s-v)}{s(P-v)},\qquad \frac{v(P-s)}{s(P-v)}
\]
on the pressures at $P$ and $v$. The extra factors of the lengths are necessary after the logarithmic trace interpolation. The second weight is nonnegative and the first is at least $2/3$ from $L_k\ge3$, so the stated $1/2$ is conservative. Bounding the other branches by the unmarked pressure at the smallest cube is justified by the comparison $0\le F\le1$ and separate transfer monotonicity. The four directions leave at least the quoted $1/16$ of the large-box marked pressure difference.

A translated or reflected failure event on grid $i$ sees only the finer grids in addition to that grid. A seam through a grid-$i$ site preserves all these embeddings. Even though the seam offset need not be on grid $i-1$, the conditional probability remains the same translated local function of the finest links. The conditional product on disjoint dependence neighborhoods is exact. The large-box clipped cost divided by the number of cells dominates the normalization and the masked terms, since there are at most $(\log b)^4$ sites per cell. The pressure penalty from the stopping condition is at most $\ell^4 a_i^{-4}=L^4$ per cell. This leaves the stated $-H/32$ exponent. The argument for the terminal level uses only its plaquette test. A single offset captures at least half the well-separated list since the needed margin divided by $L$ tends to zero. Finite thinning and the mixed-type union bound retain the exponent in §3. The walk count has logarithm at most $C b+O(h\log b)$ against $c h H^{1/2}$, so the union over levels is summable with the stated initial threshold.

## Repeated observation kernel

Fix $X,Y$ before taking the expectation over all choices. Likelihoods with deterministic predictions have no dependence on the primitive random variables, including the unused tags. All other likelihoods use only primitive choices in polylogarithmic neighborhoods of marks. A chain of $n$ neighboring marks admits a tour of at most $2(n-1)$ edges after taking a spanning tree, with each edge of length at most four times the common neighborhood radius. A connected component of size at least $\lceil b^4\rceil$ would therefore violate the walk test already on a connected subset of that size. Hence each component together with all data read by it fits inside a ball of radius $C b^4(1+\log b)^C$, smaller than a quarter of the short period for large $b$. Each such ball lifts to precisely $M$ disjoint sheets. This includes a component crossing the chosen period cut. Distinct components have disjoint primitive variable sets, and the expectation of their products factors. Their local rules agree on the corresponding lifts. Thus the full likelihood is raised to the $M$th power, including the noise normalization. A connected winding component could spoil the result without the sparse condition.

After this identity the factors $W_i$ in Bayes' formula telescope with a single power $1/M$. The initial normalization is $Z(P)^{1/M}$, and the good intersection retains at least $Z(s)/2$. The resulting logarithmic comparison is exactly $R_k=\log Z(s)-M^{-1}\log Z(P)$. The composition integrates the higher field before changing the retained lower field, avoiding conditioning the sparse estimate on a particular atypical lower observation.

## Controls

The following standard-library script tests 108 normalized pressure interpolations, 108 connected components crossing the period cut, and 3,027 exact repetitions in a positive one-dimensional model of shared site choices. A regular bond interrupts every tested component. All 21 winding controls without a regular interruption fail the kernel identity. The checks distinguish component factorization from an independent per-bond averaging assumption.

```python
"""Short torus kernel and pressure controls with exact rational arithmetic."""
from fractions import Fraction as F
from itertools import product
from math import prod


def mul(x,y):
    return tuple(tuple(sum(a*b for a,b in zip(r,c)) for c in zip(*y)) for r in x)


def trace_product(seq):
    x=((1,0),(0,1))
    for y in seq:
        x=mul(x,y)
    return x[0][0]+x[1][1]


def pressure():
    count=0
    p0=((9,4),(5,3))
    for a,b,c in product((1,2,3),repeat=3):
        K=((a,b),(c,1))
        B=mul(K,tuple(zip(*K)))
        B0=mul(p0,tuple(zip(*p0)))
        for v,s,t in ((1,3,9),(2,8,11),(1,3,12),(3,12,20)):
            zv,zs,zt=(trace_product([B]*n) for n in (v,s,t))
            yv,ys,yt=(trace_product([B0]*n) for n in (v,s,t))
            assert zs**(t-v)<=zt**(s-v)*zv**(t-s)
            assert ys**t>=yt**s and yv**s>=ys**v
            assert F(t*(s-v),s*(t-v)) >= F(2,3)
            assert zs**(t*(t-v))*yt**(s*(t-v))<=ys**(t*(t-v))*zt**(t*(s-v))*yv**(t*(t-s))
            count+=1
    return count


def choices():
    # Positive tag probabilities 1/3 and 2/3. An unmarked bond has
    # deterministic likelihood 1/2. Marked bonds see both endpoint tags.
    noisy=((F(1,6),F(1,4)),(F(1,2),F(1,6)))
    regular=((F(1,6),F(1,6)),(F(1,3),F(1,3)))
    def K(x,m):
        return trace_product([noisy if z else regular for z in x]*m)
    good=bad=0
    for n in range(3,10):
        for x in product((0,1),repeat=n):
            for m in (2,3,5):
                eq=K(x,m)==K(x,1)**m
                if min(x)==0:
                    assert eq
                    good+=1
                else:
                    assert not eq
                    bad+=1
    return good,bad


def lifts():
    # A component may straddle the cut of the short period. It still
    # lifts to disjoint isomorphic components when no path winds.
    count=0
    for s in range(10,28):
        x={0,1,s-1,s-2}
        for m in range(2,8):
            allx={i+j*s for i,j in product(x,range(m))}
            seen=set()
            for j in range(m):
                y={(j*s+i)%(m*s) for i in (-2,-1,0,1)}
                assert not y&seen and len(y)==4
                seen|=y
            assert seen==allx
            count+=1
    return count


if __name__=="__main__":
    print("interpolation",pressure(),"lifts",lifts())
    print("local and winding",choices())
```
