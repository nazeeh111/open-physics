# Analytic continuation at a fixed stress separation

I verified Stack+ packet **f5b912f618b662f43aade237b4a76ccdc18d8e67f0ec3bff5897bfd7a97cfea1** at the workspace root. The pinned manuscript SHA-256 is **79e8381568a9d3855fbb14d3014064cf2be6f0e0e5d17ade8d996281657d385d**.

**Decision.** Section 6.1 passes. Section 6.3 needs a convention correction to the displayed common continuation when using the positive-time slab convention of the cited construction. With that correction the analytic argument, decay constants, and use of the estimates in the recurrence pass. The correction does not affect the claimed norm bound or the spectral conclusion under its hypotheses. This review supplies no Yang–Mills smallness estimate.

## Continuation sign

At the pinned revision of [YM/OS/Slabs.lean](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OS/Slabs.lean) the definition of linked appends the later word after raising it by the first width. Spread.concatenate makes the resulting operator the composition of the first operator with the second. Thus the earlier Euclidean factor is on the left. In that convention, for $s>0$,

$$
 A(s)=-e^{-rH}J_j e^{-sH} J_i(\mathbf x)e^{-(r-s)H}.
$$

Consequently $-P_b e^{rH} A(s)e^{rH}P_b = K_+(is,\mathbf x)$. For $s<0$ the first factor on the left is $J_i(\mathbf x)$ with preceding padding $r+s$, so one gets $K_-(is,\mathbf x)$. Equivalently at $z=-is$ use $A(-s)$ throughout. The printed $A(s)$ with $z=-is$ is correct if one chooses later factors on the left. The positive-time convention needs to be explicit for comparison to the cited source. Both conventions give the identical continuation rectangle and norm estimates.

As a separating test on a finite tensor product, take $H=3n_i+2n_j$ with two independent level projections and let $J_i,J_j$ be the two unit flips. Then $[J_i(t),J_j]=0$ at all times. Both ordered analytic products have $11,00$ entry $e^{3iz}$. With the earlier factor on the left the Euclidean expression has entry $e^{-3s}$ after undoing the two Wick factors and both exterior heat factors. This distinguishes $is$ from $-is$ even for genuinely coincident analytic continuations. This tensor example isolates an ordering identity. It models none of the other field assumptions.

## Reflection and finite differences

* For fixed order and real step, take the normalized finite difference **before** forming the reflected power. It is a finite linear combination of slab words supported entirely on the prescribed side. Reflection Cauchy–Schwarz is sesquilinear on this combination. The other norm in that argument concerns just the exterior word vectors, which remain on the opposite spatial side independently of the power. The estimate on a fixed exterior pair is uniform in the power since its union fits a fixed reflected slab. Spectral Jensen and the root limit then give the operator bound on the finite difference.
* In the resulting doubled product each of the $4n$ displaced sites has its own independent difference index. A time reflection changes the sign of the step in that copy, and all reflections and rotations preserve the admissible real orthogonal tensor labels. The difference coefficients are real, so conjugation creates no coupling between indices. A single derivative on the correlation with all sites moved together would give a different expression and would not justify the stated estimate.
* After the tilt, even allowing the signs to be independent, the nearest gap is at least $(7/16)(2/3)r=7r/24>r/4$. This also holds between cells. There are therefore fixed disjoint intervals of radius $r/8$. In each interval a displacement of genuine size $r/128+r/32$ leaves at least $(1/8-2(1/128+1/32))r=3r/64>h$ on each side after the cone allowance. Each residual complex heat-translation multiplier is a contraction and holomorphic in a neighborhood of this disk. Real central translations act by unitaries. The cost of the middle field is $X(h)$ in the tilted Euclidean frame. Cauchy on a disk of radius $r/32$ around every real difference location, then the integral representation of the finite difference, gives $q!(32/r)^q X(h)$.
* Multilinearity permits the summations on these $4n$ sites separately, preserving the interval order. The other $4n$ sites cost $X(h)$ individually. This yields the asserted power before taking any limit in the real step. At fixed exterior words a time tie does not collide points, since the two sites are separated by $r$. Smoothness at distinct Euclidean points gives the limit of the differences on this dense span. Uniform bounds in these matrix elements give bounded derivative forms by extension. No smoothness in operator norm of the original slab map at a tie was assumed.
* Taylor's integral remainder along the original real interval is bounded in each matrix element by the geometric ratio raised to the next order. Thus the bounded-form series converges in operator norm and agrees on the real portions of the disks. Intersections of two disks with centers on the interval contain a real subinterval if nonempty. This includes the endpoint disks by one-sided agreement. Uniqueness glues the series. The geometric majorant is at most two on the stated closed rectangle.

## Use on the real strip

With the corrected sign, the ordered products agree with the compressed Euclidean continuation on the positive and negative imaginary segments, respectively. For each overlap uniqueness gives equality in the open half-rectangle, so both extend through the real segment by **one** norm-holomorphic function. The exterior filters are bounded by $e^{rb}$ individually. The bridge gives $2 e^{2br}X(h)^2$ and is defined on a neighborhood, which handles closed integration contours. The product at coincident real time is never separately assumed. Normal convergence of the band decomposition on the open half-planes follows from polynomial growth and the exponential factor in the intermediate energy.

On the horizontal lines at height $2h$ the four unit-of-$h$ costs sum to an exponent at most $4hb$. The two horizontal tails have coefficient at most $2\sqrt2 e^9$ after extracting $e^{-8ar}$. Both vertical edges together have coefficient at most $8e/\sqrt\pi$ after the same extraction, since $2br-r^2/(4096T^2)\le-12ar$. Their sum is below $2^{16}$. For the inside estimate the higher energies contribute exponent $\sigma^2/T^2-(d-b)\sigma+2h(d+b)$ and the printed optimizing shift gives the claimed suppression. The low block has bounded intermediate energies, permitting a shift back to real time. These estimates suffice for norm integration with the spatial weight in the angular commutator.

Finally $\int_{|\mathbf x|<R}|x_i|\,d^3x=\pi R^4/2$. For the proposed dyadic choices one has $R=2^{28+3l}/a$ and $g^2T^2/4=256\cdot2^l$. The initial and recursive constants have slack, in particular $2^{119}\cdot4097\cdot2^{12}<64\cdot2^{144}$. This checks the quantitative use of the analytic bridge.

The following independent test passed the orientation example, all projected sign patterns, independent exact differences through order five and the contour and recursion constants.

```python
"""Independent orientation, displacement and contour cost controls."""
from fractions import Fraction as Q
from itertools import product
from math import exp,pi,sqrt,comb,isclose
from cmath import exp as cexp


def connection():
    # Two tensor-factor flips J_i,J_j. H=3 n_i+2 n_j. J_i(t) and J_j
    # commute for all t. The tested matrix entry is <11|·|00>.
    h_i,h_j=3,2
    r=3
    for s in [-.125,-.03,0,.03,.125]:
        # First factor on the left has the earlier Euclidean time.
        # Two Wick factors (-i)^2=-1.
        Eafter=h_j if s<=0 else h_i
        A=-exp(-(r+min(0,s))*(h_i+h_j)-abs(s)*Eafter)
        x=-exp(r*(h_i+h_j))*A
        def k_minus(z):
            return cexp(1j*z*(h_i+h_j))*cexp(-1j*z*h_j)
        def k_plus(z):
            return cexp(1j*z*h_i)
        assert abs(x-k_minus(1j*s))<1e-13
        assert abs(x-k_plus(1j*s))<1e-13
        if s:
            assert abs(x-k_minus(-1j*s))>0.12
    print("Correct orientation identified by two commuting independent flips.")


def shifts():
    patterns=list(product([-1,1],repeat=4))
    for signs in patterns:
        s=Q(1,16)
        times=[0,Q(1,2)+signs[0]*s,1,Q(3,2)+signs[1]*s,
               2,Q(5,2)+signs[2]*s,3,Q(7,2)+signs[3]*s]
        for l,r in zip(times,times[1:]):
            assert (r-l)*Q(2,3)>=Q(7,24)>Q(1,4)
    assert Q(1,8)-2*(Q(1,128)+Q(1,32))>Q(1,32)
    # Four independently displaced sites in one doubled power.
    eps=Q(1,1024)
    def vals(e,q):
        out=Q(1)
        for i,sign in zip(e,[1,-1,1,-1]):
            x=sign*eps*i
            out*=((-1)**(q-i))*comb(q,i)*(1+x)**q
        return out
    fact=1
    for q in range(1,6):
        fact*=q
        v=sum(vals(e,q) for e in product(range(q+1),repeat=4))
        assert v==eps**(4*q)*fact**4
    # A common displacement of the doubled word misses those differences.
    assert ((1+eps)**2*(1-eps)**2-1)/eps!=1
    print("Projected gaps and exact independent differences of orders 1–5 pass.")


def cost():
    assert 2*sqrt(2)*exp(9)+8*exp(1)/sqrt(pi)<2**16
    for l in range(15):
        T=2**(6+1.5*l)
        R=2**(28+3*l)
        g=2.0**(-l-1)
        assert isclose(2**16*T*T,R,rel_tol=1e-14)
        assert isclose(g*g*T*T/4,256*2**l,rel_tol=1e-14)
        assert g*T*T/2>=2
        assert R/8192/T**2>=8-1e-12
    assert 2**119*4097*2**12<64*2**144
    print("Exterior and recursive constants pass.")


connection()
shifts()
cost()

```
