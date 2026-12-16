# General Christoffel bound with a doubling exponent

The updated packet d897f9c735b2f467798cf41e3684cfd59f74f992faab1cd027f322cc122c9ffe verified current under work/infrared-resume, stress-heat.tex SHA-256 8e3526c61c29c15b12f02fadc22dff8b6a9338b778afa539b3c5d46af106bed7. Section 5 passes, including the two test families and the case of finite limiting $S_n$. My previous Section 3 review remains in heat-scalar-return.md.

The positive lower dyadic ratio gives at least a positive power of growth uniformly beyond a fixed starting point by iterating over dyadic intervals and using monotonicity inside each interval. This supplies all moments needed for the upper bound on $W_w$. Its lower bound on the interval $[|t|+1,|t|+2]$ uses at most one doubling for large $t$. Local boundedness of $q$ gives both estimates near the origin. Their constants may depend on the initial part of $q$.

I checked the Poisson majorization and all three contributions to its lower-bound application. Mapping the unit circle to the line gives density $y/(\pi((t-x)^2+y^2))$. The affine numerator for each factor has circle log mean equal to the log of the larger modulus of its two coefficients. This includes boundary zeros by integrability of the logarithmic singularity. For the lower semicircle one may apply the same argument to the conjugated polynomial. Jensen applies to the full Poisson probability after extending the squared weighted norm by one off the interval. Its mean is at most $1+1/(\pi y)$ by the normalization. The omitted logarithmic tail for $|t|^3$ costs at most $Cy(1+\log R)/R$. The truncated exponent costs $O(1+y S_n)$ and $y\le1/S_n$.

For the outer part, the alternating interpolation intervals have width $R/(4(n+1))$, hence two chosen points of index difference $l$ have distance at least $l$ such widths. Their value bound absorbs the factor $\sqrt{n+1}$ into the exponential. The denominator sum is $2^n/n!$ apart from the common width power. This gives the claimed log bound at infinity against the Poisson density. Even when $q$ has jumps at dyadic points one has $q(R/2)\ge q(R)/B>n/B^2$, so $S_n\ge n/(B^2 R)$ from the last interval. Therefore $yn/R$ is bounded. Circle averaging finally gives the exponent two on $r^{-1}$ for the polynomial value, hence four for the squared norm.

For the trial function all selected roots of $1+t^{2m}$ lie strictly above the axis. Each contributes a positive phase derivative of the form $\Im z/|t-z|^2$ for real $t$, with the bound depending only on $m$. The paired roots under $z\mapsto-\bar z$ give the conjugation identity and the odd imaginary part on the real axis. At fixed small $\epsilon$ the chosen integer powers are between $\epsilon q(r_j)/2$ and $\epsilon q(r_j)$ for sufficiently large initial $j_0$. Hence $D$ is comparable to the claimed dyadic sum, with a constant also for bounded $S_n$ by retaining the first included summand. The two geometric series in the magnitude estimate work respectively by the lower doubling ratio for scales below $|t|$ and the strict upper-ratio inequality $B<2^{2m}$ above it. The estimate still applies beyond the last scale. Choosing $\epsilon$ small costs a fixed initial interval controlled uniformly in $n$. It allows absorption of the eighth power in the squared trial. The remaining integral is exactly $D^{-4}/2$. All constants may depend on the fixed $q$ and no smoothness at its jumps is needed.

With $n=2N$ the inverse map from real even polynomials to $P(t^2/h^2)$ preserves the degree cap for every $h>0$. Monotone comparison of admissible sets converts finite-degree estimates to the positive-infimum alternatives. The extra logarithm at $\gamma=1$ follows from integrating $1/(t\log t)$.

The independent checks below use the exact degree-three factor and a discontinuous dyadic weight. They also test last-interval bounds up to ratio $63$ and the alternating-node factorial sum. They do not certify the analytic estimates formally.


```python
"""Rational dyadic and angular controls for the general Christoffel theorem."""
from fractions import Fraction as F
from math import comb, factorial

def multiply(u,v):
    return u[0]*v[0]-u[1]*v[1],u[0]*v[1]+u[1]*v[0]

def znorm(u):
    return u[0]**2+u[1]**2

def b(t): # m=3
    return 1-2*t*t,2*t-t**3

def phase(t):
    a,c = b(t)
    return (a*(2-3*t*t)+c*4*t) / znorm((a,c))

nchecks = 0
for i in range(-20,21):
    t=F(i,3)
    assert znorm(b(t))==1+t**6
    assert b(-t)==(b(t)[0],-b(t)[1])
    assert 0 < phase(t) <= 6
    for stop in (4,5,6,7):
        # q=2^j(j+1) on [2^j,2^(j+1)), genuine discontinuities.
        n=(2**stop)*(stop+1)
        exponent = {j:2**j*(j+1)//32 for j in range(4,stop+1)}
        degree=3*sum(exponent.values())
        assert 4*degree <= n
        D=2*sum(F(k,2**j) for j,k in exponent.items())
        z=(F(1),F(0))
        size=F(1)
        for j,k in exponent.items():
            for _ in range(k):
                z=multiply(z,b(t/2**j))
            size *= (1+(t/2**j)**6)**k
        assert znorm(z)==size
        assert z[1]**2 <= size*min(1,(3*D*t)**2)
        nchecks+=1
# The dyadic endpoint term at R is bounded even for the discontinuous q.
for ratio in (F(101,100), F(5,4), F(3,2), F(2), F(15,2), F(63)):
    for j in range(2,120):
        qR=ratio**j
        n=qR*ratio
        S=1+sum(ratio**m/F(2**(m+1)) for m in range(j))
        assert S >= n/(ratio**2*2**j)
        assert ratio/F(64) < 1
for n in range(1,70):
    assert sum(F(1,factorial(j)*factorial(n-j)) for j in range(n+1)) == F(2**n,factorial(n))
print(nchecks,"factor/phase cases, 708 discontinuous size controls, 69 factorial sums")

```
