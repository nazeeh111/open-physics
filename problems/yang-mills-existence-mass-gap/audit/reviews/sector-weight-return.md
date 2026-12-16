# The two weighted field comparisons

Verified linked Stack+ packet 6b4c67c89e4cdc82c2f514078a53b1e3b8e930a3d7f758b6086b30c667a4582a at source SHA e626e462447042c06de8282847f316a7363f9942332bc0aa570a5580bdc59618. §§1,4–5 pass. I also checked the dependency on the local probe estimate. The detector input is the range $L\ge C_0(1+bR)^3$ from the local effect estimate. With $b=2s$ and $R=(1+\sqrt n)/s$ this is covered by a large multiple of $n^{3/2}$. For the circle of height $8n$ and chord radius $\sqrt n$, the harmonic angle at the evaluation point is twice the angle at the arc. Thus the chord mass has order $n^{-1/2}$, sufficient to offset the $O(n)$ integral on the circular arc. The local operator used here is the square $(YQ)^*YQ$ and its averaged spectral projection. The proof uses no boundedness of $Y$ itself or affiliation of its polar partial isometry.

For the polynomial envelope, a half-maximizer gives the growth bound $M(sy)\le2y^nM(s)$ and the direct estimate on the first band. The stretched-exponential sum in the vacuum cost contributes $O(n\log(n+2))$ in the logarithm and is absorbed by the $O(n^{3/2})$ probe exponent. There is no additional factor involving the polynomial-growth exponent $p$.

For the faster weight the exact remainder in the elementary cubic estimate is
\[
   5u^2v+3v^3-\big((u+v)^3-u^3\big)
       =\tfrac12v\big(u^2+3(u-v)^2+v^2\big).
\]
The $3\delta v^3$ contribution with $v=\log(j+1)$ is absorbed by half of the fixed Gevrey decay uniformly in $0<\delta\le1$. The residual $(j+1)^{5\delta u^2}$ and a constant shift in its exponent suffice simultaneously in the operator and vacuum estimates. The fixed shift covers all $j\ge1$ and the first band uses its direct bound. Therefore the integer $n$ in the probe is at most $C+5\delta u^2$, independently of $p$. After removing $M(s)$ the net exponent is at most
\[
                  C-\delta u^3/2+C'\delta^{3/2}u^3 .
\]
The choice of sufficiently small numerical $\delta$ is uniform. The comparison places the full weight on $M$ and the square root on $V$, as required before squaring the latter. A faster logarithmic power than three would give exponent $(3/2)(q-1)>q$ in this same absorption for $q>3$. This observation concerns this particular argument only.

In the stress application $e^{-2\sqrt x}$ is bounded by a numerical multiple of the faster weight for $x\ge1$, and monotonicity of $M$ handles the remaining range. For $\ell=\log(B/s)$ and $R=K\ell^{1/3}$ the omitted weighted tail above $e^R$ is at most $C_Be^{-9\ell}$ eventually. Since $a^5=B^5e^{-5\ell-5R}$, the error is $o(a^5)$. On the retained interval the vacuum norm is at most $V(s)$. Absorbing a fixed multiple into the exponent yields the asserted lower bound. This removes the extra factor $\log\ell$ from the earlier stress-heat comparison. The physical conclusion uses the full angular-charge hypothesis on the same representation. There is no inference of a pressure upper bound.

The exact script below checks 3,025 cubic identities, 288 absorption inequalities, 3,400 stress-tail bounds and the elementary exponent balance.

```python
"""Algebraic checks for the two fast weights and the stress scale."""
from fractions import Fraction as Q
from itertools import product

identities=0
for i,j in product(range(55),repeat=2):
    u,v=Q(i,7),Q(j,9)
    diff=5*u*u*v+3*v**3-((u+v)**3-u**3)
    assert diff==v*(u*u+3*(u-v)**2+v*v)/2
    assert diff>=0
    identities+=1
# Uniform constants C=2 and fixed exponent shift ≤4.
# Squaring avoids numerical roots. The allowance is absolute and
# independent of u, and the tail leaves a quarter cubic margin.
tested=0
for k in range(1,49):
    d=Q(1,2**(k+16))
    for u in [Q(0),Q(2),Q(7),Q(12),Q(1000),Q(10**8)]:
        n=4+5*d*u*u
        assert 4*n**3<=(100+d*u**3/4)**2
        tested+=1
# Faster log powers do not close with this particular probe estimate.
for p in (4,5,6,10):
    assert Q(3,2)*(p-1)>p
# Balance between n r^{-1} times the cost n on the arc and r^3.
for i in range(1,129):
    n=i*i
    r=i
    assert n*n==r**4 and 3+2*r<=5*r
    # Every shorter radius pays ≥n^{3/2} on the chord.
    for j in range(1,i+1):
        assert n*n>=i**3*j
# Tail exhaustion in integer log lengths l=k^3, K=4 and d=1/2.
stress=0
for p in range(50):
    for j in range(32,100):
        ell=j**3
        R=4*j
        assert 3*R**2>4*p
        assert -R**3+4*p*R< -36*ell
        assert 9*ell>5*(ell+R)
        stress+=1
print("cubic identities, absorption and stress controls",
      identities,tested,stress)
print("optimal exponent controls",128,4)

```

## Real-order extension

Linked Stack+ 9b261952d491d1792166179f257bd7f602d0ad015bc5da1e9eecb874420622ce verifies the revised §4. The rapid comparison holds at every $ax$ independently of $n$, since the polynomial bound on $M$ still ensures finiteness of its cubic-weight envelope. For each real $n\ge1$ and finite $C_n(V,a)$, estimate $V(axy)\le(xy)^n C_n(V,a)$ in the rapid inequality. The scalar exponent $nt-\delta t^3/2$ for $t=\log y\ge0$ has maximum $(2/3)n\sqrt{2n/(3\delta)}$. Dividing by $x^n$ and taking its supremum gives the claimed constant, even if $n\le p$. No separate finiteness of $C_n(M,a)$ is needed.
