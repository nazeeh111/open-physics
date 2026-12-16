# Selected exterior prediction and simultaneous shell events

Stack+ packet **bc82062b59f71fb23ebbd1a72f596e72d6ebc97506eca07db42130a0bb2adf89** verified. The source SHA-256 for fixed-shells.tex was **d0b44bb3b667f54fcecc1cd7053ebdf1d8ee61c5e68b179e11269efe612cdf10**.

**Decision.** Sections 4 and 5 pass. All moment orders and physical scales can be fixed in the order stated. The proof gives a conditional obstruction to a zero edge. It does not establish the missing lower disagreement estimate in the selected Wilson law.

## Exterior comparison

The integer grid and the choice $d=w_T$ give $\inf_{j\ge h}w_j^\alpha/\log T\to\infty$ for both exponents. The interior mean uses $T^{4\gamma+o(1)}$ centers whose minimum distance in the maximum metric is $d$, so the preceding separated-moment result gives $\|S\|_p\le T^{-2\gamma+o(1)}$. Each ball used for $S$ lies in $I_h$ because $ld+d<h$. The corresponding source ball at $-3T$ is in $O_T$. Every involved physical coordinate is a grid coordinate.

The expected total variation between the two laws of the finite interior given the shell and, respectively, all links at or beyond the shell is the conditional dependence in §2. Taking the fourth moment under their sum and using Hölder on the absolute difference, followed by Cauchy–Schwarz, gives the printed $2\|S\|_4\mathcal T_j^{1/4}$. Thus every replacement error is smaller than every fixed power even after summing over $T$ shells. The exterior filtration is nested despite overlap of the shells.

The time $b=-T-d-1$ leaves one unit of reflection margin for $J_T$. The reflected center is $2b+3T$, with reflected ball margin $2T-2d-1$. The distance to the initial center is $d_*=4T-2d-2$, larger than $3T+ld$ uniformly for large $T$. The same spatial average on both sides gives $|W|^2$, with a uniform positive lower bound on $E<1/T$ by the forward cone. The odd reflection cancels the mixed Wick sign in the square norm and leaves the interior–exterior comparison with a minus sign. The composition via $M_T$ and $N_T$ then gives the lower bound $\|M_T\|_2\ge(1-o(1))\sqrt{B_T}$. The passage from $V(1/T)$ uses arbitrarily small fixed exponent slack, with the same selected component and the same physical Hamiltonian. It works for every sufficiently large $T$ under the stated premises.

## Record, probabilities and cost

The proposed power at the maximizing radius satisfies
\[
 k^q T^{-2\gamma+o(1)}\ \ge\ k^q\|M_k\|_2
     \ \ge\ T^{q-4-o(1)}.
\]
This gives the required $k\ge T^\beta$. The ratio bound is simultaneous in all earlier indices. In particular the normalized $L^p$ bound requires no division of its exponent by $\beta$, since $T^{4-2\gamma}(k/T)^q\le k^{4-2\gamma}$ and the lower bound for $k$ absorbs the subpower factor. Thus the discarded second-moment integral vanishes uniformly even for the threshold $k^{-K}$.

Reading the exterior predictions backwards gives the exact martingale difference identity $\|M_i-M_j\|_2^2=\|M_j\|_2^2(e^{2L}-1)$. The replacement estimates survive the maximum and division by $\|N_j\|_2$. The median shift ensures both one-sided exceedance probabilities at the reference shell are at most $1/2$, and at least one squared part has mean at least $1/2$. Layer cake for the union minus intersection gives the squared range estimate. The discarded levels form an upper interval, so the Hölder tail argument at its interior followed by the limit to the endpoint covers atom probabilities. The printed constant follows from $2\sqrt{e^{2L}-1}\le3\sqrt L$ for $L\le1/100$ and $12\sqrt2+1.8<19$. Finite endpoint averaging gives invariant versions when the stated gauge symmetry is imposed. The disjoint-step sum is bounded by the single logarithmic endpoint ratio and uses at most $T$ negligible errors.

### Optional improvement

The cost constant can be reduced to 100. Use both signs of the shifted variables and let $R_\pm=\max_l(\pm(F_l-F_j))_+$. The sum of the two integrals of the disagreement probabilities is
\[
 \mathbb E\int_{F_j-R_-}^{F_j+R_+}2|u-b|\,du
 \le 2\sqrt{1+b^2}\,\|R_++R_-\|_2+
                             \mathbb E(R_+^2+R_-^2).
\]
The sum of the two retained denominator integrals is $1+b^2-o(1)$. The $L^2$ maximal inequality on each nonnegative positive-part submartingale, followed by the same replacements, bounds $\mathbb E(R_+^2+R_-^2)$ by $4(e^{2L}-1)$ plus a negligible error. Dividing gives coefficient at most $4\sqrt2\sqrt{e^{2L}-1}+4(e^{2L}-1)$, up to a factor $1+o(1)$ and a negligible additive term. For $0\le L\le0.01$ this is bounded by $9\sqrt L$ before errors, since $(e^{2L}-1)/L\le 2e^{0.02}$. For $L\ge0.01$ use the trivial cost at most one.

The arithmetic control checks 24 placements, 8,075 record inequalities, and 480 two-sign range identities or inequalities on finite martingales. The use of both signs in the last display is optional for the frozen argument.

```python
"""Finite controls of the fixed-level exterior and record estimates."""
from fractions import Fraction as F
from itertools import product
from math import sqrt,exp,log


def reflection():
    runs=0
    for a in (1, F(1,2),F(1,3)):
        for alpha in (1,F(1,2)):
            for T in (10**6,10**12,10**18,10**24):
                d=int(log(T)**(1/alpha)*log(log(T)))+1
                h=int(T**.85)+1
                l=h//(16*d)
                b=-T-d-1
                assert (-T-d)-b==1 and 2*b+3*T-d-b>=1
                dstar=2*b+6*T
                assert 3*T+l*d<=dstar==4*T-2*d-2
                assert l*d+d<h and 3*T-d>=T+d
                assert F(b)/a==int(F(b)/a)
                runs+=1
    return runs


def record():
    n=1000
    count=0
    for observed in (F(1),F(5,3),F(4),F(7)):
        for q in (8,15,39):
            X=[F(1,n) if j<n/(1+observed) else F(1,n**4) for j in range(n)]
            k=max(range(1,n+1),key=lambda j:j**q*X[j-1])
            for i in range(1,k+1):
                assert X[i-1]*i**q<=X[k-1]*k**q
                count+=1
    return count


def maxima():
    points=list(product((-1,1),repeat=5))
    ev=lambda xs: sum(xs,F(0))/len(points)
    for k in (1,2,4,10,30):
        def record(u):
            vals=[F(u[0])]
            for l in range(1,len(u)):
                vals.append(vals[-1]+F((1+u[l-1])*u[l],k*(l+1)))
            return vals
        paths=list(map(record,points))
        energy=ev((v[-1]-v[0])**2 for v in paths)
        assert energy==ev(v[-1]**2 for v in paths)-1
        cost=ev((max(v)-v[0])**2+(min(v)-v[0])**2 for v in paths)
        assert cost<=4*energy
        for v in paths:
            for b in (-1,0,1):
                U=lambda s,x: max(F(0),s*(x-b))**2
                mass=sum(max(U(s,x) for x in v)-min(U(s,x) for x in v)
                         for s in (-1,1))
                p=max(v)-v[0]
                m=v[0]-min(v)
                assert mass<=2*abs(v[0]-b)*(m+p)+p*p+m*m
    for i in range(1,1001):
        L=i/100000
        a=4*sqrt(2)*sqrt(exp(2*L)-1)+4*(exp(2*L)-1)
        assert a<9*sqrt(L)
    return len(points)*5*3


if __name__=="__main__":
    print("reflection",reflection(),"record",record(),"maxima",maxima())
```
