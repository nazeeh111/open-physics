# Audit of the momentum detector, rates and relative entropy

Stack+ packet **38f77d3768c74c0ea8a4e5ed21301144c89ae54665e73b7f334c27b4d4b8e85e** verified against the project. The frozen source SHA-256 was **3e759838e583afa5a71423ab2e6fe0a310a95298170376c3f83c59f381c32611**. Sections 4–6 pass under the stated hypotheses, taking the earlier amplification theorem and the angular criterion as inputs. I reported a convention issue in one external reference to the author.

For the choice of scale the angular implication agrees with the contrapositive in Section 5 of the companion rotation manuscript. The supremum of $x^N e^{-2\sqrt x}$ is at $x=N^2$. For $x\ge a^{\tau-1}$ and $ax\le1$ one pays $O(a^{N(1-\tau)})$. At $ax\ge1$ the bound is $O(a^N)$ since $N>P$. Thus a point within a factor two of the supremum can be used inside the claimed window. At that point $a^4 x^N\ge (ax)^4$ by $x\ge1$ and $N>4$. The ratio estimate for higher bands is uniform in the selected scale.

The prescribed time convolution remains inside the double cone, using the strict compact margin of the original smooth test and cumulative half-width $r/2$. Time derivatives can all act on the smooth initial factor. For two bands with index separation at least two, the inverse commutator integral has norm at most the reciprocal of the gap. Integration by parts gives arbitrary off-diagonal powers independently of the number of convolutions. After multiplying by the graph-seminorm weight the remaining summable kernel has power $k-l-N>2$ in the band difference. This gives a symmetric operator on the smooth energy domain and a uniform bound on its square at the initial band by composition with seminorm orders $0,N$. Smooth energy cutoff of a word multiplies its Fourier test in the common translation frequency and converges in Schwartz topology as the cutoff is removed. Joint temperedness thus gives graph agreement with the original smeared field. Conversely, smooth compact-energy word vectors approximate the full smooth energy domain in its graph seminorms. These two approximations justify taking the closure and using $Q^*Q=Q^2$ on that domain. Essential self-adjointness of the field is unnecessary. Affiliation of the detector projections is explicitly assumed for the local net conclusion.

The normalized threshold is at most $1/4$, so the contribution of its complement to the square is at most $1/16$. From the tested vector with norm of the output at least $1/2$, Cauchy–Schwarz gives the claimed probability lower bound of order $r^{2K}$. The small-vacuum assumption and polynomial upper bound allow a summable majorant over bands for $n=0$. For temporal averaging the multiplier is at most $2^{-n}$ at and above $4ns/r$, giving the printed $4^{-n}$ for its square. The open endpoint convention does not lose an atom there. For the stronger tail assumption one obtains $L\asymp R^\theta$, with $\theta=\nu/(1+\nu)$, and $rL$ grows at least as $b^{\gamma-\alpha(1+\theta)}$. The strict exponent threshold is exactly what permits $1<\gamma<\alpha(1+\theta)$. At equality there is no such choice. The stated $9/10$ endpoint is the limit as $\nu$ tends up to $1/8$. The upper and lower bounds on $s$ control the energy of the amplified vector and all polynomial prefactors. The vacuum-state compression is exactly trivial for $b\le m$ because $P_b$ omits its upper endpoint.

The earlier proof of amplification gives constant two, so the inverse estimate has squared error $4p^{-2}e^{-2h}$. For the entropy test the binary divergence gives the printed coefficient and additive $\log 2$. I checked [Hollands and Longo, Proposition 3.2 and Corollary 3.4](https://arxiv.org/pdf/2501.03849#page=14). The cited comparison requires the two finite wedge entropies and the energy domain, all explicitly assumed here. Just before equation (39) their [HTML text](https://arxiv.org/html/2501.03849v1) prints $x_1>x_0+a$ in the wedge definition. The modular boost relation uses the ordinary wedge $x_1>|x_0|+a$, as in the reviewed manuscript. Reading this as the ordinary wedge, the comparison also follows by adding the two monotonicity bounds for $B$ inside the containing wedges, using (45) with $a=-R'$, $b=R'$, and bounding the two outward wedges by $B'$. The signs give $S_B\le S_{B'}+2\pi R'\langle H\rangle$. The exterior entropy must be retained unless additional control of the exterior state is given. This review verifies no vacuum suppression, detection bound or local affiliation for an interacting Wilson phase.

I checked an exact two-band family with fixed compressed signal and detection probability tending to zero. It discriminates the needed square estimate from compression alone. The strict scale window, its endpoint failure, 145 temporal-frequency tests and 396 binary entropy tests also passed.

```python
"""Current projection and rate tests, independently of analytic amplification."""
from fractions import Fraction as F
from math import log,exp,sin


# Q=(3/4) (1,k)^T(1,k) on two bands.  The first is the signal input.
for k in [1,3,31,101,1001]:
    c=F(3,4)
    w=1+k*k
    p=F(1,w)
    norm2=c**4*w**3   # ||Q*Q e_0||²
    assert c>=F(1,2)
    assert F(3,16)**2 <= norm2*p
    if k>1000:
        assert p<F(1,10**6)
print("Rank-one compression has fixed signal and vanishing detection probability.")


for nu in [F(1,12),F(1,8),F(1),F(3)]:
    theta=nu/(1+nu)
    alpha0=(1+nu)/(1+2*nu)
    assert nu*(1-theta)==theta
    assert alpha0*(1+theta)==1
    alpha=(1+alpha0)/2
    gamma=(1+alpha*(1+theta))/2
    assert 1<gamma<alpha*(1+theta)
    assert gamma-alpha*(1+theta)<0
    assert 1-alpha0*(1+theta)==0
for n in range(1,30):
    for x in [2,2.11,2.7,3.11,7.3]:
        assert abs(sin(x)/x)**(2*n)<=4.0**(-n)
print("Strict scale window, equality obstruction and 145 sinc tests pass.")


for j in range(1,100):
    d=j/100
    for L in [1.,8.,30.,100.]:
        v=exp(-L/2)
        binary=d*log(d/v)+(1-d)*log((1-d)/(1-v))
        assert binary>=d*L/2-log(2)-1e-13
print("396 two-outcome relative entropy checks pass.")

```
