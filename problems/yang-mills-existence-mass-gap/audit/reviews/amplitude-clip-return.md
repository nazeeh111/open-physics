# Dyadic thermal truncation and packing

Verified Stack+ packet 8dfb97dfdc018134414c64e8dd9b3bd8cccdb9e8ea96d82219b31e96549ae3b4 in work/infrared-resume, amplitude-pressure.md SHA 8f02cc6b1c54a1f4caa523e583eab575f8ed258230812b0da619ac9b6bd7f03f. Pass as a conditional mechanism with the domain clarification below. This review tests the dyadic and Gibbs arguments. It does not establish a Wilson pressure upper bound or independently derive all phase matching and interpolation inputs.

For the finite-period field and its translates use a common weighted domain, with the symmetric real-time representative specified in the packet. In treating a spatial central difference as a single insertion, apply the abstract common-domain theorem in tilted-continuation directly to the finite linear combinations. The algebraic commutation and energy estimates pass to these combinations at the stated support margins. Pairwise commutation of the individual bounded polar algebras alone would leave a question about the closure of a sum on a restricted domain. This direct application resolves that issue. The spatial step at most $1/(1024s)$ and the temporal radii including the second smearing leave a strict margin in the stated cell spacing.

The amplitudes used to define the finite bins are physical and phase dependent. At fixed period the different $Y_b$ are positive multiples of one common closed symmetric operator. Their right support projections $P_{R,b}$ are mutually orthogonal at each fixed positive dyadic $R$. For the upper tail move $Y_b$ to the other vector first. In each column $\zeta$ of the witness the common domain gives $Y_b^*\zeta=Y_b\zeta$ and this vector belongs to the domain of $Y_b$. Consequently
\[
 R\|P_{R,b}Y_b^*\zeta\|\le \||Y_b|Y_b\zeta\|=\|Y_b^2\zeta\|.
\]
Time translations preserve this domain and the same argument applies to each $Y_b(\tau)$. The heat on both external legs supplies summability of all the column estimates. The low tail only requires $\|Y_bP_{R,b}\|\le2R$. Cauchy–Schwarz on the projections of the single unweighted vector $\Psi$ now gives both tails with constants independent of the number of bins. In particular the high estimate genuinely needs the sixth-order marked bound on the chosen witness. Closed symmetry suffices. There is no use of self-adjointness of the unbounded field.

For a spectral value $x>0$ of $|Y|$, the nonzero clipped summands have absolute values $2^{-b}x$ between $\alpha$ and $K$. Their geometric sum is at most $2K$, also when arbitrary phases are attached. Factoring out the common partial isometry proves the operator-norm bound, and random signs give the Hilbert-space square sum against every fixed vector simultaneously in expectation. This controls the filtered tail after clipping. Choose $\alpha,K$ first, then the real-time window, then the cylinders, and finally sufficiently large periods on the sequence defining the iterated lower limit. No unweighted bound on the untruncated mixed field outside the window is used. The bin witnesses contribute only as a single insertion for the positive band signal and as double insertions for the norm budget. The initial Gibbs state has not been reweighted. The random sign sum and its two Hermitian components recover a positive part of the band norm by the triangle inequality.

In an energy eigenbasis, a Hermitian $L_0$ gives the spectral weight $Z_P(P)^{-1}e^{-PE_j}|(L_0)_{ij}|^2$ at $E_i-E_j$. Swapping indices gives detailed balance with factor $e^{-P(E_i-E_j)}$. The absolute value of $i\operatorname{Tr}\rho[L_0,D_0]$ has the asserted factor $2/s$. The initial mean energy is at most $2P^{-1}\log Z_P(P/2)$ by Jensen and $Z_P(P)\ge1$. A small rotation by $L_0$ changes the expectation of a normalized effect built from $D_0$ by a fixed power of the contrast, by the first commutator and the uniform second commutator bound. Operators and their energy derivatives in the other cells commute, so the information in each independent bit can be read regardless of the other choices. The energy shift of a product is at most a constant times $ks$ by bounded commutators with $H_P$. Equivalently the derivative norm follows from the $L^1$ derivative of the second smearing. The Holevo entropy bound and the Gibbs inequality give the claimed lower after increasing $H_N$ by a fixed power. The $O(P^2)$ input energy contributes zero after division by $P^3$ at each fixed target time.

The exceptional-length estimate costs $O((1+U)/N)$ at $U=\log t$. With the prescribed $N$, both $U/N$ and $(N\log N)^2$ are $O((U\log U)^{2/3})$. The logarithmic-density conclusion uses fixed $N$ before increasing time. The all-time lower chooses a finite $N$ at each fixed target before any regulator limit. The conclusions concern the supplied phase decomposition almost everywhere. A null exceptional phase or a pressure with an independent retuning is outside the argument.

Independent rational checks below give 780 dyadic estimates, 1,920 signed clipping sums and 160 detailed-balance identities. Deleting one operator power in the large-amplitude estimate fails on 391 cases.

```python
"""Finite-dimensional dyadic clipping and Gibbs contrast controls."""
from fractions import Fraction as F
from itertools import product
from random import Random

rnd=Random(117763)
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def apply(d,x):
    return [a*b for a,b in zip(d,x)]

def sq(v): return dot(v,v)
def pow2(k): return F(2)**k
def mask(v,r):
    return [int(r<=abs(x)<2*r) for x in v]
def clip(v,a,k):
    return [x if a<=abs(x)<k else F() for x in v]

checks=norms=gibbs=highfails=0
for _ in range(60):
    vals=[(-1)**rnd.randrange(2)*pow2(rnd.randrange(-8,9))
          for j in range(9)]+[F(0)]
    psi=[F(rnd.randrange(-5,6)) for _ in vals]
    bins=range(-2,3)
    v={b:[x*pow2(-b) for x in vals] for b in bins}
    z={b:[F(rnd.randrange(-5,6)) for _ in vals] for b in bins}
    zsum=sum(sq(z[b]) for b in bins)
    ztwo=sum(sq(apply(v[b],apply(v[b],z[b]))) for b in bins)
    for i in range(-6,7):
        R=pow2(i)
        pr={b:mask(v[b],R) for b in bins}
        assert max(map(sum,zip(*pr.values())))<=1
        val=sum(abs(dot(z[b],apply(v[b],apply(pr[b],psi))))
                for b in bins)
        assert val**2<=sq(psi)*min(4*R**2*zsum,ztwo/R**2)
        for b in bins:
            out=sq(apply(pr[b],apply(v[b],z[b])))
            assert R**2*out<=sq(apply(v[b],apply(v[b],z[b])))
            highfails+=int(R**2*out>sq(apply(v[b],z[b])))
        checks+=1
    k=pow2(3)
    vv={b:clip(v[b],pow2(-4),k) for b in bins}
    band=[rnd.randrange(2) for _ in vals]
    rhs=sum(sq(apply(band,apply(vv[b],psi))) for b in bins)
    total=F()
    for signs in product((-1,1),repeat=len(bins)):
        d=[sum(s*vv[b][j] for s,b in zip(signs,bins))
           for j in range(len(vals))]
        assert max(map(abs,d))<=2*k
        total+=sq(apply(band,apply(d,psi)))
        norms+=1
    assert total==2**len(bins)*rhs
assert highfails>0
# Diagonal thermal H, beta=log 2 and an arbitrary real symmetric L.
for n in range(2,10):
    for trial in range(20):
        energy=sorted(rnd.randrange(7) for _ in range(n))
        weights=[pow2(-e) for e in energy]
        g=[[rnd.randrange(-5,6) for j in range(n)] for i in range(n)]
        y=[[g[i][j]+g[j][i] for j in range(n)] for i in range(n)]
        # D=i[H,L]. Evaluate -i Tr rho [L,D], ignoring normalization.
        lhs=sum(2*weights[j]*(energy[i]-energy[j])*y[i][j]**2
                for i,j in product(range(n),repeat=2))
        rhs=sum(2*weights[j]*(energy[i]-energy[j])*y[i][j]**2
                *(1-pow2(energy[j]-energy[i]))
                for i,j in product(range(n),repeat=2)
                if energy[i]>energy[j])
        assert lhs==rhs and lhs>=0
        gibbs+=1
print("clipping, sign-sum, Gibbs identities",checks,norms,gibbs)
print("failed high-R bounds with one missing power",highfails)

```

## Article delta

Verified linked packet ea57e581c4e5c023fcb96a8efe4438791369ae9bcb8c34dce50192a4dd1de069 at article SHA ba404aa547a7956cfaaae964183c1214e66c0cee673e8740218fa3f0a51831e8. §§4.2–6 pass. The finite linear combinations are now explicitly covered by direct application of the common-domain result. Both trace identities follow by cycling the heat factors in the two displayed vectors. The one-spectator and two-spectator limits retain positive outer heat during spectral extraction, and the intermediate boundary functional only needs the stated locally uniform bounds with the prescribed order of limits. The clipping constants are exact, since the small dyadics sum to twice the cutoff after multiplying by two, and the large reciprocal dyadics sum to twice the reciprocal cutoff. The Gibbs argument uses the current opposite-sign estimate of local-preparations, Theorem 1.1, with condition $ts\le a/(6C_*^2)$ and coefficient $1/(36 C_*^3)$. The use of real heat powers in the definition of $\phi$ directly permits $s=1/(tH_n)$. This audit does not independently verify §4.1 character descent or the Euclidean convergence assumptions.
