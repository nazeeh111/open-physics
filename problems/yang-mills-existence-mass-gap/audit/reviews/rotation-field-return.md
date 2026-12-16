# Independent review of the free-field rotation defect

The Stack+ review packet **322c6c7d36e22a65302771129e62b79f43c8d93d2156461c6feed976d332a402** verified with no stale items. The manuscript SHA-256 is **9f18e216b1cc83eab34fbef16ecb2b8ae77bb2b996e4c366c173369bb5c50989**. I checked Sections 2 and 3 against Theorem 1.1, including the conventions in the introduction. I find no defect requiring a change.

The lower-index vector polarization gives $E\epsilon_l^r+p^l\epsilon_0^r=E\delta_{lr}-p^lp^r/(E+m)$. Its scalar product over $r$ with $\epsilon_j^r$ equals $E\delta_{jl}$, fixing the sign of the canonical bracket. With $F_{0j}=\Pi_j$, the constraint $m^2A_0=-\partial_j\Pi_j$ and $T_{0k}^0=\pi_\phi\partial_k\phi+\Pi_l\partial_k A_l-\partial_l(\Pi_l A_k)$ hold with the printed signs. Integration by parts is essential on the divergence term. It gives the extra gradient $(\partial_l v^k) A_k$, so the geometric spin term on $T^0_{0i}$ is $-T^0_{0j}$ for the stipulated rotation. The sign also follows from $v_{ij}^j=-x^i$.

Writing derivatives on the two modes as $\mathrm i a,\mathrm i b$, the exact mixed symbol of $S_{\alpha\mu\nu}$ is $(a-b)_\alpha(b_\mu\epsilon_\nu-b_\nu\epsilon_\mu)$. Its divergence vanishes by equal shell masses. The two algebraic identities for $B$ give the advertised symmetry and conservation of $C$. For the integrated improvement the weighted derivative gives $-B_{i0j}+B_{j0i}=S_{0ij}$ with lower spatial coordinates. Two creation or two annihilation modes at opposite spatial momenta give zero. The remaining coefficient before division by $2E$ is $2E\kappa_{ij}^r$ for either mixed ordering. Therefore $\mathrm i[\mathcal S_{ij},\phi]=-F_{ij}$.

The parity argument excludes the quadratic discrepancy from the scalar-to-vector matrix element. With incoming scalar at rest and outgoing polarization $j$ at $Qe_i$, the incoming charge kernel is zero. Only the term with incoming $\pi_\phi$ and outgoing $\partial_i\phi$ survives with factor $(-\mathrm i m)(-\mathrm i Q)=-mQ$. Multiplying by $\mathrm i a Q$ and the two mode normalizations gives the displayed kernel value. Continuity permits genuine compact momentum packets followed by a radial approximate identity, with the same charge action for every admissible cutoff.

The equal-time quadratic expressions are used as forms between finite-particle Schwartz vectors. In a fixed sector, total created energy is bounded by the initial energy plus the absolute transfer. Together with smearing this controls the active momenta and all their derivatives. Spatial plateaus with weights of degree at most one then give converging forms by the spatial delta and its derivatives on the Schwartz functions of the active momenta. The commutator with a spacetime-smeared word follows by placing the word or its adjoint on the core vectors. Locality permits enlargement before taking this limit. No equal-time quadratic operator acting on the vacuum is required. The heat bound follows from the fixed sector shift and polynomial sector factorial ratio against $\exp(-2hmn)$. The uncontracted legs have positive heat and Wick contractions between distinct points are bounded at fixed positive Euclidean separation.

A discriminating failure test is to change only the vector mass. The spatial integral of the divergence still vanishes for translations, but $S$ has divergence proportional to the difference of squared masses, so symmetry of $C$ can fail. The following independent rational-arithmetic check passed 300 pairs of signed modes and detected that failure. It also checks the canonical polarization contraction and the sign of the momentum-density discrepancy. These tests do not address the separate matrix theorem or any interacting gauge theory.

```python
"""Independent signed mode check with rational mass-shell momenta."""
from fractions import Fraction as F
from itertools import product

D=range(4)
I=range(1,4)
sig=[1,-1,-1,-1]

def e(i,j):
    return int(i==j)

def pole(a,m=F(1)):
    v=[F(i,10) for i in a]
    r=sum(t*t for t in v)
    assert r<1
    return tuple([m*(1+r)/(1-r)]+[2*m*t/(1-r) for t in v])

def pol(p,r,m=F(1)):
    return [-p[r]/m]+[e(j,r)+p[j]*p[r]/(m*(m+p[0])) for j in I]

def mode(p,s):
    # derivative divided by i.  +1 for annihilation.
    return [-sig[i]*s*p[i] for i in D]

def mixed(p,q,s,u,r,m=F(1)):
    a,b,ep=mode(p,s),mode(q,u),pol(q,r,m)
    k=[a[i]+b[i] for i in D]
    def S(i,j,l):
        return (a[i]-b[i])*(b[j]*ep[l]-b[l]*ep[j])
    def B(i,j,l):
        return (S(i,j,l)+S(j,l,i)-S(l,i,j))/2
    for i,j,l in product(D,repeat=3):
        assert B(i,j,l)==-B(j,i,l)
        assert B(i,j,l)-B(i,l,j)==S(i,j,l)
    C={(j,l):sum(sig[i]*k[i]*B(i,j,l) for i in D)
       for j,l in product(D,repeat=2)}
    for i in D:
        assert sum(sig[j]*k[j]*C[j,i] for j in D)==0
    issym=all(C[i,j]==C[j,i] for i,j in product(D,repeat=2))
    if p==q and s==-u:
        for i,j in product(I,repeat=2):
            sh=-B(i,0,j)+B(j,0,i)
            assert sh==2*p[0]*(p[i]*e(r,j)-p[j]*e(r,i))
    return issym

momenta=[pole(a) for a in [(0,0,0),(2,3,-1),(-4,0,2),(3,0,0),(1,-1,4)]]
for p in momenta:
    for j,l in product(I,repeat=2):
        S=sum(pol(p,r)[j]*(p[0]*pol(p,r)[l]+p[l]*pol(p,r)[0])
              for r in I)
        assert S==e(j,l)*p[0]
checks=0
for p,q,s,u,r in product(momenta,momenta,(-1,1),(-1,1),I):
    assert mixed(p,q,s,u,r)
    checks+=1
assert not mixed(momenta[0],pole((2,3,-1),F(2)),1,-1,2,F(2))
q=momenta[3]
# Mixed kernel of scalar pi d_i phi after restoring i^2=-1.
a,b=mode(momenta[0],1),mode(q,-1)
assert -(a[0]*b[1]+a[1]*b[0])*q[1]==-q[1]**2
print(checks,"exact mixed pairs, canonical commutators, charge and defect signs pass")
print("Unequal masses violate improvement symmetry as predicted")

```
