# Independent audit of the infrared spin-two density theorem

I checked Stack+ packet `1c8bfdbfbdb5dcdc5ea69338f713103c0e4aedf36e68e78dc4ec57b674f3e3e4`, frozen body SHA-256 `cb326879cbbc33bcd52fbc6da52d9a2b9d0d4b2e126b75c10626fa4a566322a2` through line 1169. The evidence comprises the threshold and null-spectrum papers of hashes `a7fe75b29258b9bb075dab2f71552f3e934db7903183c576902d3dd5d02d42f6` and `534df762d4ad2fe7e2170b1d9cb27aabca3bbabd2bb47d38ababb3320de0e2c1`. I assessed the mathematical proof through Section 5, separately from later applications, publication layout or formal verification.

## Verdict

I find no blocker under the listed hypotheses. The conclusion concerns a density at positive timelike mass, a limit at the boundary and a conditional implication for the null projection. It leaves open a nonempty continuum accumulating at zero even when the limiting coefficient vanishes. The positive trace threshold and absence of null stress are genuine additional inputs. The application of the cited null-spectrum theorem needs the full local time-translation charge, present here.

Two low-risk clarifications would aid reproducibility.

* At lines 704–739 the rest density argument is made only near the tip. For smoothness on the **entire** open interval $0<s<\Delta^2$ explicitly invoke the filtered $00$-stress argument at lines 714–738 of the frozen threshold paper. For any $s_0<\Delta^2$ take an annulus of spatial momenta small enough that the filter's energy can be kept below $\Delta$ even at $s_0$. The nonvanishing smooth multiplier then identifies the density throughout this smaller interval.
* At lines 962–967 the vanishing of $P^\nu v_\nu$ also uses trace-freeness in the last two slots of $W$. Writing $v_\nu=W^\mu{}_{\nu\mu}-W_{\nu\mu}{}^\mu$ displays this. The second term vanishes and the contraction of the first is $-2 F^\mu{}_\mu=0$. This does not follow from the cyclic identity of a generic hook tensor alone.

## Section 2, domain and charge covariance

The moving-normal cutoff bound is valid uniformly on compact sets of future normals by going to rest frames with uniformly bounded boosts. A causal neighborhood cutoff can be chosen smooth in the normal. Terms differentiated from that cutoff vanish on the commutator support, and the remaining polynomial times Schwartz kernels lie on the enlarged common polynomial domain. The spatially truncated argument with the invariant-mass projection uses **vacuum** pairings and the real wedge property only. Each point outside the stated cone and all compact word supports occupy opposite wedges after moving the separating plane. A spectral projection preserving the closed real wedge subspace therefore leaves the projected commutator zero there. The narrow frequency replacement uses a spatial cutoff independent of the time coordinate in that frame. The common spacetime cutoff and original profile must be restored before sending the mass cutoff to zero. This order agrees with the proof.

In differentiating the normal, $\dot n\cdot x$ produces the $\dot n_\alpha J^\alpha$ contribution, with the remaining divergence term of the displayed negative sign. Vacuum suppression applies since a future timelike scalar momentum with mass at least $\mu$ has energy at least $\mu$ in every normal frame. Polynomial factors preserve the compact frequency support. The other term of the commutator vanishes between low-energy vectors by the all-Schwartz-test compression in the original frame. No boost of the entire low-energy Hilbert space is needed.

For translations, $k_\mu(x+a)-k_\mu(x)$ has linear part $2a_\mu x+2a^\nu l_{\mu\nu}(x)$ and constant part $2a_\mu a-a^2 e_\mu$. Thus $[Y_\mu,iP_\nu]=2(\eta_{\mu\nu}D+L_{\mu\nu})$, so $C_\mu=iY_\mu$ gives the stated sign. The commutators against smooth multipliers respect supports inductively, first the two linear currents and only then the quadratic one. A compact localizer around the original joint support below $\Delta$ converts the compressed image back to a genuine Schwartz-word vector. With transformed support still inside the region one can test covariance against a dense family in a sufficiently small open neighborhood of that support. The compact-profile hypothesis is sufficient for the true Lorentz generators because their divergence vanishes and a profile difference of integral zero has a Schwartz primitive.

Independently, $[C_\mu,S]/4=P_\mu D+P^\nu L_{\mu\nu}-P_\mu$ by moving the momenta to the left. Its commutator with $P_\alpha$ is $\eta_{\mu\alpha}S$, so $[Z,S]=2HS$. In the radial formula the factor $H^{-1/2}$ acts on supports bounded away from the origin, even if null momenta occur. Placing both such factors as in lines 397–408 yields $[A,v(S)]=Sv'(S)$ and $[R,v(S)]=v'(S)A+Sv''(S)/2$. Polynomial approximation of the multiplier and its first two derivatives is adequate by the localized Fourier commutator formulas in the threshold paper. No generator is applied to a noncore spectral projection.

## Section 3, differential inequality

The cutoff $s\chi(s/\epsilon)$ has small supremum, derivative tending to the null indicator, and $s v''$ bounded and tending pointwise to zero. Testing against a second core vector correctly gives $P_{\rm n}A\psi=0$, since the test family is dense on the support of the claimed projection. The real part of the density for $A\psi,\psi$ is $(su)'/2$. Symmetry of $R$ gives the displayed commutator integral with a positive $v'g$ term. The negative derivative of the step approximation reverses both sides to the flux sign in the statement. The identity
$((su)')^2/u-(s(su)')'=-u(s\partial_s)^2\log u$
then gives the differential inequality by matrix positivity.

For the rising-branch alternative, differentiating the square of the positive logarithmic slope bounds its loss by $2\sup r$ times the inverse initial height. Once the slope stays positive and bounded below, the negative part of its derivative is integrable, so it has a limit. Integrability against $\exp(-t)$ prevents that limit from exceeding one. In the other case, positive excursions above height one are subexponential. The twice-integrated cutoff in the dyadic estimate has a bounded multiplier on a comparable band. The resulting tail bounds on $u,g$ give exponential decay of the flux on the logarithmic scale because the two relevant vectors have no null part. This justifies the finite positive variation argument for each truncated logarithm even with zeros. For a packet with null part one first applies the dichotomy to $A\psi$, whose dyadic bound follows from the original one. The square-root integral estimate at lines 569–579 requires no pointwise value at zero. The little-oh refinement uses the restricted projection $0<S\le s$ on the other two fixed vectors. Its strong limit is zero whether or not those two vectors have a null component.

## Section 4, local disintegration

The local vector rule is covariant on overlaps since the transformation can change the compact cutoff only off the region in which it equals one. Support preservation makes that difference immaterial when any fixed list of currents is applied. The matrix law has the inverse transpose on lower array indices because
$\mathcal E(\Lambda O)=U(\Lambda)\mathcal E(O)U(\Lambda)^{-1}$
and the pairing tests the original vectors transformed by $U(\Lambda)^{-1}$. The matrices for the tensor-component transformation are real before complexification, as required for the written convention.

Disintegration by the finite positive trace measure dominates every entry. Tests multiplied by a smooth function of $s$ give conditional covariance on a common conull set for a countable dense list. Use compact patches inside overlaps when extending by continuity. For fixed $s$ the lift to $L(q)k$ is locally left-invariant, since $k$ changes by a left rotation depending on $q$ and the transport factors cancel. On the connected open set this forces a constant matrix times Haar measure. The distributional version follows from the left-translation vector fields spanning each tangent space and preserving Haar measure. Right rotations then imply invariance of the rest matrix. This avoids an illicit application of a large boost to a global low-energy cutoff. Positive rest singular measures would give positive integrated singular weight on an interior patch by invertibility of transport, contrary to the componentwise mass theorem.

## Section 5, tensor weights and contractions

The two-spinor argument identifies the Lorentz boost on an irreducible block with $b\otimes b^{-1}$ in the paired rotation coordinates. For spins $j,k$, the maximal boost exponent $j+k$ has a vector of first highest and second lowest weight. Applying the total raising operator up to $2k$ times and then the total lowering operator up to $2j$ times gives a triangular spanning family. Thus the rotation average of its rank-one projection is positive definite. The trace estimate remains valid blockwise in the presence of multiplicities and cross terms since the trace is taken in a fixed equivalent orthogonal direct-sum norm. On the fixed spatial annulus, squared growth yields $s^{-j-k}$. The symmetric rank-three spin-two part has only $j+k=3$, and the symmetric rank-four $000i$ part kills the scalar metric square. This verifies the refined exponents.

For the radial derivative, $\dd s=2E\,\dd E$ at fixed spatial momentum, and the homogeneous boost matrices have zero radial derivative. Integrating the radial commutator in four dimensions gives the Hermitian cross density $2r+s r'$ before subtracting $dr$. Positivity yields the logarithmic square-root inequality, including across zeros by regularization. Smooth rest versions follow by iterating the cross identities on compact interior intervals. The supports of the underlying packets stay fixed under iteration, so this step does not require uniform bounds with respect to the number of currents.

The contracted Lorentz generator acts on a symmetric traceless tensor by $-4V_{\lambda\beta}$. On the rank-three array its extra first-slot terms are
$\eta_{\lambda\mu}W^\alpha{}_{\alpha\beta}-W_{\lambda\mu\beta}$.
After contraction by $P^\beta$ the trace vanishes and the remaining contribution is $10F_{\lambda\mu}$. Together with $P^\beta D=(D-1)P^\beta$ this gives
$4(D-4)F+4(D-1)F-20F=8(D-5)F$.
At rest one and two contractions supply the respective factors $\sqrt{s}$ and $s$. Applying the spin-two weight estimate gives the inverse third and fourth powers in lines 907–910.

For the hook tensor the last slot contributes $-3U_{\mu\nu\lambda}$ and the cyclic identity supplies the remaining $-U_{\mu\nu\lambda}$. The traces have exactly the signs of lines 970–972. At rest $X_{00i0}=X_{000i}=-2v_i/\sqrt{s}$ and $X_{0i00}=X_{i000}=0$, so the symmetrization coefficient is $-1$. Spatial dualization with $\varepsilon_{123}=1$ gives the displayed vector term and spin-two matrix $N$. The expanding null contraction is $\pm M_{21}+N_{31}-v_2/2$. Rotation invariance kills its mixed terms even between equivalent spin-two copies because the two off-diagonal directions are orthogonal. The weight-two boost supplies $(E+|\mathbf p|)^4/s^2$ after squaring. The packet cutoff stays away from the origin, so it is a legitimate member of the radial domain. Its possible null component is covered by the first dyadic corollary.

Finally $M=J+6F/\sqrt{s}$ with $J$ three times the spin-two part of the complete symmetrization. The logarithmic square-integrability applies to the excess positive part of $\sqrt c$ and its derivative, giving boundedness and $r_F=O(s^3)$. The commutator with $u(S/\epsilon)$ shows that $D$ preserves absence of null weight in the given domain. The $00$ packet of $V+\lambda F$ then has cross contribution $2\lambda s a'(s)$ and quadratic contribution $\lambda^2s c(s)$. In joint subsequential limits after division by $\sqrt{s}$, nonnegativity for all fixed real $\lambda$ forces the derivative coefficient to vanish. Integration gives the claimed little-oh error. Dividing that error by $s$ and integrating to $\epsilon$ gives $o(\sqrt\epsilon)$ in the inverse-cubic asymptotic. When $a_0=0$, the square-root estimate gives $a=O(s)$ and the cited null projection exclusion applies. It gives no open interval free of spectral support.

## Independent checks

The following Python 3 standard-library test passed 24 full tensor runs, 48 hook packet evaluations, 225 triangular pivots and 81 radial sign checks. The test uses ordinary finite arrays and an explicit scalar radial differential model, independent of the manuscript calculation. It does not verify the analytic hypotheses.

```python
from fractions import Fraction as Q
from itertools import product
from random import Random
from math import factorial,comb
rng=Random(91533)
I=range(4); S=range(1,4)
g=(1,-1,-1,-1)
h=lambda i,j:g[i] if i==j else 0
def rand(): return 2*rng.randint(-9,9)
def sym():
    a={(i,j):rand() for i,j in product(S,S) if i<=j}
    a[3,3]=-a[1,1]-a[2,2]
    return {(i,j):a[min(i,j),max(i,j)] if i*j else 0 for i,j in product(I,I)}
def L(a,b,A,x):
    return sum(h(a,u)*A[x[:k]+(b,)+x[k+1:]]-h(b,u)*A[x[:k]+(a,)+x[k+1:]]
               for k,u in enumerate(x))
for _ in range(24):
    V,F,DF=sym(),sym(),sym()
    W={}
    for m in I:
        H=sym()
        for i,j in product(I,I):
            W[m,i,j]=H[i,j] if i*j else -2*F[m,i+j]
    U={(i,j,k):W[i,j,k]-W[j,i,k] for i,j,k in product(I,I,I)}
    v={i:sum(g[k]*U[k,i,k] for k in I) for i in I}
    assert v[0]==0
    for a,m in product(I,I):
        assert sum(g[k]*L(a,k,V,(k,m)) for k in I)==-4*V[a,m]
        T=sum(g[k]*L(a,k,W,(m,k,0)) for k in I)
        assert T==10*F[a,m]
        assert 4*(DF[a,m]-4*F[a,m])+4*(DF[a,m]-F[a,m])-2*T==8*(DF[a,m]-5*F[a,m])
    for a,m,n in product(I,I,I):
        assert sum(g[k]*L(a,k,W,(m,k,n)) for k in I)==h(a,m)*sum(
            g[k]*W[k,k,n] for k in I)-W[a,m,n]-4*W[m,a,n]
        assert sum(g[k]*L(a,k,U,(m,n,k)) for k in I)==h(a,m)*v[n]-h(a,n)*v[m]-4*U[m,n,a]
    M={(i,j):U[0,i,j] for i,j in product(S,S)}
    B=lambda i,j,k:U[i,j,k]+Q((i==k)*v[j]-(j==k)*v[i],2)
    N={(i,k):B(i%3+1,(i+1)%3+1,k) for i,k in product(S,S)}
    for A in M,N:
        assert all(A[i,j]==A[j,i] for i,j in product(S,S))
        assert sum(A[i,i] for i in S)==0
    for i,j in product(S,S):
        assert M[i,j]==W[0,i,j]+2*W[i,0,j]+6*F[i,j]
    for sign in [1,-1]:
        a=[1,sign,0,0]
        assert sum(a[i]*a[k]*U[i,2,k] for i,k in product(I,I))==sign*M[2,1]+N[3,1]-Q(v[2],2)
# Polynomial basis, n=2j and m=2k, x^n tensor y^m at highest boost.
for n,m in product(range(5),repeat=2):
    for a,b in product(range(n+1),range(m+1)):
        piv=factorial(m)//factorial(m-b)*factorial(n)//factorial(n-a)
        assert piv>0
        # J_-^a J_+^b v has first lowered degree a at exactly one term.
        terms={(i,b-(a-i)):comb(a,i)*factorial(m)//factorial(m-b)*
               factorial(n)//factorial(n-i)*factorial(b)//factorial(b-a+i)
               for i in range(a+1) if a-i<=b}
        assert terms[a,b]==piv and all(x<=a for x,y in terms)
# Radial identities for psi=1+s^k with A=s d/ds+1/2 and R=(s d^2/ds^2+d/ds)/2.
for k,d in product(range(1,10),range(2,11)):
    s=Q(1,d)
    g=(Q(1,2)+(k+Q(1,2))*s**k)**2
    w=g-Q(1,4)*(1+2*(k+1)**2*s**k+(2*k+1)**2*s**(2*k))
    assert w==-Q(k*k,2)*s**k
print("24 full tensor runs, 48 hook packets, 225 highest-weight pivots, 81 radial checks passed")
```
