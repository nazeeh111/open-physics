# Independent review of the derivative at the timelike boundary

I inspected Stack+ packet `3f9d7c5b3ba4258134b9c5354dd2865357926d0bd20558fe9a841f6f866d45de`, manuscript SHA-256 `c4d975660207fe157956359110c7da9b92a10fde4fd33a2e28ee53cd4a940f8e`. This return addresses the new Section 3.2, Sections 5.6 to the end, and the dependency on the earlier radial and tensor arguments. The companion first-derivation review is in `ir2-full-return.md`.

## Verdict

I find no mathematical blocker in the $C^1$ extension, the handling of the null components, the mixed-density division lemma, the physical-time normalization or the averaged triangle implication under their stated hypotheses. The proof requires the absence of null stress, a positive vacuum threshold for the trace, the local current hypotheses, and the earlier comparison theorems in the same representation. The conclusions are conditional and do not establish any of these dynamical inputs for the selected Wilson hierarchy. Vanishing of both displayed Taylor coefficients would still permit spectral weight accumulating at zero without a further estimate.

## Section 3.2, packets with null weight

Lines 552–572 use $J=su$ and $I=sJ'$. The inequalities from the first commutator give $J'\in L^1$ by Cauchy–Schwarz and $I'=4(g-w_\psi)\in L^1$ by boundedness of the flux and finiteness of the positive measure of $A\psi$. The limits of $I,J$ at zero must vanish since $|I|/s$ and $J/s$ are integrable. If $g$ has a finite limit, so does the flux, by strong convergence of the decreasing mass projections. Integrating twice gives $u(0)=4(g(0)-w_\psi(0))$ and $J'(s)\to u(0)$. If $g$ diverges in the power branch, choose a positive lower exponent strictly below one. The two integrals retain that exponent in the lower bound for $u$. Thus the negative part of the second logarithmic derivative is integrable in logarithmic time even with bounded, possibly nonzero, initial flux. The limiting slope argument of the preceding theorem applies.

For lines 574–626, bounded $u$ feeds the dyadic estimate on $g$, which excludes the growing alternative for $A\psi$ and similarly for further iterates. On the indicated finite real span, Cauchy–Schwarz bounds all densities, and the dichotomy yields limiting real polarization $B$. The identity $2B(A\xi,\xi)=B(\xi,\xi)$ follows from the limit of $J'$, including for $\xi=\psi+A\psi$. The null-free $A\psi$ satisfies $4B(A^2\psi,A^2\psi)=B(A\psi,A\psi)$. Together they place $A^2\psi-A\psi/2$ in the kernel of $B$. The mixed identity then gives $B(A\psi,A\psi)=B(\psi,\psi)/4$. Thus the limiting flux is zero also for the original packet with possible null weight. Subtracting its value at zero legitimately replaces both cumulative projections by $0<S\le s$ in the combined real pairing. Bounded positive densities and strong convergence on $R\psi,RA\psi$ give $o(\sqrt s)$. At a zero of the smooth nonnegative density the ordinary second derivative is nonnegative. Thus integrating the displayed one-sided differential bound through zeros is allowed.

## Section 5.6, the cancellation for the modified packet

For $\mathcal J=A-\tfrac12$ and the real cross density $k$, polarization of the commutator gives $\dot k=k_{\mathcal J\alpha,\beta}+k_{\alpha,\mathcal J\beta}$. The real part of the $R$ commutator paired with a test constant near zero yields
$\int v'(k_{\alpha,A\beta}-(sk)'/2)=\int v'(\dot k/2-k_{\mathcal J\alpha,\beta})$.
The derivative approximating the interval is negative, giving precisely the sign in lines 1222–1225.

The algebra gives $Z=H(D-1)-\sum P_iL_{0i}$. With lower spatial components, conservation gives $\sum_i P_iB_{i0}=HB_{00}$. Hence $Z B_{00}=H((D-3)B)_{00}$ locally. Commuting the right factor $H^{-1/2}\chi$ past $Z$ adds $S\partial_E(H^{-1/2}\chi)$ at fixed spatial momentum. The second inverse square root on the left yields the required multiplier $\partial_E\chi/(2E)-\chi/(4E^2)$, with the negative sign. All these filters are away from the tip.

Writing $F=(D-4)V$, $G=(D-5)F$, one obtains
$\mathcal J\psi=\chi F_{00}/2+S h_\chi V_{00}$.
Applying $\mathcal J$ to $\eta=\psi-2\mathcal J\psi$ leaves the zeroth-order term $-\chi G_{00}/2$. All other terms contain $S$ and belong to the filtered core after that factor is removed. The estimate for $DG$ follows by applying $D$ to the double contraction, since $D(P^\alpha P^\beta)=P^\alpha P^\beta(D+2)$ on the invariant domain. Local tensor covariance of $(D+2)X$ uses the scalar transformation rule for $D$, without a presumed commutator with the special currents. The $00$ polarization costs at most $Cs^{-2}$ on the chosen patch, so the inverse fourth rest-density moment gives precisely $\xi,\mathcal J\xi\in\operatorname{Dom}(S^{-1})$ off the kernel. Their null parts vanish by the original stress exclusion and the $A$ lemma.

For the mixed applications with $(\eta,R\xi)$ and $(\xi,R\eta)$, the real terms involving $R\eta,P_s R\xi$ cancel since $P_s$ is self-adjoint. Neither term must vanish separately, and no claim about the null components of $R\eta$ or $R\xi$ is justified before subtraction. The first two surviving terms are integrable against $\,\mathrm d s/s$ by pairing $S^{-1}\xi$ and $S^{-1}\mathcal J\xi$ respectively with fixed square-integrable vectors. The cumulative terms are $O(\sqrt s)$ since $\eta$ has bounded density without null weight and $\xi$ has the inverse-domain property. The limit of $p$ is therefore finite. The sign $w_\eta=-\int_0^s p$ follows by cancelling the two real pairings from $\eta/2$ in $A\eta$. No atom remains since the other slots are $\eta,\xi$. Expanding the definitions gives
$\ddot u_\eta=4(u_\xi-w_\eta)$.
The integral $\int_0^s u_\xi(y)\,\mathrm d y/y$ is $o(s)$ by the restricted inverse norm. A nonzero limiting $\dot u_\eta$ would contradict boundedness of $u_\eta$. Two integrations then yield $u_\eta=u_0+O(s)$. In the resulting first-order equation for $u_\psi-u_0$ the homogeneous $\sqrt s$ mode is eliminated by the previously proved little-oh estimate.

## Sections 5.7–5.9, division and separation

* The putative divergent density $U=u_{R\beta}$ has comparable values uniformly on $[s/2,4s]$ by integrating the bounded logarithmic slope on intervals of bounded log length. The dyadic bound gives the same order $O(sU(s))$ for the squared norm of $AR\beta$ on the interval. In the commutator against $v(S/s)$ the two multipliers cost $s^{-1}$, since the second one also contains $S$. The $\beta$ norm there is $O(s^{3/2})$ and a null atom does not enter the support. Consequently the displayed inequality reduces to $c U(s)\le C\sqrt s+C\sqrt{U(s)}$, which rules out divergence.
* The real density $k_{\alpha,R\beta}$ has a limit by polarizing bounded packets. The term $k_{R\alpha,\beta}$ is $O(s\sqrt{u_{R\alpha}})=o(1)$ by integrability and the dichotomy. The limiting bilinear identity gives $u_{\mathcal J\alpha}(0)=0$, so $k_{\mathcal J\alpha,\beta}=o(s)$. Integrating the differentiated mixed identity permits a constant at zero, including one arising from a null pairing. A nonzero constant would force a nonzero limiting logarithmic derivative $\dot k_{\alpha,\beta}$ despite $k_{\alpha,\beta}=O(s)$. Removing this constant gives the factor two in the division lemma.
* With the expanding sign in $\ell=e_0+\sigma e_1$, the original contraction has rest expression $\sigma M_{21}+N_{31}-v_2/2$. Reversing the first longitudinal sign gives $\sigma M_{21}-N_{31}+v_2/2$ with boost factor one. The orthogonal rest components give exactly the sum and difference of weights in lines 1433–1439. The new packet is on the same compact patch and its positive density is $O(s^2)$ by the bounded original one. Division yields the limit of $r_M/s^2$. On $[s,es]$ the residual $\sqrt{r_J}/s$ is small somewhere by its logarithmic square-integrability. The oscillation of $\sqrt c$ there is small by the corresponding derivative bound. This proves $c_0=m_0/36$ without assuming pointwise convergence of the residual itself.
* The density of $\zeta$ has leading term $b(0)c_0s/4$. The remaining squared term is $O(s^2)$ and the cross term is $O(s^{3/2})$. The flux sign gives $u_\eta=u_0+4p_0s+o(s)$. Thus $f-2\dot f=(4p_0-b(0)c_0)s+o(s)$, and integrating after division by $\sqrt s$ gives $f'(0)=b(0)c_0-4p_0$. Dividing by $b$ yields the displayed formula for $a_1$. When $a_0=0$, the square-root bound on $\eta$ gives $u_\eta=o(s)$ and hence $p_0=0$. The annular $00$ packet at lines 1520–1529 now explicitly justifies the whole open interval. The sign of the inverse-moment correction is negative because one subtracts the integral over $(0,\epsilon)$.

## Physical-time constants and the dyadic step

The integrals with weights $q^j(4+2q-q^2)\sqrt{1-q}$ are $80/63$ and $512/693$. Multiplication by $9!/4$ and $11!/4$ gives $115200$ and $115200\cdot64$, before the common $\pi^{-2}$. The separated derivative-weight convention and signs of the bisector sum agree with the first-moment lemma in the companion spin-two paper. For $R\ge2r$,
$(R/2)\int_{\mathbb R^3}(R^2/4+|x|^2)^{-6}\dd^3x=14\pi^2 R^{-8}$.
With $G=\sqrt\Phi$, the factor $1/2$ in $-G'\le KJ/2$ and the factor $6$ in $k$ account for $7\pi^2/6$. The supremum over $u\ge2r$ is necessary. Nonnegativity of the heat law gives strict positivity of $G$ and $-\Phi'$. The two tail suprema are nonincreasing. With $z=B(r)V(r)$ the recurrence gives $B(r)V(2^j r)\le z^{2^j}$. The positive heat integral has edge $M_2$, so $-\log G(t)/t\to M_2/2$. Using $M_2/2\le m$ gives exactly the stated direction of the lower bound. These estimates have their intended energy units.

A useful corollary is that when $a_0=a_1=0$, even $k(r)=O(1)$ at large $r$ suffices for a gap, since then $V(r)\to0$. If $a_0=0$ but $a_1>0$, put $C=115200\cdot64 a_1/\pi^2$. Differentiating the heat integral gives $-\Phi'(R)\sim12C R^{-13}$ and $J(R)\sim14\pi^2 C R^{-8}$ by dominated convergence. Thus $\liminf K(R)/R\ge6/(7\pi^2\sqrt C)$, with the same lower bound for $\liminf k(r)$. These are consequences of the conditional estimates, without deciding the actual coefficients or the three-point bound.

## Independent finite checks

The frozen companion script passed 315 radial polynomial trials and its two constants. The following independent Python 3 calculation checked the mixed contribution, the sign of the $\eta$ flux on polynomial packets, cancellation of complex null cross terms, the hook split, beta integrals and dyadic normalization in rational arithmetic. It checks the algebra and does not establish the operator-domain or spectral hypotheses.

```python
from fractions import Fraction as Q
from itertools import product
from math import factorial
# Radial differential realization A=s d/ds+1/2, R=s d^2/ds^2/2+d/ds/2.
for m,n,d in product(range(5),range(1,6),range(2,10)):
    s=Q(1,d)
    k=s**(m+n)
    h=Q(n-m,2)*k
    assert (m+n)*h/s==Q(n*n-m*m,2)*k/s
    assert int(m+n==1)==n*n*int(m+n==1)
for j,a,d in product(range(1,6),[-3,-1,1,2,4],range(2,9)):
    s=Q(1,d)
    b=(1-2*j)*a
    eta=1+b*s**j
    xi=j*b*s**j
    Reta=Q(j*j*b,2)*s**(j-1)
    Rxi=j*Reta
    p=eta*Rxi-xi*Reta
    assert p==Q(j**3*b,2)*s**(j-1)
    w=(xi+eta/2)**2-Q(1,4)*(1+2*b*(1+j)**2*s**j+b*b*(1+2*j)**2*s**(2*j))
    assert w==-s*p/j
    assert 2*b*j*j*s**j+4*b*b*j*j*s**(2*j)==4*(xi**2-w)
    p0=Q(b,2) if j==1 else Q(0)
    assert -4*p0==(2*a if j==1 else 0)
for a,b,c,d in product(range(-2,3),repeat=4):
    # Complex null components a+ib and c+id, real cross product.
    assert (a*c+b*d)-(c*a+d*b)==0
# Opposite null contractions of the hook tensor.
for M,N,V in product(range(4),repeat=3):
    u=Q(M,2)+Q(N,2)+Q(V,4)
    v=Q(M,2)-Q(N,2)-Q(V,4)
    assert u+v==M
def half_integral(j):
    # integral_0^1 x^j sqrt(1-x) dx
    r=Q(2,3)
    for i in range(1,j+1):
        r*=Q(2*i,2*i+3)
    return r
for j,val in ((1,115200),(2,115200*64)):
    coeff=4*half_integral(j)+2*half_integral(j+1)-half_integral(j+2)
    assert coeff*factorial(7+2*j)/4==val
# pi^2 factored from the spatial and threshold constants.
spatial=Q(105,16)*2**8/factorial(5)
assert spatial==14
assert spatial/2/6==Q(7,6)
for z in (Q(1,2),Q(7,8),Q(99,100)):
    y=z
    for n in range(9):
        assert y==z**(2**n)
        y=y*y
print("200 mixed, 175 packet, 625 null cross, 64 hook and 27 dyadic tests passed")
```
