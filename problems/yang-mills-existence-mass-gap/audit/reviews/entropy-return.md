# Bounded review of signed entropy response

I verified Stack+ packet 5f1da97a12675b628436ee85f8ff558f224b690be9e69f56f7f005ad1740bb35 with --current and no stale entries. This review concerns entropy-transport.tex, SHA-256 89a4e2ef10789e7c50dba154ef3a66ae31776a1deb46b09ad07c12536e04d802. Sections 3 and 4 are the principal new claims. I also checked the interface with wilson-counts.tex, bounded-purity.tex, logarithmic-cooling.tex and the earlier real-coupling review. I contributed two auxiliary lemmas to the counting paper, so this is not an independent referee report on those two lemmas.

## Verdict

The signed identities, units, limiting lower bound on the integrated response, and conditional gap test pass this review. I found no necessary correction. The missing assertion is an upper bound on $\mathcal A-B_*$ along the matched physical family. The proof does not identify a finite gap with the criterion on all possible extensions of the periodic laws.

## Audit of the signs and the period range

* Lines 299–363. At fixed $r$ the normalized eigenvalue probabilities have Rényi entropy of order $1+1/r$ equal to $Q_b[r]$. The two comparisons use monotonicity of $W_b$ and convexity of $F_b$. In particular the estimate involving $I_b$ goes in the direction needed at the final period. The transfer is trace class by the Gaussian feature factorization, also for the one-step torus defined by the diagonal kernel. The spatial derivative is $-rM_b(r)$, hence $\partial_b Q_b[r]=-D_b[r]$. The consecutive-period difference is $Q_b[r]-Q_b[r+1]=J_b[r]$. Strictness uses at least two distinct nonzero levels. The pure plaquette character at zero spatial coupling and preservation of nonzero rank under invertible congruence give the needed second level. Uniform convergence as the period tends to infinity is used only at fixed regulator, where the compact coupling interval and simple top suffice.
* Lines 365–418. The inverse levels are clamped at $1$. If the requested level lies above $Q_b[1]$, the set of periods with strictly larger entropy is empty and the level formula gives $\log 1=0$. Fubini applies to the nonnegative integrand, and differentiation in $b$ takes place over a common bounded interval at fixed regulator. The interpolation is continuous, so no boundary terms occur at the integers. Integrating the piecewise derivative gives exactly $\Phi(Q_b[1]/l)$ in the normalization formula. By the counting bound $Q_b(x)\ge cn\exp(-C\lceil x\rceil\delta)$, where $n=N^3$ and $\delta=\sqrt{1+b\beta}/\beta\le\sqrt 2$. The support therefore requires $x\delta\ge C^{-1}\log(n/l)-O(1)$. As $0<l\le\log N$, the additive constant is absorbed uniformly, including for $L$ close to one. This also proves eventual saturation of the normalization at one.
* Lines 420–436. Subtracting a prescribed response $\alpha$ costs exactly $\int\alpha$ because the measure has unit mass in $x$ at each fixed $b$. Under a common rescaling $E_i=v(b)e_i$, constant Shannon entropy requires $xv(b)$ constant, and the derivative of $\log x$ is $-v'/v$. The discrete formula retains the finite-step remainder and never divides by an individual curvature.
* Lines 671–687. For the unrestricted schedule, keeping integer $R$ fixed and large gives $\partial_b Q_b[R]=O(R^2q^{R-2})$ from the nonleading thermal tail, uniformly on the fixed coupling interval. Decreasing time at the endpoint costs precisely $Q_\beta[t]-Q_\beta[R]$. Telescoping gives the opposite bound. This exact identity explains why unconstrained optimization on its own cannot establish a better endpoint estimate.

## Independent check of the reference and the matched limit

The zero-spatial-coupling reference uses the gauge projection. Its coefficient four comes from the minimum nonempty allowed support size in the representation expansion. In wilson-counts.tex lines 716–775 the upper bound follows by summing over connected supports with no degree-one vertex and then over collections of such supports. On the cubic torus with $N\ge4$ a nonempty such component has at least four links. The lower bound uses products of independent plaquette characters on the selected disjoint squares, all in irreducibles attaining the same one-link norm, with inversion giving the same eigenvalue for the dual. The trace bound at $\lfloor\beta\rfloor$ controls the entire infinite Peter–Weyl tail. For $f=\log W_0$ the convex secant sandwich at steps $1$ and $C\beta$ gives $f(r)-f(r+1)\asymp \gamma_\beta f(r)$. Thus with $z=4\gamma_\beta R_y(0)$ one has
$$
 z-\log(1+z)=\log(N^3/\log L)+O(1),
$$
uniformly on the level interval. Solving once for comparable size and substituting back gives the claimed logarithmic correction. Approximating by $3\log N+O(\log\log N)$ is legitimate since $L\to\infty$ and $L\le N$.

Lines 500–546 now follow from the exact integral formula. In units of the fixed reference length,
$$
 \log(aR(\beta)/\log L)=
 \mathcal A-\log(4\gamma_\beta\log L/(3a\log N))+o(1).
$$
For any $u>\exp\Xi$, the indicated matched subsequence has $t>R(\beta)\ge R_{y_1}(\beta)$ eventually for $t=\lceil u\log L\rceil/a$. The mesh assumptions make this an integer. Therefore $\log I_\beta(t)\le y_1\log L$. The cited logarithmic-cooling theorem requires its periodic transfer, separated local pattern bounds, phase continuity, full support, translation intertwining, dense span and Lorentz spectrum assumptions, all kept here. It gives $m\ge3/u$. The nonzero complement of $\ker H=\mathbb C\Omega$ excludes an infinite positive threshold by spectral exhaustion and hence excludes $\Xi=-\infty$. The gapless case forces $\Xi=+\infty$. The coarse lower bound $B_*\ge\log(1/a)-2\log\log(1/a)-O(1)$ uses $\gamma_\beta\asymp1/\beta$, $\beta\asymp\log(1/a)$ and $\log N/\log L\le1+\log(1/a)$ eventually. No relation between the speeds of the two limiting operations is needed. The upper-budget corollary follows by bounding a signed integrand by its positive part. The two auxiliary-cube implications use the previously reviewed hypotheses and the corrected heat-time restriction in bounded-purity.tex.

## Additional comparison

For a fixed matched sequence let $c_*$ be the infimum of $u>0$ admitting periods with $at/\log L\to u$ and $\liminf\log I_\beta(t)/\log L<\infty$. Across all fixed compactly supported probability densities $\varphi$ allowed in Section 3,
$$
                 c_*=\inf_\varphi \exp\Xi_\varphi .
$$
Indeed the proof above gives $c_*\le\exp\Xi_\varphi$ for each choice. Conversely along a witnessing subsequence with $\log I_\beta(t)\le K\log L$, fix $\epsilon>0$ and set $r=\lceil(1+\epsilon)t\rceil$. For decreasing convex $f=\log W_\beta$,
$$
 Q_\beta[r]=f(r)+r(f(r)-f(r+1))
 \le\frac{r}{r-t}f(t)\le (1+1/\epsilon)K\log L .
$$
Take fixed $y_0>(1+1/\epsilon)K$. Then $R(\beta)\le r$, so $\exp\Xi_\varphi\le(1+\epsilon)u$. Let $\epsilon$ decrease and then take the infimum over $u$. This comparison does not provide the missing Wilson estimate.

## Numerical discrimination

The following independent test uses a diagonal transfer with three energies, unequal multiplicities and a crossing. The entropy levels are computed directly in the level variable, whereas the response is integrated over the coupling and the integer time cells. It has both signs. The mean-level difference is 0.136384884285385. Composite four-node Gaussian quadrature over 50, 200 and 800 coupling intervals gave absolute errors below $3.8\times10^{-8}$, $9.1\times10^{-10}$ and $3.0\times10^{-11}$, respectively. The sum of absolute interval changes exceeds 1.45. This finite control distinguishes a missing minus sign and replacing signed response by total variation.


```python
from math import exp, log, sqrt, fsum
legs=((.8611363115940526,.3478548451374538),(.3399810435848563,.6521451548625461))
nodes=[(s*x,w) for x,w in legs for s in (-1,1)]
def quad(a,b,f):
    return (b-a)*sum(w*f((a+b+x*(b-a))/2) for x,w in nodes)/2
low,high=.35,.95
def phi(y):
    return 6*(y-low)*(high-y)/(high-low)**3
def sample(b):
    levels=((0.,.14,1),(.03125,.20,6),(.152,.008,3))
    def thermal(r):
        vals=[(n*exp(-r*(u+b*(v-.14))),v) for u,v,n in levels]
        Z=sum(x for x,v in vals)
        return log(Z),sum(x*v for x,v in vals)/Z
    r=1
    def at(r,m,n):
        return (r+1)*m[0]-r*n[0],r*(r+1)*(m[1]-n[1])
    f,g=thermal(1),thermal(2)
    q,d=at(1,f,g)
    assert q>high
    U=0.; A=0.; norm=0.
    while q>low:
        f,g=g,thermal(r+2)
        t,e=at(r+1,f,g)
        if t<high:
            slope=q-t
            lo,hi=max(low,t),min(high,q)
            x1,x2=r+(q-hi)/slope,r+(q-lo)/slope
            U+=quad(lo,hi,lambda y:phi(y)*log(r+(q-y)/slope))
            A-=quad(x1,x2,lambda x:phi(q-slope*(x-r))*(d+(x-r)*(e-d))/x)
            norm+=quad(x1,x2,lambda x:phi(q-slope*(x-r))*slope)
        r+=1
        q,d=t,e
        assert r<10000
    assert abs(norm-1)<1e-11
    return U,A
exact=sample(1)[0]-sample(0)[0]
for n in (50,200,800):
    terms=[quad(i/n,(i+1)/n,lambda b:sample(b)[1]) for i in range(n)]
    print(n,exact,fsum(terms),fsum(terms)-exact,fsum(abs(x) for x in terms))
assert abs(fsum(terms)-exact)<1e-6 and min(terms)<0<max(terms)
```

## Revision check

The stale set was empty when I began. At handoff verification the working copies had changed. I compared the pinned bytes with entropy-transport.tex at 4f803e5f65d51092111ef2e2eeb1138df214d1efddf64f2a6ab6898e63460d6f and wilson-counts.tex at 34d904ae592cc27e683c31a896baa3802e72fcc29f6e6753f939298daac9b336. The former changed only the alignment of the reference display. The latter added estimates on the hot range, spatial action and leading cycles. It preserved the all-period lower bound, one-link rate, zero-spatial-coupling cold estimate and inverse-level corollary used here. These differences leave the verdict on the signed-response inference unchanged. This packet does not constitute an independent review of every added counting result.
