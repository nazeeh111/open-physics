# Independent review of thermal eigenvalue response

This bounded review concerns Stack+ packet 485131fae221423af1736f8e88ff30be6018d60de8df53e4c1e71e35e02abcc4 and the Wilson-response source with SHA-256 8e688e8b0775b5b8bd4cdc4e0c70e7f14338c146224665aa521d4e889692a5f0. I verified the packet with --current and obtained no stale inputs. I read the acceptance requirements, the source and checker, the fixed-torus and prefactor arguments of wilson-maxwell.tex, and the transfer and entropy estimates of real-coupling.tex. The line numbers below refer to the pinned Wilson-response source unless otherwise stated.

## Decision

The stated asymptotics, constants, derivative signs and order of limits pass this review. I found no substantive defect. The Wilson result permits a threshold chosen after specifying each finite family of tori and anisotropies. It provides no rate suitable for the calibrated continuum family. The logarithmic slope is established only for the stated abelian Villain comparison. The leading cancellation in the response does not give an integrated bound along a path whose length grows, or establish the smallness of the endpoint entropy.

## Fixed-volume inputs and tilt

* Lines 225–268. At each fixed positive coupling the transfer is a positive semidefinite bounded-kernel operator. The local Lipschitz bound on the ordered log eigenvalues follows from bounded invertible multiplication on both sides in either direction. A positive cluster is isolated and finite dimensional. Compression of the first derivative gives minus the eigenvalue times the compression of $V$, even for the Villain weight whose $V$ depends on $b$. The equal-eigenvalue contribution at the midpoint equals the variance of the eigenvalues of these compressions under the thermal law. Arbitrary diagonal entries in a fixed, unrotated basis would miss this property.
* Lines 303–335. The fixed-size argument of wilson-maxwell.tex, lines 246–313 and 354–414, uses exactness of closed real link fields modulo constants, and a based gauge chart around each central flat orbit. Both survive on the product of four cycles with all sides at least three. The constants in the chart estimates can depend on all side lengths. The same applies to the central fiber change of variables, since every column of a constant field is repeated the same number of times. The determinant and volume factors are those of its Proposition 5.1, lines 773–826. The fixed-lattice tilt has an integrable envelope because the ratio $Z(l_0\beta/2)/Z(\beta)$ stays bounded at fixed positive $l_0$ on that torus. The extra exponential margin $l_0/2$ absorbs any fixed polynomial in $\beta S$. No derivative of a nonuniform asymptotic remainder is used.
* Lines 337–352. An independent check of the singular tilt uses the beta–gamma identity. Put $D=1-(h_*)_0^2$. By uniformity on the three-sphere, $D$ has the beta law with parameters $3/2,1/2$. The two spatially transverse directions in each of two colors give $U=D W$ for independent $W\sim\Gamma(2,1)$ in shape–rate notation. Indeed, in the row space perpendicular to $h_*$ the wedge form has eigenvalues $D,D,0$. Writing $D=X/(X+Y)$ with independent unit-rate gammas of shapes $3/2,1/2$, the ratio is independent of their sum. Thus $U\sim\Gamma(3/2,1)$. Tilting by $\exp((1-x)U)$ gives normalizer $x^{-3/2}$ and shape $3/2$ at rate $x$. Dividing by $r$ gives both constant-mode moments in the paper.
* Lines 354–390. At each nonzero four-frequency the two spatial transverse directions change eigenvalue from $\omega^2+\sigma_p^2$ to $\omega^2+x\sigma_p^2$. The third has no spatial curl. The determinant ratio of the two changing polarizations at three colors is the cube of $\det'\Delta/\det'\Delta_x$. The $p=0$ product in $\det'\Delta_x$ is $r^2$, so $\mathcal V^{3/2}(\det'\Delta_x)^{-3}$ gives $r^{-9/2}$ times the other displayed factors. For spatial covariance the scalar factor is $\sigma_p^2\cosh((r/2-j)E_p)/(2\sinh E_p\sinh(rE_p/2))$. This equals the claimed expression since $2E'_p=\sigma_p^2/\sinh E_p$. Wick contraction supplies one half, the projection trace supplies two, and the square of $2E'_p$ supplies four per color.

## Compact Villain calculation

* Lines 434–501. Integer closed classes modulo exact ones are obtained from the seam basis by tensoring the split two-term complexes. The gradient covolume in the link kernel is $(\det'\Delta/\mathcal V)^{1/2}$ and the four seam projections give a further $\mathcal V$. Unfolding normalized projected Haar in $3(\mathcal V-1)$ dimensions divides by $(2\pi)^{3(\mathcal V-1)}$ times the reciprocal of that kernel covolume. The Gaussian integral supplies $(2\pi/\beta)^{3(\mathcal V-1)/2}$ divided by $(\det'\Delta)^{1/2}\det'\Delta_x$. Combining these gives (wrZ0), including its absolute normalization.
* The harmonic time-space and space-space fluxes cost $2\pi^2\beta N/r$ and $2\pi^2\beta x r/N$ per squared integer. One cannot drop the second contribution uniformly. For a nonzero defect $q$, subtract the harmonic part of the residual to get $du_q=q$. Each three-cell has six terms, each two-cell occurs four times, and $x\ge1/2$. Hence $2\pi^2\beta\|u_q\|_x^2\ge\pi^2\beta\|q\|^2/24$. A shifted harmonic theta sum is bounded above by the centered one by nonnegativity of its Fourier coefficients.
* Lines 523–567. In the unrestricted extended measure the lift variables on distinct faces are conditionally independent. Thus the replacement of the spatial score by the lifted quadratic action works at nonzero lags before conditioning on the defect. At zero lag it would miss a conditional variance. This restriction is honored in the statement. At the lower endpoint $\beta=128\log t$, the conditioning error is at most $C(\log t)^2 t^{13-128\pi^2/48}=o(t^{-8})$. For larger $\beta$ the exponential dominates the polynomial uniformly. The first and second logarithmic derivative estimates on the theta factors follow in the large-argument regime directly and in the small-argument regime by Poisson summation.

## Thermal and spectral limits

1. Lines 570–643. At each stage the choice of a Wilson threshold covers a compact interval in $x$ and finitely many periods and lags. The rescaled momentum mesh tends uniformly to zero, while $t\sqrt l\to\infty$ removes the momentum cutoff in these coordinates. Exponential tails are uniform on compact subsets of the open lag interval. The factor $B_x(r)r^2$ diverges by the second scale condition and $B_x(r)=o(1)$ by the third. Both facts matter. The former removes the harmonic contributions, and the latter permits a small-variance expansion of a one-step likelihood ratio.
2. Lines 645–709. The tilt of the midpoint weights by $\exp(ur(g_k-g_i))$ for $u=1/2-j/r$ gives exactly $\lambda_i^j\lambda_k^{r-j}$. Bounds at slightly larger positive and negative grid arguments give uniform exponential integrability inside the open strip, so the moving moment-generating-function grid suffices. The limiting atom gives only an upper bound on exact coincidences. For the reverse direction, $\operatorname{Var}_r(L)=\exp(\Delta^2 F_b(r))-1\sim B_x(r)$ and $\operatorname{Cov}_r(v,L)=\Delta\bar v_b(r)\sim-B_x(r)/(2b)$. Cauchy–Schwarz gives the missing lower bound $D_b(r)\ge(1+o(1))B_x(r)/(4b^2)$. This argument resolves possible accumulation of small nonzero spacings at zero.
3. Lines 713–768. Bounded positive and negative integer shifts give the moments of $L^{\pm k}$ for $0\le k\le4$. The fourth differences kill the constant and quadratic terms, giving both fourth moments of the deviations as $o(B)$. A forward-only estimate would fail for the negative logarithmic tail. The paper uses both. The comparison of $\operatorname{Var}_s(2bv+g)$ with its values at consecutive even periods is valid by domination by $1+L^2$ and the separate estimate for the change of mean.
4. Lines 771–803 and 810–865. The derivative of the log thermal weight in $\log b$ before centering is $s(qg-bv)$, so the leading coefficient is $(q+1/2)^2$. The integer entropy has $\partial_b\mathcal S=r(r+1)\Delta\bar v$ and $\Delta\mathcal S=-(r+1)\Delta^2F$, both negative at leading order. The purity coefficient is $(2-2^{-3})\nu\pi^2/45=\nu\pi^2/24$. For Wilson the remaining logarithms combine to $\tfrac32\log\beta+\log\log\beta+\tfrac92\log M_x+\tfrac34\log x+O(1)$, bounded below since $\beta\ge1/l$. The logarithmic derivative of $\log I_b(t)$ is asymptotic to $-\nu\pi^2M_x^3/16$. Integrating the derivative preserves relative precision on arbitrarily narrow intervals. The even-period sum has coefficient $7/6$, yielding the stated $112\pi^2\nu/405$.

## Reproducible finite checks

The supplied script passed all four exact determinant checks, 2,688 Fourier comparisons, 21 singular-mode and 1,440 energy-difference comparisons and the coefficient tests. I independently orthonormalized the actual real-space columns of the weighted curl by two-pass Gram–Schmidt, reconstructed the one-color spatial covariance without frequency diagonalization, and compared its slice means and all Wick lags to the formula on $3\times2^3$ and $4\times2^3$. These small periodic geometries test the algebra including Nyquist frequencies. A second test computes the diagonal and both off-diagonal bands of the oscillator quadratic response on 220 levels. The maximum absolute curl discrepancy was $2.85\times10^{-14}$ or less, and the midpoint fraction differed from $1/2$ by at most $1.12\times10^{-16}$. Neither finite test proves the limiting comparison.

The checks can be repeated with Python 3 using only the standard library.


```python
from itertools import product, combinations
from math import pi, sin, cosh, exp, expm1, sqrt, tanh, asinh, fsum
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def check(r,x,N=2):
 L=(r,N,N,N); sites=list(product(*(range(n) for n in L))); vol=len(sites)
 def shift(p,mu):
  q=list(p); q[mu]=(q[mu]+1)%L[mu]; return tuple(q)
 edges={(p,m):[0.]*(6*vol) for p in sites for m in range(4)}; spatial=[[] for j in range(r)]; i=0
 for p in sites:
  for m,n in combinations(range(4),2):
   if m>0:spatial[p[0]].append(i)
   for l,s in [((p,m),1),((shift(p,m),n),1),((p,n),-1),((shift(p,n),m),-1)]:
    edges[l][i]=s*(sqrt(x) if m>0 else 1.)
   i+=1
 Q=[]
 for col in edges.values():
  for _ in range(2):
   for u in Q:
    c=dot(col,u)
    if abs(c)>1e-15: col=[v-c*w for v,w in zip(col,u)]
  norm=sqrt(dot(col,col))
  if norm>1e-8: Q.append([v/norm for v in col])
 assert len(Q)==3*(vol-1)
 rows=list(zip(*Q))
 mean=.5*sum(dot(rows[i],rows[i]) for i in spatial[0])/x
 lag=[.5*sum(dot(rows[i],rows[j])**2 for i in spatial[0] for j in spatial[l])/x**2 for l in range(r)]
 pred=0.; pc=[0.]*r
 for p in product(range(N),repeat=3):
  if sum(p)==0:continue
  E=2*asinh(sqrt(x*sum(sin(pi*k/N)**2 for k in p)))
  d=tanh(E/2)/x; n=1/expm1(r*E)
  pred+=d*(1+2*n)
  for l in range(r):pc[l]+=4*d*d*n*(1+n)*cosh((r/2-l)*E)**2
 err=max(abs(mean-pred),*(abs(u-v) for u,v in zip(lag,pc)))
 assert err<2e-10
 return err
print("maximum real-space curl absolute error",max(check(r,x) for r,x in product((3,4),(1/9,.5,1.))))
def osc(E,x,r):
 d=tanh(E/2)/x
 n=1/expm1(r*E)
 p=[-expm1(-r*E)*exp(-r*E*k) for k in range(220)]
 diag=fsum(w*d*d*(k-n)**2 for k,w in enumerate(p))
 off=fsum(.5*sqrt(w*u)*d*d*(k+1)*(k+2) for k,(w,u) in enumerate(zip(p,p[2:])))
 exact=d*d*n*(1+n)
 assert abs(diag/exact-1)<1e-12 and abs(off/exact-1)<1e-12
 return abs(diag/(diag+off)-.5)
print("maximum oscillator midpoint fraction error",max(osc(y/r,x,r) for r,x,y in product((8,24,120),(.01,.5,1.),(.5,1.,2.,5.))))
```
