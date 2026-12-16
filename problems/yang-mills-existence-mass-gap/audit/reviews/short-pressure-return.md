# Wilson pressure kernel and a smaller tilt error

I verified Stack+ packet 5b6ce968d35c9a98bf69de7e1b3344974d1a086803d0d01576cfb4d4eb7b30d1, work/channel14/short-wilson.md SHA-256 5559dde97dda3b8b5e6ca8a99b7a038096889cb635e38006b4927b89865e3e72. Sections 1 and 2 pass for fixed group with the stated uniformity. I give an independent nonlinear substitution below which improves the power required in the tilt consequence from $R^{16}$ to $R^{12}$ for sufficiently large transverse side. This uses the actual discrete transfer and leaves the subsequent contour and infinite-volume questions separate.

## The proposed trial and localization

Use the product Gaussian convolution of covariance identity. In one coordinate with potential coefficient $s$, put $a=1+s/2$ and $b=\sqrt{a^2-1}=\sinh\omega(s)$. Gaussian integration of the kernel against $\exp(-bx^2/2)$ gives the same function times $(a+b)^{-1/2}=\exp(-\omega(s)/2)$. Indeed $a-1/(a+b)=b$. For $s>0$ this is the norm by the positive ground transform. For $s=0$ the convolution has norm one. Finite products give the claimed trace formula. An arbitrary offset in the codomain of a linear map can be decomposed into a range term removed by translating the input and an orthogonal term giving a constant reduction. Adding $\mu^2 I$ to the squared coefficient raises each $\omega$ by at most $\mu$ because $t\mapsto\omega(t^2)$ is 1-Lipschitz on $t\ge0$. The two-endpoint Rayleigh measure has the squared normalized eigenfunction as either marginal, so each modal covariance is $1/(2b)\le1/(2\mu)$.

The differential of $F_0$ at input norm $t$ has radial eigenvalue $\operatorname{sech}^2(t/\rho)$ and tangential eigenvalue $\rho\tanh(t/\rho)/t$. Both are positive, at most one and have logarithms bounded below by $-Ct^2$ globally. Exponential in a compact bi-invariant metric has norm of differential at most one by the integral formula. The matrix chord is bounded by length. Thus the kinetic exponent on the trial is bounded below by its Euclidean counterpart. The Haar Jacobian in the capped chart contributes a further log loss at most $Ct^2$, by evenness and strict positivity on a compact chart. The square-root Jacobian factors for the two endpoints have the required signs. Each face has a Taylor expansion of $\beta w$ with quadratic part $|Dx|^2/2$, odd cubic polynomial scaled by $\beta^{-1/2}$ and global remainder bounded by $C\beta^{-1}\sum_{e\in p}|x_e|^4$. Away from the small coordinate region use boundedness of the Wilson cost and domination of all lower-degree powers by the fourth power after rescaling. In the log quotient against the massive Rayleigh measure the added mass is favorable. The simultaneous odd moment vanishes. The fourth moment contribution is $O(N/(\beta\mu^2))$ and the Jacobian contribution $O(N/(\beta\mu))$. Jensen gives the trial bound. The trial need not be invariant because the positivity-improving kernel has a gauge-invariant Perron function.

For the upper estimate the three discarded blocks each have one multiplier bounded by $\exp(-A_0N/2)$ apart from the tilt factor. The elementary Laplacian has bounded spectral interval, so $E_f\le C N$ uniformly and the choice of $A_0$ is independent of the periods. The chord is globally equivalent to intrinsic distance for the fixed faithful group representation by compactness and injectivity. A Haar-translated bump whose support has radius $r$ has $L^2$ gradient at most $C/r$ after normalization. The exact overlap identity is one minus half the squared difference norm. This gives the claimed exponential comparison on near pairs for sufficiently small fixed $c_*$. Decreasing the Gaussian coefficient by $C/r^2$ raises the one-link normalization by a factor bounded by $\exp(C/(\beta r^2))$, by the same Laplace estimate. One can use the overlap domination first, then drop the near-pair restriction after inserting the bumps. The far-link norm follows from Schur and the bound of the tail by $(z_{\beta/2}/z_\beta)\exp(-c\beta r^2)$. For a fixed set $S$ of far links, integrate the local norm estimate using $\int\|\chi_\ell f\|^2\,d\ell=\|f\|^2$. The use of an arbitrary reference point in a nonempty low-action support requires no measurable selection because the eventual bound is independent of it.

The nonconstant tilt varies by $C(Nr+|S|)$ on the support. Each good short product has chord error $\le C Rr$, and each short column touched by a far link costs a bounded amount. The trace gradient involves boundedly many neighbors. Near variables use left exponentials at the reference point. In a retained face the two terms from backward links have the common adjoint plaquette prefactor in the packet, including repeated connectors at $R=1$. Taylor after right translation by the inverse reference plaquette leaves an error $C(r^2+r|I-U_{*,p}|)$. Thus the total negative magnetic error is $O(N\beta\eta^{-1}(r^4+r^2/\beta))$, bounded by $C N\eta$ at the proposed powers. In the local kinetic kernel the square roots of Haar densities contribute at most $\exp(C N r^2)$ after the constant factors are combined with $z_{\beta'}$. The chord between two small logs is at least $(1-Cr)|x-x'|$ by the integral derivative estimate for exponential as an ambient map. Decreasing the coefficient further to $\beta''$ and restoring normalized Euclidean convolution costs at most $\exp(CN\eta)$. The magnetic coefficient change affects the spectral trace by $O(N\eta)$ since $s\omega'(s)$ is bounded for bounded $s$. Deleting $O(|S|)$ rows changes the trace of $\omega$ by at most $C|S|$ by rank interlacing, padding the zero columns on far links. The independent sum over sets has cost bounded by $\exp(CN\eta)$ because $\exp(C-c/\eta)\ll\eta$. This validates the upper bound subject to the covariant trace estimate.

## Improvement by a nonlinear change of the high singular coordinates

The following estimates use the notation of short-wilson.md. Set $m=N\dim G$, $r>0$ small and assume
\[
    \beta r^3\ge1,\qquad
    \log(2/r)\le C R,\qquad
    H^2 R r\ge1,\qquad H\ge4R .
\tag{P1}
\]
The constants below can be taken uniform when the second constant is fixed. One may instead impose $H\ge r^{-1/2}$ for simplicity. The claim is
\[
       \log\|A(\gamma)\|\le -E_f+C N r+e^{-N}
\tag{P2}
\]
for the same tilt provided the walk-sorting error $C N R^4/\beta$ is at most $C N r$. For the application take $r=a R^{-4}$, $a>0$ small fixed, $H\ge C_a R^{3/2}$, and $\beta\ge C_a R^{12}$. When $R\ge \log(2/a)$ the constant in (P1) may be absolute, so choose $a$ after fixing all constants. For the finitely many smaller $R$ use the original $R^{16}$ bound, increasing $C_a$. This proves an arbitrarily small fixed tilt error relative to $M/R^3$ in the claimed range. The computation also applies to $r=\beta^{-1/3}$ when (P1) and the walk-sorting bound hold.

### Covariant counting and the top singular values

Let $D,d,\Delta$ be as in the packet, at any reference point with $V\le A_0N/\beta$. On the space of all links put
\[
      A_1=D^*D,\quad B=dd^*,\quad
      C_1=A_1+B=\Delta^{\oplus3}+L .
\]
Bounded incidence and the pointwise plaquette formula imply
\[
         \|L\|_{\rm HS}^2+\|Dd\|_{\rm HS}^2\le C N/\beta.
\tag{P3}
\]
Indeed every commutator of two shifts, with either orientation, is a translate and orthogonal transport times $I-\operatorname{Ad}(U_{*,p})$, bounded by the chord times a fixed constant. The number of summands at any row and the number of uses of a fixed plaquette are bounded. In the second term $Dd$ consists exactly of forward commutators.

For $0<x\le C$, the heat comparison at time $1/x$ gives
\[
 n_\Delta(x)=\#\{\lambda(\Delta)\le x\}
 \le C N(\sqrt x+H^{-1})^2(\sqrt x+R^{-1}).
\tag{P4}
\]
Use the heat walk expansion to compare with the free trace and the product of elementary Gaussian sums on the three cycles. Since $(u+v)^2\le2u^2+2v^2$, it follows under (P1) that
\[
 n_\Delta(x)\le C N x\quad(x\ge r),\qquad
 \sum_{\lambda(\Delta)\ge r}\lambda^{-1}\le C N .
\tag{P5}
\]
For the first bound, $H^{-2}R^{-1}\le r$ and $H^{-2}\sqrt x\le Cx$ since $H^2\sqrt r\ge H/\sqrt R\ge1$. For the second, dyadic summation of (P4) costs at most
$C N(1+R^{-1}\log(2/r)+H^{-2}r^{-1/2}+(H^2Rr)^{-1})$.

Ordering eigenvalues and using the Hilbert–Schmidt eigenvalue inequality on (P3),
\[
       \operatorname{Tr}\omega(C_1)\ge3\operatorname{Tr}\omega(\Delta)-C N r .
\tag{P6}
\]
For reference eigenvalues $x<r$ charge a bounded loss per eigenvalue by (P5). Above $r$ use $(\omega(x)-\omega(y))_+\le|x-y|/\sqrt{x}$ and Cauchy with (P5) and (P3). This costs $C N/\sqrt\beta\le C N r$. The Hilbert–Schmidt eigenvalue inequality also follows by comparing the trace of a product to the sum of products of decreasing eigenvalues, using the doubly stochastic matrix of squared overlaps.

Write $Q$ for the orthogonal projection onto $\operatorname{ran} d$ and $P=I-Q$. Pinching $C_1$ onto these two spaces increases its concave trace, by scalar Jensen on an eigenbasis of the two compressed operators. The $P$ block is $P A_1 P$. In the $Q$ block trace subadditivity as in the packet gives
\[
 \operatorname{Tr}\omega(Q C_1 Q)
 \le \operatorname{Tr}\omega(\Delta)+\|D Q\|_1
 \le \operatorname{Tr}\omega(\Delta)+C N r ,
\]
where $\|\cdot\|_1$ is the nuclear norm. Decompose the isometry $d\Delta^{-1/2}$ on the positive spectral space of $\Delta$ at $r$. The low part followed by $D$ has rank $\le n_\Delta(r)$ and bounded norm. The high part costs at most $\|Dd\|_{\rm HS}\|\Delta^{-1/2}1_{[r,\infty)}(\Delta)\|_{\rm HS}$ by (P3) and (P5). Since $\operatorname{rank} P=2m+\dim\ker d$ and $\dim\ker d\le n_\Delta(r)$, the decreasingly ordered eigenvalues $\lambda_i$ of $A_1$ therefore satisfy
\[
        \sum_{i\le2m}\omega(\lambda_i)
                  \ge 2\operatorname{Tr}\omega(\Delta)-C N r .
\tag{P7}
\]
Here compression cannot raise the $i$th largest eigenvalue.

A further consequence, for $r\le x\le C$, is
\[
       \#\{i\le 2m:\lambda_i\le x\}
                     \le C n_\Delta(2x)+C N/(\beta x^2).
\tag{P8}
\]
In fact, $C_1$ has at most this many eigenvalues $\le x$ by (P3) and ordered eigenvalue comparison with $\Delta^{\oplus3}$. Intersect its spectral space above $x$ with $\ker d^*$, of codimension at most $m$, to prove (P8).

### Row deletion and exact linearization

Repeat the kernel localization with radius $r$ and cost $1/(\beta r^2)\le r$. Delete all faces touching far links and also all faces at the reference point with chord greater than $r$. The combined rank loss is
\[
             j\le C(|S|+N/(\beta r^2))\le C(|S|+N r).
\]
Let $D_0$ denote the retained linear matrix, padded by zero columns if necessary and embedded in the real Hilbert space of matrix rows. Rank interlacing shows that (P7) still holds for $D_0^*D_0$ with an additional loss $Cj$, and (P8) holds after adding $j$ to its right hand side. Fix a large absolute $K_0$ and among the first $2m$ eigenvalues keep only those $\lambda_i\ge K_0r$. The loss of further trace is at most $C(Nr+j)$ by (P8). Let $\Pi$ be the corresponding left singular projection and $K$ the corresponding pseudoinverse, defined by inversion on these selected left singular vectors and zero on their complement. Then $D_0K=\Pi$, and
\[
       \|K\|\le (K_0 r)^{-1/2},\qquad
       \|K\|_{\rm HS}^2\le C(N+j/r).
\tag{P9}
\]
Indeed the inverse eigenvalue sum by dyadic intervals above $r$ is at most $C\sum_{x=r,2r,\ldots} [n_\Delta(2x)+N/(\beta x^2)+j]/x$, up to a fixed spectral upper bound. Equations (P4), (P5) and $\beta r^3\ge1$ give (P9).

Use the true retained chord array, translated on the right by the reference plaquette inverses,
\[
     b+D_0 x+E(x),\qquad
     y=x+K E(x).
\]
Work on the convex product of near log balls of radius $C r$, keeping only near coordinates. All selected right singular vectors vanish on far columns. The deleted reference faces ensure $\|E'(x)\|\le C r$ by the exact derivative in the packet and bounded incidence. Thus the change is one-to-one with smooth inverse on its image, by $\|K E'\|\le C\sqrt{r/K_0}<1/2$. No global extension of the map is needed. The retained magnetic potential satisfies the exact bound
\[
              V(U)\ge \tfrac12\|\Pi(b+D_0 y)\|^2 .
\]
Indeed $\Pi D_0 K E=\Pi E$. The absolute log Jacobian of either change is at most $C(Nr+j)$, because
\[
      |\log\det(I+K E')|\le 2\|K E'\|_1
         \le C\|K\|_{\rm HS}\|E'\|_{\rm HS}
         \le C r\sqrt{N+j/r}\sqrt N .
\]
Use $(I+K E')^{-1}$ at the preimage for the inverse Jacobian. Both Haar factors are estimated in the original $x$ coordinates.

### Anisotropic kinetic bound

This step avoids the larger uniform operator-norm loss from the substitution. For $u=x-x'$ and $v=y-y'$ one has
\[
 |v|^2-|u|^2
    \le 2\langle v,v-u\rangle
    \le C r |K^*v|\,|u|.
\]
Consequently $|u|^2\ge \langle v,[(1-Cr)I-Cr K K^*]v\rangle$ by Young's inequality. After including the local chord comparison and the changed coefficient of convolution the kinetic precision can be taken to be $\beta Z$ with
\[
       Z=(1-C_1r)I-C_1 r K K^*,\qquad
       I/2\le Z\le I,\qquad
       -\log\det Z\le C(Nr+j).
\]
Take $K_0$ large in (P9) before choosing $r$ small. All derivative constants used in $C_1$ are independent of $K_0$. Normalize the resulting Gaussian, paying the indicated log cost. Its covariance $\beta^{-1}Z^{-1}$ gives a convolution bounded above in quadratic-form order by the normalized Gaussian of covariance $\beta^{-1}I$, by the Fourier multipliers. Extend the transformed inputs by zero for this comparison, keeping the same magnetic factors on both sides. This is an operator comparison on the full Euclidean space and does not require the covariance and magnetic matrix to commute.

The resulting magnetic trace is the sum in (P7) after the indicated deletions. The tilt changes by $O(Nr+|S|)$ on the initial support. All costs are $C(Nr+|S|)$ in the logarithm. Far kernels have norm at most $\exp(-c\beta r^2)\le\exp(-c/r)$ per link, so the sum over $S$ again costs $C N r$. The short winding comparison of the packet now gives (P2). Its walk-sorting error condition holds for the displayed application because $R^4/\beta\le C_a^{-1}R^{-8}$. The argument does not control a continuum residual spectrum.


The independent exact script work/infrared-resume/short_pressure_check.py, SHA-256 aa7f52426948c2e65f11bc676adcb78dd3f1cb539646a6ffbcbff46033db0082, checks 120 rational projected identities and anisotropic metric inequalities. Omitting the correction fails 120 cases and assuming the metric is unchanged fails 62. It also tests the inverse dyadic trace scaling at 35 exponents. The later fast-slice argument in power-pressure.md gives a stronger candidate estimate without this substitution.
