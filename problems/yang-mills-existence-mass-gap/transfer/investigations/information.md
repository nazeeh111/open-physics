# What propagates across a Wilson time slice?

This investigation studies the actual Wilson transfer, positive representations of its correlations and counterexamples to inference from finite observations. These are proposed mathematical arguments for review. The calculations in [the independent check](../checks/information.py) test finite instances. They do not constitute a formal verification of the proofs.

* **Part I** derives the leading weak-coupling spectrum in each electric sector of a fixed finite spatial three-torus. The low operator is a quartic matrix Schrödinger operator. Its gap in a sector is strictly positive at its own scale. The full regulator can also have much smaller splittings between center sectors.
* **Part II** proves a local sufficient criterion for exponential decay, directly from the Wilson density at strong coupling, uniform in the spatial volume. The proof integrates out leaves of random graphs on each time slab before counting paths.
* **Part III** proves two obstructions to extending that positive expansion. Independent swaps of two replicas force long-range connectivity on the raw links at weak coupling. For the six based plaquettes at a site, even modulo joint conjugation, exact independent swaps force one component at **every** coupling. This persists as a high probability obstruction at resolution finer than the typical plaquette fluctuations.
* **Part IV** gives the volume-uniform probability bound on rare plaquettes used above. It keeps all four global holonomies and treats the exceptional logarithm for the rank-one simple algebra.
* **Part V** constructs a gapless, reflection-positive process matching the full joint laws of a gapped process at any prescribed finite list of times.
* **Part VI** sharpens the fixed-size result by computing the leading exponential rate of the sector splittings for every global form, whenever the center is nontrivial.

The joint large-volume and weak-coupling limit remains open. In particular none of these arguments settles the Millennium problem.

## I. The low spectrum at fixed spatial circumference in lattice units

### I.1. Statement and normalization

Let $G$ be compact and connected with nonabelian simple Lie algebra $\mathfrak g$ of real dimension $d$. Fix a faithful unitary representation of degree $D$, identify the group with its image, and use the norm $|A|^2=D^{-1}\operatorname{tr}(A^*A)$, with real inner product. Put
```math
 W(U)=1-D^{-1}\operatorname{Re}\operatorname{tr}U=\tfrac12 |U-I|^2,\qquad
 b_\beta=\int_G e^{-\beta W(g)}\,dg .
```
Haar measures are probability measures. In a spacetime torus the Wilson weight is the exponential of $-\beta$ times the sum of $W(U_p)$ over elementary plaquettes, each unoriented square counted once. Write $N\ge4$ for the number of sites in each spatial direction, $v=N^3$, $E=3v$, $M=G^E$, and $S(U)$ for the sum over spatial plaquettes in a slice. On $L^2(M)$ define
```math
 K_\beta(U,V)=e^{-\beta S(U)/2}\,
 b_\beta^{-E}\exp\!\left(-\tfrac{\beta}{2}\sum_e |U_e-V_e|^2\right)
 e^{-\beta S(V)/2}.
 \tag{1}
```
Temporal links average (1) over the gauge action $U_{xy}\mapsto g_xU_{xy}g_y^{-1}$. This gives (1) on the invariant subspace since the convolution commutes with the action. The scalar normalization cancels in energy differences. The kernel is positive as an operator. Expand the exponential of the real matrix inner product in tensor powers to obtain positive definite factors. It is also strictly positive pointwise, so the largest eigenvalue is simple and has a strictly positive eigenfunction. Indeed taking the absolute value improves any sign-changing real maximizer strictly. Gauge transformations and the central twists below fix the normalized positive maximizer.

Multiplying every link crossing one spatial seam by a fixed element of the finite center $Z(G)$ preserves (1) when applied on both sides. The three commuting seam operations give a group $C=Z(G)^3$. Write $\lambda_{0,\beta}^{\chi}\ge\lambda_{1,\beta}^{\chi}\ge\cdots$ for eigenvalues on the gauge-invariant space in character $\chi$ of $C$. The vacuum belongs to character $1$.

On the adjoint-invariant subspace of $L^2(\mathfrak g^3)$ let $\mu_0<\mu_1\le\mu_2\le\cdots$ be the eigenvalues of the Friedrichs realization
```math
 \mathcal L=\tfrac12\left(-\Delta+\sum_{i<j}|[X_i,X_j]|^2\right).
 \tag{2}
```
Put $\gamma(u)=\operatorname{arcosh}(1+u/2)$, and
```math
 E_* = d\sum_{k\in(\mathbb Z/N)^3}\gamma\left(4\sum_i \sin^2(\pi k_i/N)\right),
 \qquad \lambda_* = e^{-E_*}.
```

**Theorem I.** For fixed $G$, representation, $N$, character and eigenvalue index $j$, as $\beta\to\infty$,
```math
 \lambda_{j,\beta}^{\chi}
  = \lambda_*\left(1-\beta^{-1/3}\frac{\mu_j}{N}
                         +o_{G,N,j}(\beta^{-1/3})\right).
 \tag{3}
```
In particular the first nonzero energy in the trivial character, measured from the actual vacuum and in units of inverse time, is
```math
 \frac{-1}{a}\log\frac{\lambda_{1,\beta}^{1}}{\lambda_{0,\beta}^{1}}
   = \frac{\mu_1-\mu_0+o(1)}{Na\,\beta^{1/3}},
 \tag{4}
```
where $a$ is the lattice spacing. If $Z(G)\ne 1$, the full periodic space also has $|C|-1$ excited levels at $o(1/(a\beta^{1/3}))$. Those levels count in the full periodic spectrum. The repeated leading ground energy in (3) does not establish degeneracy at finite $\beta$.

The scale and the quartic description have historical precedents. See [Lüscher, Nuclear Physics B 219 (1983), 233–261](https://infomall.org/sites/dsc/jpac/QCDRef/1980s/SOME%20ANALYTIC%20RESULTS%20CONCERNING%20THE%20MASS%20SPECTRUM%20OF%20YANG-MILLS%20GAUGE%20THEORIES%20ON%20A%20TORUS%20-%20Luscher%20-%201983.pdf), for the small-volume expansion, and [van Baal, Nuclear Physics B 264 (1986), p. 548 ff.](https://www.lorentz.leidenuniv.nl/research/vanbaal/DECEASED/HOME/JOUR/NPB264_548.pdf), for electric flux. We prove (3) for the discrete Wilson kernel with bare parameter $\beta$. Every localization constant in this part may depend on $N$. The expansion neither uses nor proves renormalized finite-volume perturbation theory.

### I.2. Two estimates for the kernel

Write $\epsilon=\beta^{-1/6}$. The width of a normalized convolution step is $O(\epsilon^3)$. On the compact group, the chord and Riemannian distances are comparable, and ordinary normal coordinates at the identity give
```math
 b_\beta=(2\pi)^{d/2}\epsilon^{3d}\operatorname{vol}(G)^{-1}
          (1+O(\epsilon^3)).
```
Here the volume uses the induced metric. For the estimate integrate on a fixed small chart, scale by $\epsilon^3$, and use the quadratic leading term and a Gaussian upper bound for the error of the exponential. The contribution off that chart is exponentially small. The second moment of the product convolution distance is at most $C\epsilon^6$.

For real cutoffs $\sum_i \eta_i^2=1$, the difference between $\langle f,K_\beta f\rangle$ and $\sum_i\langle \eta_i f,K_\beta\eta_i f\rangle$ has kernel
```math
 \tfrac12 K_\beta(U,V)\sum_i(\eta_i(U)-\eta_i(V))^2 .
```
If the map $U\mapsto(\eta_i(U))_i$ is $L$-Lipschitz into Euclidean space, the absolute value of this form is at most $CL^2\epsilon^6\|f\|_2^2$ by the second moment and the Schur bound. We use partitions into balls of radius $\delta=\epsilon^2$ with $L\le C/\delta$. They can be formed by a maximal separated net, taking scaled smooth bumps with a smaller region where they equal one and dividing by their square-sum root. The overlap in local charts is bounded at fixed dimension. The resulting cost is $O(\epsilon^2)$. The cutoffs need not respect the gauge action for upper bounds on the full space.

The second estimate concerns the flat-coordinate kernel. If multiplication on both sides of normalized Gaussian convolution of variance $\epsilon^6$ in $\mathbb R^m$ is by $e^{-|B u+c|^2/(4\epsilon^6)}$, its norm is at most
```math
 \exp\left(-\tfrac12\operatorname{Tr}\gamma(B^*B)\right).
 \tag{5}
```
Translation removes the projection of $c$ onto the range of $B$. Its perpendicular component decreases the norm. Scale $u$ by $\epsilon^3$ and diagonalize. For one squared singular value $s>0$, let $q=1+s/2$ and $\alpha=\sqrt{q^2-1}$. The function $e^{-\alpha u^2/2}$ gives eigenvalue $(q+\alpha)^{-1/2}$ by Gaussian integration. The weighted Schur test with this same positive function proves the upper bound. A zero singular value contributes norm one. A constant positive coordinate metric is handled by transforming to orthonormal coordinates and using its volume in the convolution. A fractional change $O(\delta)$ in the variance or in the squared coefficients changes (5) by a relative $O(\delta)$ for bounded singular values in fixed dimension, since $\gamma(s^2)=2\operatorname{arsinh}(s/2)$ for $s\ge0$.

We specify how the comparison is used. On a coordinate ball of diameter $C\delta$ close to a point $p$ by $O(\delta)$, the squared chord between two points bounds their squared coordinate distance in the metric at $p$ below by $1-C'\delta$ times that distance, by differentiating the embedding. The volume density relative to the metric at $p$ is $1+O(\delta)$. After conjugation by the square root of the density the normalized convolution is thus bounded pointwise above by $1+O(\delta)$ times normalized Gaussian convolution with a variance enlarged by $1+O(\delta)$. Replacing $f$ by $|f|$ permits this kernel comparison. These estimates hold in fixed smooth charts with uniformly nondegenerate metrics.

### I.3. Selecting the flat connections

Write $\Phi(U)=(U_p-I)_p$ for the spatial face map. In coordinates centered at a flat field, let $B=D\Phi$, using the induced tangent metric. The quantity
```math
 E(U)=\tfrac12\operatorname{Tr}\gamma(B^*B)
```
at a flat field is minimized precisely at the orbits with central winding holonomies. In particular this accounts for flat triples outside any common maximal torus of $G$.

To prove it, act on site functions with values in the complexified adjoint representation by the unitary covariant shifts $S_i f(x)=\operatorname{Ad}(U_i(x)) f(x+e_i)$. Flatness makes them commute. The face differential in right-trivialized link coordinates is the curl formed with $S_i-I$. In a joint eigenvector the three-component curl has two squared singular values $\sum_i |s_i-1|^2$ and a zero, where $s_i$ are the shift eigenvalues. Hence $E(U)=\operatorname{Tr}\gamma(6I-A)$, with $A=\sum_i(S_i+S_i^*)$ on site functions. The power series
```math
 \gamma(6-x)=\gamma(6)-\sum_{n\ge1} c_n x^n
```
has $c_n>0$ by expanding $((6-x)(10-x))^{-1/2}$ and integrating. It converges absolutely at both endpoints $\pm6$ by monotone convergence at $6$. The trace of $A^n$ is a sum over returning walks, and each term is the trace of an orthogonal transformation, at most $d$. Thus $E(U)\ge E_*$, with strict inequality if any winding holonomy acts nontrivially in the adjoint representation. The kernel of that representation is the center. Flat connections with fixed central holonomies are gauge equivalent by integrating along paths from a base site. This gives precisely $|C|$ disjoint compact orbits.

On any closed region separated from these orbits the localized norm is at most $\lambda_*-c$ for some $c>0$ and all small $\epsilon$. Indeed, a sequence of possible offending $\delta$-balls has centers tending along a subsequence to a point on the compact manifold. A nonflat limit suppresses the multiplication factors exponentially. At a flat limit linearize $\Phi$ at the centers. The remainder is $O(\delta^2)$, so
```math
 |\Phi|^2\ \ge\ (1-\epsilon)|\Phi_{\rm affine}|^2
              -C\epsilon^{-1}\delta^4 .
```
The last loss divided by $\epsilon^6$ is $O(\epsilon)$. Apply (5) and continuity at the flat limit. Compactness and the strict minimum prove the assertion. Localization costs $O(\epsilon^2)$.

### I.4. A bound near each central orbit

It suffices by the seam symmetries to work near the orbit of the identity links. Let $d_0$ be the ordinary gradient on the spatial torus, with the sign corresponding to a gauge variation $a_x-a_y$. Decompose real link fields orthogonally as
```math
 \operatorname{im}d_0\ \oplus\ \mathcal H\ \oplus\ \mathcal Z .
```
The harmonic space $\mathcal H$ consists of constant triples, and the ordinary curl $d_1$ is injective on $\mathcal Z$, as is seen by the same shift computation. Identify $H\in\mathfrak g^3$ with the constant field $H_i/\sqrt v$ so this identification is isometric.

A tubular chart for the orbit is
```math
 (k,h,z)\longmapsto k\cdot\exp(h+z),
 \qquad k\in G^{v-1},\quad h\in\mathcal H,\quad z\in\mathcal Z .
 \tag{6}
```
Here $k$ is a gauge based at one vertex, the exponential is componentwise and $|h|+|z|$ is small. The based group parametrizes the whole orbit freely. The normal exponential gives (6) by the tubular neighborhood theorem, since the gauge action is isometric. An invariant function is exactly a function of $h,z$ invariant under simultaneous constant conjugation. Locally use gauge coordinates centered at the particular $k$, by left multiplication by that $k$.

Let $P$ denote the orthogonal projection removing the spatial mean separately in each face direction. Evaluate the face map at $k=1$ in (6), which leaves its norm unchanged. Since a constant link field has constant faces, translation equivariance gives
```math
 P\Phi(h,z)=A(h)z+O(|z|^2),\qquad
 (1-P)\Phi(h,z)=b(h)+O(|z|^2).
 \tag{7}
```
The derivative $A(0)=d_1|_{\mathcal Z}$ is injective. The map $b(h)=\Phi(h,0)$ has quadratic leading term $B(h)_{x,ij}=v^{-1}[h_i,h_j]$ at each site, in the orthonormal harmonic coordinates. In particular $\|Db(h)\|\ge c|h|$ for small $h$. For the leading term choose a nonzero component $h_i$ and vary another component in a direction with nonzero bracket. Compactness on the unit sphere and the zero Lie-algebra center give the bound.

For a localization ball in (6), if it does not meet $|z|\le\delta$, the first bound in (7) suppresses its kernel by $e^{-c\delta^2/\epsilon^6}$. Otherwise take a center with harmonic coordinate $h_0$ and freeze the metric at $(k_0,h_0,0)$, which is within $O(\delta)$ of the ball. For this local metric comparison replace (6) by the chart
```math
 (a,h,z)\mapsto k_0\cdot\big(\exp(a)\cdot\exp(h+z)\big),
 \qquad \sum_x a_x=0 .
```
This is an invertible chart near $(0,0,0)$, with uniform bounds for small $h_0$. Replacing a nearby based gauge by a mean-zero exponential followed by a constant gauge rotates $h,z$ together and preserves their norms. Such a factorization follows from the inverse function theorem at the identity. At $(0,h_0,0)$, translation invariance now makes the constant block orthogonal to both mean-zero blocks. All estimates in (7) hold in these coordinates.

On the ball, (7) implies
```math
 |\Phi|^2\ge (1-C\delta)|A(h_0)z|^2
       +\tfrac12|b(h_0)+Db(h_0)(h-h_0)|^2-C\delta^4 .
 \tag{8}
```
For the first term the error in the vector is $O(\delta |z|)$, absorbed by injectivity. The second uses the Taylor remainder and the inequality $|u+w|^2\ge |u|^2/2-|w|^2$. The cost $\epsilon^{-6}\delta^4$ is $O(\epsilon^2)$. Formula (5) applied in the frozen metric has two contributions. The mean-zero part, including the free gauge directions, gives $E_*+O(|h_0|^2)+O(\delta)$ in the negative logarithm. Indeed the nonzero singular values of the map $(a,z)\mapsto A(h_0)z$ stay separated from zero, with constant rank. Their trace function in (5) is smooth by finite-dimensional functional calculus, and its first derivative vanishes by adjoint invariance, since $\mathfrak g$ has no invariant linear functional. The harmonic part gives at least $c|h_0|$, by the derivative estimate and the behavior of $\gamma$ at zero. Thus the localized norm is at most
```math
 \lambda_*\exp(C\epsilon^2-c|h_0|)
```
after shrinking the fixed chart. Combining all regions, the partition estimate proves, for some $c,C>0$,
```math
 \langle f,(1-K_\beta/\lambda_*)f\rangle
 \ \ge\ c\int_M\min(1,\operatorname{dist}(U,\mathcal M))|f(U)|^2\,dU
            - C\epsilon^2\|f\|^2 ,
 \tag{9}
```
where $\mathcal M$ is the union of the central orbits. On the retained balls the distance is at most $C(|h_0|+\delta)$, and on the suppressed balls the deficit is bounded away from zero. This is the estimate that prevents loss of low-energy vectors between neighborhoods.


### I.5. Resolving the two widths

In (6) let $J(h+z)\,dh\,dz\,dk$ be Haar probability in the chart with $dk$ the normalized based-group Haar. Multiply invariant functions by $\sqrt J$, rescale
```math
 h=\epsilon^2 H,\qquad z=\epsilon^3 Z,
```
and use the square root of the dilation Jacobian. The resulting functions $F(H,Z)$ are in ordinary Lebesgue $L^2$ and are invariant under the joint adjoint action. Denote the conjugated kernel by $K_\epsilon^{\rm loc}$. Use zero extension outside the tube. Write $G_\epsilon$ for Gaussian convolution of variance $\epsilon^2$ in $H$, and
```math
 Q(Z,Z')=(2\pi)^{-\dim\mathcal Z/2}
  \exp\left(-|Z-Z'|^2/2-(|d_1 Z|^2+|d_1 Z'|^2)/4\right).
```
This compact positive operator has largest eigenvalue $\lambda_*$ by (5). The normalized positive Gaussian eigenfunction $\varphi$ is simple, hence invariant under simultaneous conjugation. Let $P_\varphi$ be the projection in $Z$.

For every fixed $R$, with both arguments restricted to $|H|,|H'|\le R$ and the fixed tube, we have the operator norm expansion
```math
 K_\epsilon^{\rm loc}
   =G_\epsilon\otimes Q
    +\epsilon^2\left(-\tfrac12 |B(H)|^2 (G_\epsilon\otimes Q)
                                      +D_\epsilon\right)
    +o_R(\epsilon^2).
 \tag{10}
```
Here $D_\epsilon$ is uniformly bounded on this region and
$P_\varphi D_\epsilon P_\varphi=0$ on the full Euclidean domain, compressed at the indicated $H$-cutoffs. The tube truncation of this last identity has an exponentially small error. The coefficient is
```math
 |B(H)|^2=\frac1v\sum_{i<j}|[H_i,H_j]|^2
```
in orthonormal harmonic coordinates.

We give the kernel details since a mass term in (10) would change the result. In the potential,
```math
 \epsilon^{-3}\Phi(\epsilon^2 H,\epsilon^3 Z)
    = d_1 Z+\epsilon B(H)+\epsilon^2 B_1(H,Z)
      +O_R\!\left(\epsilon^3(1+|Z|^3)\right),
```
where $B_1$ is bilinear. The term $\langle d_1 Z,B(H)\rangle$ vanishes because a curl has zero spatial mean. At order $\epsilon^2$ the two multiplication factors each contribute $-|B|^2/4$, and their remaining corrections are linear in $H$. Replacing $H'$ by $H$ in these corrections costs $O_R(\epsilon^3)$ times a polynomial in $Z,Z'$ and $s=(H'-H)/\epsilon$.

For the kinetic term fix the output based gauge at the identity, integrating the other one as $k=\exp(\epsilon^3\xi)$. Put $n=\epsilon^2 H+\epsilon^3 Z$ and $w=s+Z'-Z$, viewing $s$ as a constant field. The rescaled chord
```math
 \epsilon^{-3}\big(\exp(n+\epsilon^3 w)^{\,k}-\exp n\big)
       = w+d_0\xi +\epsilon^2 L(H,w,\xi)+O_R(\epsilon^3 P)
```
uses the gauge action in the superscript. Here $L$ is the derivative in $n$ at zero of the linearized difference in $w,\xi$, hence linear in $H$. Throughout this paragraph $P$ denotes a fixed polynomial bound in the absolute values of $s,Z,Z',\xi$. This follows by integrating the derivative along the segment in the chart and then expanding the derivative at the origin. At leading order the three vectors $s,Z'-Z,d_0\xi$ are orthogonal. The volume factors $\sqrt{J(n)J(n')}$ have only linear-in-$H$ corrections at order $\epsilon^2$, and the Haar density of $k$ has no correction at that order. To check the constant, $J(0)$ equals $\det(d_0^*d_0|_{\rm based})^{1/2}\operatorname{vol}(G)^{v-1-E}$, where the determinant uses the gradient from the based coordinate space. Gaussian integration in $\xi$ cancels this determinant. The factors from the Gaussian normalization, the based Haar probability and the dilation leave exactly the density of $G_\epsilon$ times that of $Q$.

All remaining terms at order $\epsilon^2$ have the form of the leading kernel times a polynomial linear in $H$, after integrating the Gaussian in $\xi$. They are covariant under constant conjugation. Sandwiching by $\varphi$ gives an adjoint-invariant linear functional of $H$ **for the potential terms**, which vanishes. For the kinetic terms one must also check dependence on $s$. Before integrating $\xi$, the correction to the squared chord is the first variation of the pullback metric in (6) in the constant direction $H$, evaluated on $(\xi,s,Z'-Z)$. In exponential coordinates the link metric has zero first derivative. The gauge derivative expressed in link exponential coordinates has leading value $d_0\xi$ and first variation a linear combination of $[\xi_x,H_i]$ and $[\xi_y,H_i]$ on a link $xy$. Terms linear in $\xi$ integrate to zero against its centered Gaussian, including the terms involving $s$. The surviving quadratic term in $\xi$ yields a scalar invariant linear in $H$, hence zero. This proves the stated sandwich identity without treating $s$ as an invariant argument.

For norm control, shrink the tube once. In it (7) yields $|\Phi|\ge c|z|$. The based action is free and the map (6) is a diffeomorphism on a slightly larger tube, so for $k$ near the identity the chord is bounded below by a constant times $(|n'-n|^2+|\log k|^2)^{1/2}$. Away from that identity neighborhood the chord is bounded away from zero. Both statements follow from compactness and the injective differential on a closed smaller tube. The first bound is used for $k$ near the identity, and the second after further shrinking the tube. After change of variables the Gaussian tails in $s,Z,Z',\xi$ dominate every polynomial above. For instance restrict all four norms to $\epsilon^{-1/20}$ to perform Taylor expansion of the exponentials with a remainder $C_R\epsilon^3 P$ times a weaker Gaussian, and use the original Gaussian bounds outside. Integration against $dH'=\epsilon^{\dim\mathcal H}ds$ cancels the prefactor of the $H$-kernel. The two Schur bounds prove (10).

### I.6. Spectral convergence

The operator in the $H$-variables selected by (10) is
```math
 L_v=\tfrac12\big(-\Delta_H+|B(H)|^2\big)
           \simeq v^{-1/3}\mathcal L ,
```
by dilation $H=v^{1/6}X$. Its form controls $\int |H|\,|\psi|^2\,dH$. Indeed for each cyclic pair $(i,j)=(1,2),(2,3),(3,1)$ take $-\Delta_{H_j}+v^{-1}|[H_i,H_j]|^2$ at fixed $H_i$. The oscillator lower bound is $v^{-1/2}\operatorname{Tr}|\operatorname{ad}H_i|$, at least $c_v|H_i|$ by the zero center of $\mathfrak g$. Add the three bounds. This gives compact resolvent by local Sobolev compactness and tightness. The ground state is simple and positive by strict positivity of the Schrödinger heat kernel, for example by the Brownian bridge formula for this continuous nonnegative potential. It is invariant. There is therefore a strictly positive separation above it in the invariant subspace.

Consider the forms $\epsilon^{-2}(1-K_\beta/\lambda_*)$ on one character space. For an invariant smooth compactly supported $\psi(H)$ use $F=\psi\varphi$ in the identity tube, cut off at its outer edge. Extend by character translates to all central tubes and normalize by $|C|^{-1/2}$. Kernels between different tubes have exponentially small norm since the tubes are separated. Formula (10) and the Gaussian Fourier multiplier show that the forms on these tests converge to the form of $L_v$. Such smooth functions form a core by cutoff, mollification and averaging over constant conjugations. This proves the variational upper bounds, also for every finite-dimensional trial space.

For the lower bounds take a fixed finite family of orthonormal low eigenvectors along a subsequence achieving a lower limit. Their scaled energies are bounded above by the trial estimate and below by (9). The same upper bound holds on their unit sphere. Equation (9) bounds the squared norm outside distances $R\epsilon^2$ from the central orbits by $C/R$. Localize with a square partition into the central tubes out to $2R\epsilon^2$ and the exterior, constant on the inner tubes out to $R\epsilon^2$. A sine and cosine transition makes the Lipschitz constant at most $C/(R\epsilon^2)$. The scaled localization error is $O(R^{-2})$, and by (9) the exterior form is bounded below by $-C/R$. By character symmetry each central contribution is identical. Retain the identity contribution with the norm factor $\sqrt{|C|}$.

Write its rescaled function as $F_\epsilon=\psi_\epsilon(H)\varphi(Z)+F_\epsilon^\perp$. In (10) the leading scaled defect bounds below
```math
 \epsilon^{-2}\int \big(1-e^{-\epsilon^2|p|^2/2}\big)
           |\widehat{\psi_\epsilon}(p)|^2\,dp
  + c\,\epsilon^{-2}\|F_\epsilon^\perp\|^2 ,
 \tag{11}
```
because $Q$ has a simple maximal eigenvalue separated from the rest. The other terms in the scaled form are bounded for fixed $R$. Thus $F_\epsilon^\perp\to0$, and $\psi_\epsilon$ is precompact in $L^2$. Its support is bounded, and at frequencies above $M$ the integral bound gives a squared tail $O_R(M^{-2})$ for $\epsilon M\le1$. On a convergent subsequence the first term has lower limit at least the gradient energy, by restriction to bounded frequencies then monotone convergence. The $D_\epsilon$ form tends to zero by the sandwich identity, and the quartic term converges by strong convergence and bounded harmonic support. This gives the lower form bound for the localized limits.

Use increasing integer $R$ and a diagonal subsequence. In the common rescaled space the localized vectors differ from the uncut identity-tube vectors by at most $C/\sqrt R$, by (9). Thus the uncut family converges strongly and the limits are orthonormal, invariant, and in the $\varphi$ factor. Lower semicontinuity of the limiting form now removes the cutoffs, since the lost bounds are $O(R^{-1}+R^{-2})$. Apply the same argument to every linear combination on the finite-dimensional family, using the common subsequence. The variational lower bounds prove (3).

For fixed $N,\beta$ the spectral conclusion implies the proposed three-time inequality whenever $r$ is an upper bound on the normalized nonvacuum eigenvalues raised to the chosen number of time steps. Equation (3) computes their leading behavior sector by sector. It gives no common $r<1$ on the sequence $N\to\infty,\ \beta\to\infty,\ Na\to\infty$. The estimates above use compactness of a configuration manifold whose dimension is $3N^3d$, a smallest nonzero spatial frequency of order $N^{-1}$, and a fixed positive separation from the other flat orbits after cutting out fixed tubes. None supplies the required dependence on $N$.

### I.7. Comparing all electric sectors

**Theorem I′.** If the center is nontrivial then at fixed $N$ there are $c,C>0$ for which the full finite-volume gap $\Delta_{N,\beta}$ obeys
```math
 e^{-C\sqrt\beta}\ \le\ a\Delta_{N,\beta}\ \le\ e^{-c\sqrt\beta}
 \qquad(\beta\text{ sufficiently large}).
 \tag{12}
```
In particular sector counting changes the scale. Neither constant is claimed uniform in $N$.

For the upper bound choose disjoint small fixed tubes about the central orbits. On the exterior $O$ of tubes of half this radius the compression of $K_\beta$ has norm at most $\lambda_*-\eta$ by I.3. Write $\rho(U)=\operatorname{dist}(U,O^c)$ and $W=e^{\tau\sqrt\beta\,\rho}$ here for a weight on $M$. For $0<\tau<1$, the Schur test gives
```math
 \|W K_\beta W^{-1}-K_\beta\|\le C\tau .
```
Indeed the extra absolute kernel factor is at most $\tau\sqrt\beta\,d(U,V)e^{\tau\sqrt\beta\,d(U,V)}$, integrable against the normalized Gaussian bound uniformly. Let $\phi$ be the normalized positive eigenfunction at $\lambda_0=\lambda^1_{0,\beta}$. Restrict its weighted eigenvalue equation to $O$. For small fixed $\tau$, the compressed weighted operator has norm below $\lambda_0-\eta/2$ for large $\beta$, and the source from $O^c$ has bounded norm. Thus $\|W1_O\phi\|\le C$. The $L^2$ mass outside the original tubes is exponentially small in $\sqrt\beta$. The pieces inside are equal by seam symmetry. Multiplying those pieces by the phases of any nontrivial character and taking zero outside makes a unit vector after normalization, orthogonal to the vacuum, whose Rayleigh quotient differs from $\lambda_0$ by $O(e^{-c\sqrt\beta})$. This uses exponential separation of the kernels between distinct tubes.

For the lower bound, let $A$ consist of all tubes of radius $R\epsilon^2$, with $R$ large and fixed. By (9) and the upper bound just proved, $\phi$ and a normalized second eigenfunction $f$ both have squared norm at least $3/4$ in $A$. There is an integer $L\le C\sqrt\beta$ common to every $U,V\in A$ with
```math
 K_\beta^L(U,V)\ge \beta^{\dim M/2}e^{-C\sqrt\beta}.
 \tag{13}
```
To see this, first move each endpoint to its central orbit in steps of size $\le\beta^{-1/2}$, in at most $C_R\beta^{1/6}$ steps. Connect the resulting fields by a constant-length path of flat fields, uniformly in the two choices. The based gauge orbits are connected compact manifolds. Central seam holonomies can be joined inside a common maximal torus, holding every link off the seams at the identity. The resulting commuting seam fields are flat. Divide these paths into steps of size $\le\beta^{-1/2}$, adding extra constant steps at a flat field to make $L$ common. Around every intermediate position integrate on a ball of radius $c\beta^{-1/2}$. On these balls $\beta S\le C$ in the flat portion and $\beta S\le C_R\beta^{1/3}$ in the short endpoint portions by smoothness of the face map. Thus the total exponent cost is $O_R(\sqrt\beta)$. Each kernel normalization contributes at least $c\beta^{\dim M/2}$, and each intermediate volume at least $c'\beta^{-\dim M/2}$. This proves (13).

By the one-step Gaussian bound and $\lambda_0\to\lambda_*>0$, the eigenvalue equation gives $\|\phi\|_\infty\le C\beta^{\dim M/4}$. Consequently $\lambda_0^{-L}K_\beta^L(U,V)\ge e^{-C\sqrt\beta}\phi(U)\phi(V)$ on $A^2$, adjusting $C$. Test the difference form of the ground-state transform against $f/\phi$. Its nonnegative integrand is half the normalized kernel times $\phi(U)\phi(V)$ times the squared difference of the two ratios. Retaining $A^2$ gives
```math
 1-(\lambda_1/\lambda_0)^L
 \ge e^{-C\sqrt\beta}\left(\|\phi\|_A^2\|f\|_A^2-
                                      |\langle\phi,f\rangle_A|^2\right)
 \ge \tfrac12 e^{-C\sqrt\beta}.
```
Orthogonality bounds the restricted inner product by $1/4$. Dividing by $L$ and using $1-x\le-\log x$ proves (12).

## II. A sufficient condition from local time slabs

### II.1. A positive expansion with fewer paths

Use the same spatial torus and an arbitrarily long periodic time axis. In this part choose the faithful representation with no invariant vectors, possible by deleting the trivial summand. Write $u(g)=D^{-1}\operatorname{Re}\operatorname{tr}g$, and $\nu=\int u^2$. Then $\int u=0$ and $\nu\le1/4$. Indeed every nontrivial irreducible representation has degree at least two, and the $L^2$ norm of a normalized trace is at most $1/2$ by character orthogonality and convexity. Permit plaquette parameters $0\le\beta_p\le\beta$ for the estimate. The spectral conclusion will use the isotropic choice.

Take two independent fields $U,V$. For each plaquette expand its two-copy factor by choosing either a constant $e^{-2\beta_p}$ or the nonnegative remainder
```math
 e^{\beta_p(u(U_p)+u(V_p))}-e^{-2\beta_p}.
```
Call the remainder active. Conditional on the fields all choices are independent, with active probability
```math
 p_p=1-\exp[-\beta_p(2+u(U_p)+u(V_p))].
```
We bound joint activation for a family with an ordering such that each face has one link absent from all later faces. For such a family of $m$ faces the probability is at most $q^m$, with
```math
 D_\beta=1+\nu\big[e^{5\beta}(e^\beta-1)-\beta\big],
 \qquad q=1-e^{-2\beta}/D_\beta^2 .
 \tag{14}
```
To prove it, condition off the two copies of the designated link of the first face. In one copy its density is proportional to $e^{A(g)+\beta_p u_p(g)}$, where $A$ is the sum for at most five other incident faces. Each individual normalized trace in this formula has Haar mean zero, squared norm $\nu$ and absolute value at most one. We have $|A|\le5\beta$, $\|A\|_2\le5\beta\sqrt\nu$, and $\int e^A\ge1$. Expanding in powers of $A$ gives $|\int u_p e^A|\le\nu(e^{5\beta}-1)$. Also
```math
 \int e^A(e^{\beta_p u_p}-1-\beta_p u_p)
       \le \nu e^{5\beta}(e^{\beta_p}-1-\beta_p).
```
It follows that $\int e^{A+\beta_p u_p}/\int e^A\le D_\beta$. Applying this to both independent copies bounds the conditional mean of $p_p$ by $q$, uniformly in the exterior. The remaining activation probabilities do not use the designated link. Iterate the conditional estimate. This step never replaces the joint Wilson law by a product of single-plaquette marginals.

In each time slab, active temporal plaquettes correspond to spatial edges, and temporal links to spatial vertices. Delete an active temporal face whenever a temporal link occurs in just that remaining face. Integrating the two copies of that link gives a constant by Haar invariance. No endpoint test on a spatial slice uses the deleted variable. Repeat to obtain a graph whose nonempty components have minimum degree at least two. Associate one hyperedge to each such component. Its vertices are the spatial links at the bottom and top corresponding to the component edges. Associate an ordinary four-link hyperedge to each active purely spatial plaquette. This construction is for a fixed activation choice and is exact after deletion.

For bounded slice tests $f,g$ on disjoint supports $A,B$, the covariance is half the expectation of
$(f(U)-f(V))(g(U)-g(V))$, using the conjugated first factor for complex covariance. If there is no hyperedge path from $A$ to $B$, interchange the two copies on all components meeting $A$, including the internal temporal variables of their hyperedges. Haar and all remaining factors are unchanged. The integrand changes sign. Consequently
```math
 |\operatorname{Cov}(f,g)|\le
 2\|f\|_\infty\|g\|_\infty\Pr(A\longleftrightarrow B).
 \tag{15}
```
This is in the spirit of [Gandolfi's two-copy random-cluster bound](https://arxiv.org/abs/1804.04247). The deletion step uses the actual temporal-link integrals.

### II.2. A count with a fourth power at small coupling

If $q<1/9$, put
```math
 R(q)=1+\frac{12q}{1-9q},\quad
 D(q)=25q^4\,\frac{(4-10q)(1-q)}{(1-5q)^4},\quad
 \theta(q)=4R(q)D(q).
 \tag{16}
```
For separation $n\ge1$ in the shorter periodic time distance,
```math
 \Pr(A\longleftrightarrow B)
 \le |A|\,R(q)\frac{\theta(q)^n}{1-\theta(q)}
 \qquad\text{if }\theta(q)<1 .
 \tag{17}
```

Here is the count. Choose a shortest hyperedge path with consecutive elements joined by a chosen spatial link. Nonconsecutive hyperedges have disjoint spatial-link supports. An initial run of purely spatial plaquettes from a given link has at most $12$ next-link choices for its first step, then $9$ per subsequent step, since the immediately previous square is excluded. This gives the sum $R$, including the empty run.

Within a temporal hyperedge, let $e$ be the entering edge in the spatial projection. Some connected subgraph consists of a simple cycle and possibly a stem beginning with $e$ and ending on that cycle. If $e$ is on a cycle take just the cycle. Otherwise remove the bridge $e$ and follow a nonbacktracking path from one of its ends until the first repeated vertex. The minimum degree ensures this is possible. Every cycle has length at least four. For $k$ total edges there are at most $(k-3)5^{k-2}$ choices. For the cycle through $e$, fix the direction of $e$, use at most five choices for each further edge except the forced last one. For a stem of length $r\ge1$, including $e$, there are at most $2\cdot5^{r-1}$ choices. The cycle of length $k-r$ at its tip has at most $5^{k-r-1}/2$ choices after excluding the incoming edge and counting both traversal directions. Sum over $r=1,\ldots,k-4$.

A chosen exit edge is either among these $k$ edges or can be reached by adjoining a simple branch of new edges ending at that edge. For the latter take a shortest path to the exit edge set and append the edge. There are at most $4k$ unused outgoing half-edges on the original subgraph, since it has $k$ vertices of ambient degree six and $k$ internal edges. Further steps have at most five choices each. With a factor $q$ per required activation the sum for this subgraph and exit is bounded by $k q^k(1-q)/(1-5q)$. Summing over $k\ge4$ gives $D(q)$. Allow both incident time slabs and both exit slices, for a factor $4D$.

For this argument take at least three time slices, so that distinct neighboring slabs share at most one slice. To justify assigning $q$ per face, retain only the witnesses just counted along the shortest path. Each temporal witness is a subset of its original hyperedge, and contains the chosen entering and exit links in projection. Process the witnesses from the start. The remaining hyperedges beyond the immediate successor are disjoint from the current spatial-link support. A temporal witness has at least one entire time side untouched by its successor. Indeed, two components in the same slab are disjoint and a different slab or a spatial square meets at most one side. Every temporal face in the witness therefore has an available link on the untouched side. A spatial square has a link absent from its successor, since otherwise that square could have been bypassed in the original shortest path, also when it is first. This gives the ordering needed for (14). Witnesses never charge a face twice. The upper count may include extra sequences, but the probability bound is only applied to the sequences with this ordering. Each temporal witness changes time by at most one step. A path needs at least $n$ such witnesses. Summing spatial runs interspersed with $k\ge n$ temporal witnesses proves (17).

### II.3. Consequences and the exact limitation

For any $0<\beta\le1/25$, (14) gives $q<0.083$ even at $\nu=1/4$, and (16) gives $\theta<1$. The inequalities are checked by rational Taylor bounds in the companion script. Letting the period tend to infinity at fixed spatial volume gives the stationary ground-state law of (1), since the compact transfer has simple leading eigenvalue. Equations (15)–(17) bound every bounded slice autocovariance by a test-dependent finite constant times $\theta^n$. In the spectral measure of a vacuum-subtracted slice vector, any positive mass above $\theta$ contradicts these inequalities for large $n$. Multiplication of the strictly positive vacuum wavefunction by bounded invariant functions gives a dense set. Hence the full normalized physical transfer has spectrum in $\{1\}\cup[0,\theta]$ and its vacuum is simple.

This proves the raw three-time inequality for all finite physical families at these regulated couplings, with $s,h$ integer multiples of $a$ and $r=\theta^{h/a}$. The estimate is uniform in spatial volume. For any local infinite-volume limit at fixed coupling, the stronger inequality for two times with the vacuum term subtracted passes to bounded cylinder tests by convergence of the joint laws. To see this for a positive-time cylinder, use its associated transfer vector, multiply one copy by a time translation, and use $\langle f,T^n f\rangle-|\langle\Omega,f\rangle|^2\le\theta^n(\|f\|^2-|\langle\Omega,f\rangle|^2)$ in each volume. All three matrix elements are finite-cylinder expectations. Completion of the reflection space then preserves the bound.

For $\beta\downarrow0$ the mass lower bound in lattice units is $4|\log\beta|+O(1)$. This behavior comes from the temporal cycle required by Haar integration. The large-$\beta$ regime necessary for a Wilson continuum construction has $q\to1$. Keeping $\beta$ small while sending $a\to0$ forces the lower bound in physical units to diverge and cannot supply the requested nontrivial theory.

## III. A constraint on positive representations

Suppose two independent Wilson fields have local records $X_l,X'_l$ and there is an auxiliary random partition of the labels $l$, possibly chosen using both complete fields. Require that, conditionally on the partition, the joint law of the records is invariant under interchanging the two copies on any union of its parts. The parts may be dependent and the partition rule may use all the data. Under this symmetry the covariance bound (15) holds for record functions using the event that a part meets both supports. The next results show why this upper bound can lose essentially all the information about the physical gap.

Use an even periodic 4-cube of side $N\ge6$ and the isotropic law of I.1. Throughout this part the constants may depend on $G$ and the representation, uniformly in $N$. Part IV supplies an estimate for high-action plaquettes independent of the other results.

### III.1. Raw links

**Theorem IIIa.** Take the positive links themselves as records. For any partition as above, the probability that two prescribed coplanar links lie in different parts tends to zero as $\beta\to\infty$, uniformly in the links, side and partition.

Fix a coordinate plane. An elementary square is split if its four links meet at least two parts. Set $t=A\log\beta/\beta$ with $A$ a sufficiently large fixed number. Call a pair of plaquettes bad if either original has $W>t$ or one of the fourteen nonconstant choices of replica for the four links gives $W\le t$. For any specified set $S$ of squares in the plane,
```math
 \Pr(\text{all of }S\text{ bad})\le q_\beta^{|S|},\qquad
 q_\beta=O((\log\beta/\beta)^{d/8}).
 \tag{18}
```
For the first event this follows from the joint plaquette bound of Part IV. For mixed choices, apply independent vertex Haar gauges to the second field. At a vertex where the chosen copy changes around the square, the local gauge occurs exactly once. Conditional on all the other gauges and both starting fields, the mixed plaquette is Haar. The Haar probability of $W\le t$ is $O(t^{d/2})$. Four-color the plane by the two coordinate parities. At least a quarter of any required set of mixed failures belong to one color and have disjoint vertices. The gauge estimate multiplies on this set. Original high-action events are unchanged by these gauges. Summing the possible assignments of causes, including both replicas for the first event, proves (18).

Condition on both fields and the partition and toss fair independent coins to swap each part. On a split square the probability of a nonconstant choice is at least $1/2$. If the original square pair was good, a nonconstant choice makes the new pair bad. More generally, among the orientation patterns of its parts at most one complementary pair can give a good square pair. Indeed, if there is any good pattern, changing a proper nonempty set of its link assignments produces a mixed plaquette above the threshold. Accordingly, whenever all squares of $S$ are split the expected number of bad squares after the coins is at least $|S|/2$. Jensen's inequality, conditional symmetry and (18) imply for $\alpha>0$
```math
 \Pr(S\text{ split})\, e^{\alpha|S|/2}
 \le \mathbb E e^{\alpha\,\#\mathrm{bad}(S)}
 \le (1+(e^\alpha-1)q_\beta)^{|S|}.
```
Taking $e^\alpha=(1-q_\beta)/q_\beta$ for small $q_\beta$ gives the bound $\delta_\beta^{|S|}$ with $\delta_\beta=2\sqrt{q_\beta(1-q_\beta)}$. This argument does not assume independent splits.

For completeness, view the squares as sites of the plane torus. Adjacent unsplit squares have the same part. If two given unsplit sites have different parts, label the sites by whether they are unsplit and in the first part. The dual edges separating unlike labels form an even graph and decompose into simple cycles. At least one has odd intersection count with a fixed path between the sites. A contractible such cycle bounds a disk containing at least one site. For length $m<N$ its lift stays within a box of side $O(m)$ of that site. For $m\ge N$ the whole torus has at most $m^2$ possible starts. Thus at most $C m^2 3^m$ cycles are relevant, including winding cycles. Each cycle edge has a split incident site, with at most $2^m$ assignments of those sites and at least $m/4$ different sites. The failure probability is bounded by
```math
 2\delta_\beta+C\sum_{m\ge4}m^2(6\delta_\beta^{1/4})^m=o(1).
```
Choose an incident square for each given link. This proves IIIa. A bounded chain of coordinate planes extends the same conclusion to arbitrary links.

### III.2. Local gauge-invariant plaquette data

At a site $x$ record all six forward plaquettes
```math
 F_{ij}(x)=U_i(x)U_j(x+e_i)U_i(x+e_j)^{-1}U_j(x)^{-1}\quad(i<j)
```
**modulo a common conjugation at that site**. Use inverses in the reverse order. The distance on such tuples is the minimum over common conjugations of the maximum of the six chord distances.

**Theorem IIIb.** At every finite $\beta\ge0$, with probability one no nonconstant sitewise choice of the two copies of these tuples is the plaquette field of any links. Consequently every partition with the independent swap symmetry consists of one part almost surely. This holds even for independent Haar links at $\beta=0$, for which far separated tuple sets are independent. The conclusion uses the six tuples with their relative color orientations. It does not apply to the six separate traces.

Here and below the local argument takes place on
```math
 S_j(y)=\{y+n:n_i\ge0,\ \sum_i n_i\le j\}.
```
Use the 15 bases in $S_2(y)$, 140 links based on $S_3(y)$, and 70 vertices in $S_4(y)$. We need only the infinitesimal Bianchi calculation from [the earlier based-plaquette analysis, Section 2](https://github.com/nazeeh111/open-physics/blob/1b803a7a84a2621bacd2314d26511240eae3ca8d/problems/yang-mills-existence-mass-gap/paper/plaquette-inverse.tex). We include its verification and give a separate rank argument for the splicing claim.

At a base $x$ write $f_{ij}=F_{ij}(x)$, $u_i=U_i(x)$, $G_{i,jk}=u_i F_{jk}(x+e_i)u_i^{-1}$. The two reorderings of the path $ijk$ into $kji$ give
```math
 G_{i,jk}f_{ik}G_{k,ij}= f_{ij}G_{j,ik} f_{jk}
 \quad(i<j<k).
 \tag{19}
```
Using right derivatives $\partial u=(\delta u)u^{-1}$, the difference between the two derivatives with all face values held fixed is the linear map
```math
 (M_x w)_{ijk}=(1-\operatorname{Ad}G_{i,jk})w_i
 +\operatorname{Ad}(G_{i,jk}f_{ik})(1-\operatorname{Ad}G_{k,ij})w_k
 -\operatorname{Ad}(f_{ij})(1-\operatorname{Ad}G_{j,ik})w_j.
 \tag{20}
```
Here $w_i=\partial u_i$. Both spaces have dimension $4d$. The determinant is nonzero generically. To verify this choose a principal compact triple $t_1,t_2,t_3$ with cyclic brackets $[t_1,t_2]=t_3$ and common Lie-algebra centralizer zero. In the complexification take $H$ the sum of the positive coroots, write it as $\sum c_i H_i$ in simple coroots, and use $e=\sum\sqrt{c_i}E_i,\ f=\sum\sqrt{c_i}F_i$ in the standard simple-root normalization. The coefficients $c_i$ are positive and every simple root takes value two on $H$, by simple reflection. Thus $[e,f]=H,\ [H,e]=2e,\ [H,f]=-2f$. The compact triple is $(e-f)/2,\ \mathrm i(e+f)/2,\ \mathrm iH/2$. Commuting with $H$ forces an element into the Cartan and then commuting with $e$ kills it. See also [Kostant's principal subgroup theorem](https://doi.org/10.2307/2372999).

Let $I_\ell$ be left multiplication by the imaginary quaternion units on $\mathbb R^4$, and choose a constant two-form $\Omega$ with $*\Omega=\sum I_\ell t_\ell$. The map $T=\sum I_\ell\otimes\operatorname{ad}(t_\ell)$ satisfies
```math
 T^2=T-1\otimes\sum_\ell\operatorname{ad}(t_\ell)^2
```
by quaternion multiplication and the brackets. It is invertible since the negative sum of squares is positive definite. The local test links $U_i(x)=\exp(\eta\sum_j x_j\Omega_{ji}/2)$ have faces $I+\eta\Omega_{ij}+O(\eta^2)$. Indexing the triples by the complementary coordinate and orientation sign makes (20) equal to $-\eta T+O(\eta^2)$. Hence the determinant is a nonzero analytic function. In particular at each of the five bases in $S_1(y)$, generically, the variations of the faces on $S_1(x)$ determine the variation of the outgoing star at $x$.

Now use the full matrix face map $F:G^{140}\to G^{90}$ and its differential $J$. Split its base coordinates into $A,A^c$, with $z=y+e_j\in A$ and $y\notin A$. Choose a point with maximal rank of $J$ at which all these local matrices are invertible. A nonempty open maximal-rank set meets the simultaneous dense regular set. We claim
```math
 \operatorname{rank}J_A+\operatorname{rank}J_{A^c}>
                  \operatorname{rank}J .
 \tag{21}
```
Otherwise the image of $J$ would be invariant under the coordinate projection $1_A$, by equality of the dimensions of the image and the product of its projections. Vary the outgoing star at $z$ by arbitrary $v_i$ and nothing else. Suppose $Jw=1_AJv$. The star recovery at $z$ gives $w(z)=v(z)$ since all forward neighbor variations of faces there are zero. For every $i\ne j$, the same recovery gives $w(y+e_i)=0$, since the faces used for this recovery have zero variation. The only forward bases in $S_2(y)$ where the variation of the original star can enter are $z$ and $y$.

The target variation at $y$ is zero. For $i,k\ne j$, the equations for $F_{ik}(y)$ give $w_i(y)=\operatorname{Ad}(F_{ik}(y))w_k(y)$, since both neighbor stars have zero variation. Thus the three $w_i(y)$ with $i\ne j$ are determined by one $d$-vector. The remaining three equations, for $F_{jk}(y)$ with $k\ne j$, determine each $v_k(z)$ from these vectors and $w_j(y)$, since the coefficient of $v_k(z)$ is the invertible $\operatorname{Ad}(U_j(y))$. This would span $3d$ independent dimensions from at most $2d$, a contradiction.

To make (21) into a support statement, let $r$ be the maximal rank of $F$. The mixed map $(U,V)\mapsto(F_A(U),F_{A^c}(V))$ has rank at least $r+1$ at the diagonal point just used. Select $r+1$ real output coordinates of the embedding giving a nonzero minor. The projected mixed map is a submersion almost everywhere by analyticity on its connected domain. Thus its pushforward of a density is absolutely continuous, by a countable cover of submersion charts. The same projection of the original image is null by Sard's theorem. The pair law on the patch has a density, so the splice is almost surely unrealizable. If it were realizable modulo sitewise conjugation it would be realizable exactly by vertex gauge transformations. There are finitely many local masks, and every nonconstant global mask separates an adjacent pair. This proves IIIb.

### III.3. Resolution of order $\beta^{-1/2}$

Allow records decoded at each site to within $\eta/\sqrt\beta$ of the actual six-tuple in its quotient metric, almost surely. Require the swap property of the **decoded arrays**, allowing arbitrary dependence in the construction. For any two prescribed sites $x,y$,
```math
 \lim_{\eta\downarrow0}\limsup_{\beta\to\infty}
 \ \sup_{N,x,y,\ {\rm allowed\ partitions}}
     \Pr(x\text{ and }y\text{ in different parts})=0 .
 \tag{22}
```
In particular some fixed fraction of the fluctuation scale already forces uniformly high connectivity. There is no claim for coarser data.

We prove the linearized support fact needed here. In the simplex patch, let $dv$ be the ordinary lattice curl of a Lie-algebra link field. Allow independent site frames $g_x$ and define
```math
 \Psi(v,g)_{x,ik}=\operatorname{Ad}(g_x)(dv)_{x,ik}.
```
Its image is closed, being the compact orbit of a linear subspace. The analogue of (21) holds for this map. Work at $g=1$ since rank is unchanged by a fixed rotation of the outputs. At a typical $f=dv$, a tangent vector is $\delta f=du+[a_x,f]$. Its lattice exterior derivative at $x$ satisfies
```math
 (d\delta f)_{ijk}(x)=
 \sum_{\rm cyclic\ }[a_{x+e_i}-a_x, f_{jk}(x+e_i)],
 \tag{23}
```
using $df=0$. The four rows determine the four differences generically. The constant curvature $\Omega$ above is the curl of the linear potential, and (23) then has the invertible quaternion matrix up to sign.

As before project a star curl at $z=y+e_j$ to the bases in $A$ with $y\notin A$. Its derivative in (23) vanishes at $z$ and all $y+e_i$ for $i\ne j$. At $z$ the only surviving base term is the cyclic sum of the differences $v_i-v_k$, which is zero. The four-difference recovery implies $a_{y+e_i}=a_z$ for $i\ne j$, by using the common successor $z+e_i$. At $y$ the right side of (23) therefore depends on at most one $d$-vector $a_z-a_y$. But the components $jik$ of the left side contain the differences $v_i-v_k$ for $i,k\ne j$, spanning $2d$ dimensions. This proves strict rank. The same projection and Sard argument shows mixed linear curls have probability zero of lying in $\operatorname{im}\Psi$ under any pair density, after introducing independent Haar frames. Membership is invariant under those frames, so the statement holds in fixed frames too. One can use tree-gauged linear coordinates, since every link field is uniquely a gradient based at the root plus a field vanishing on that tree. This is a linear isomorphism and gradients drop out.

Return to two Wilson fields. A split across $y,z$ implies that a mixed tuple on $S_2(y)$ separating them can be approximated by realizable data to within $2\eta/\sqrt\beta$. Indeed, interchange just the part containing $z$. Conditional symmetry means that the resulting decoded arrays still belong almost surely to the set within $\eta/\sqrt\beta$ of realizable arrays. There are finitely many possible swaps. Triangle inequality gives the mixed approximation for the original arrays.

Call a patch hot if any of its 90 plaquettes in either copy has $W>A/\beta$. In any family of $m$ disjoint patches the probability they are all hot is bounded by $\delta_A^m$, $\delta_A\to0$, by IV.2 and a finite union bound per patch. On a cool patch fix the coordinate tree from the root taking steps in increasing axis order. Every non-tree link in this gauge is within $C\sqrt A/\sqrt\beta$ of the identity. To see it, compare the canonical route to its end with the route to its start followed by the link. Sorting the last step uses at most three adjacent swaps, and all their faces are in $S_2(y)$. The same estimate holds for an approximating field with $C(\sqrt A+\eta)$ in place of $C\sqrt A$.

The 71 non-tree links may therefore be written as $\exp(\beta^{-1/2}v_e)$ on a fixed bounded set for fixed $A$. Conditional on all other links, **including the tree**, the scaled coordinates of these links in both copies have a joint density bounded by a constant independent of the exterior and of $\beta\ge1$ in the chart. Indeed the conditional action has Hessian bounded by $C\beta$ on this fixed finite product of compact groups. At a minimum, a ball of radius $c/\sqrt\beta$ witnesses at least a constant times the maximal density times its volume in the normalization integral. Tree gauge acts by fixed left and right translations on the other links here. The bound on the density relative to Haar is canceled by the chart scaling.

The scaled chords $\sqrt\beta(F-I)$ converge uniformly on that bounded set to $dv$, with error $O_A(\beta^{-1/2})$. If the mixed approximation exists then a splice of the two curls lies within $C\eta+O_A(\beta^{-1/2})$ of $\operatorname{im}\Psi$. By the zero-measure assertion and closedness, the Lebesgue volume of these events in the bounded coordinate set tends to zero as first $\beta\to\infty$, then $\eta\downarrow0$. Only finitely many masks occur. Thus the conditional probability of a cool patch admitting such a splice is at most $p_{A,\eta,\beta}$, with that same limiting behavior.

For $m$ disjoint patches, sum over which are hot. Condition out the remaining patches successively, keeping the hot events fixed. The probability all $m$ admit the required splice is at most $(\delta_A+p_{A,\eta,\beta})^m$. For a specified set of $m$ adjacent-site bonds in a coordinate plane greedily select at least $m/C$ disjoint patches, since each has bounded radius and each base has finitely many outgoing bonds. Hence the probability all $m$ bonds are split is at most $(\delta_A+p_{A,\eta,\beta})^{m/C}$. The dual contours of III.1 now have every edge on a split bond by labeling sites by membership in one part. The same count gives (22) on the plane by choosing $A$ large, then $\eta$ small and $\beta$ large. At most four axial segments join arbitrary sites, proving the general case.

The argument is a warning about recovering too much information. At $\beta=0$, the field of tuples has finite dependence and yet the exact connectivity upper bound never contracts. A successful representation can instead swap variables before decoding, allow changes in a collar of the swapped region, or keep signed cancellations. The proof in II uses the first option.

## IV. Joint control of atypical Wilson plaquettes

### IV.1. Keeping the four global holonomies

On a periodic 4-cube of side $N\ge4$ put $V=N^4$ and $Z_N(\beta)=\int e^{-\beta\sum W(U_p)}dU$. Write $\delta_G=1$ if $\mathfrak g\simeq\mathfrak{su}(2)$, zero otherwise. For $\beta\ge1$ we claim
```math
 \left|\log Z_N(\beta)+\tfrac d2(3V-1)\log\beta
                 -\delta_G\log\log(2+\beta)\right|\le C_G V .
 \tag{24}
```
In particular the ratio $Z_N(\beta/2)/Z_N(\beta)$ is at most $\exp(C_G V)$ uniformly in $\beta\ge1$, with a harmless adjustment below $\beta=2$. This removes a volume-versus-$\log\beta$ restriction that would arise by leaving the four winding links completely free in the upper estimate. Compare the pivot argument in [the earlier SU(2) plaquette calculation](https://github.com/nazeeh111/open-physics/blob/4c6eccc11fc2b0af3066a928c80e081498989d24/problems/yang-mills-existence-mass-gap/su2-plaquette.md) and the multireflection method of [Faria da Veiga and O'Carroll](https://arxiv.org/abs/2205.07376v2).

First consider, for $t\ge1$,
```math
 I(t)=\int_{G^4}e^{-t D(g)}\,dg,\qquad
 D(g)=\sum_{i<j}W(g_i g_j g_i^{-1}g_j^{-1}).
```
We show
```math
 I(t)\asymp_G t^{-d}(\log(2+t))^{\delta_G}.
 \tag{25}
```
Here two-sided comparison means positive constants depending on the indicated fixed data. The corresponding algebra integral is related to the bosonic matrix integral studied by [Austing and Wheater](https://arxiv.org/abs/hep-th/0103159). We give a local proof that also handles commuting group elements that do not lie in one torus.

For a compact Lie algebra $\mathfrak a$, let $J_{\mathfrak a}(t)$ integrate $e^{-t\sum_{i<j}|[X_i,X_j]|^2}$ over the unit ball in $\mathfrak a^4$. Norms may be any fixed invariant Euclidean norms. For an abelian factor this contributes a bounded volume. For a direct sum one can bound above and below by product balls of fixed radii, changing $t$ by fixed factors. We prove the analogue of (25) for simple algebras and $J$ by induction on dimension.

At a commuting tuple $H$ in the annulus $1/2\le |H|\le1$, write $\mathfrak k$ for the common centralizer, $k=\dim\mathfrak k$, $z=\dim Z(\mathfrak k)$, and $\mathfrak m=\mathfrak k^\perp$. The centralizer is proper here. The commuting skew maps $A_i=\operatorname{ad} H_i$ on $\mathfrak m$ have no joint zero mode. The map $y\mapsto(A_i y_j-A_j y_i)_{i<j}$ on $\mathfrak m^4$ therefore has kernel $\{(A_i b)_i:b\in\mathfrak m\}$ by simultaneous diagonalization. Take its orthogonal complement $Y$, of dimension $3(d-k)$. The map
```math
 (b,x,y)\longmapsto \operatorname{Ad}(\exp b)(H+x+y),
 \quad b\in\mathfrak m,\quad x\in\mathfrak k^4,\quad y\in Y
```
is a diffeomorphism in sufficiently small coordinate boxes around the tuple by its derivative. The squared bracket sum there is comparable to
```math
 |y|^2+\sum_{i<j}|[x_i,x_j]|^2 .
 \tag{26}
```
In fact at $y=0$ the brackets lie entirely in $\mathfrak k$, and the $\mathfrak m$-projection varies with $y$ by the injective linear map just described plus $O((|x|+|y|)|y|)$. The full change is $O(|y|)$. These give both directions of (26).

The local upper estimate for the annulus is therefore a constant times $t^{-3(d-k)/2}J_{\mathfrak k}(c t)$. The induction hypothesis on the simple factors of the compact reductive algebra $\mathfrak k$ gives total power
```math
 \tfrac32(d-k)+(k-z)=d+\tfrac12(d-k)-z,
 \tag{27}
```
up to powers of $\log t$. The last increment is nonnegative. The center of $\mathfrak k$ acts faithfully by commuting skew maps on $\mathfrak m$, since a kernel would be central in $\mathfrak g$. It requires at least $z$ real two-planes with independent nonzero weights. Equality $d-k=2z$ for a proper centralizer forces the rank-one simple algebra. Indeed each such plane then has its own independent weight and there is no fixed remainder. The semisimple part of $\mathfrak k$ commutes with the center and thus acts by commuting rotations on these planes, necessarily trivially. It would be an ideal of the ambient simple algebra, so vanishes. The bracket of any two distinct planes vanishes because their sums and differences of weights are absent. Each individual plane together with its self-bracket then forms a nonzero ideal, by Jacobi and invariance under $\mathfrak k$. Simplicity forces just one plane and $d=3$.

A finite cover of the commuting set and exponential suppression on its complement bound the annular integral by $O(t^{-d-1/4})$ for $d>3$, using the half-integer strict gain in (27) to absorb logarithms. For $d=3$ every nonzero commuting algebra tuple has a one-dimensional abelian centralizer, giving $O(t^{-3})$ and a matching lower estimate on an interior box. On the dyadic annulus scaled down by $2^{-j}$, the volume acquires $2^{-4dj}$ and $t$ becomes $2^{-4j}t$. Summing until that parameter becomes less than one gives $O(t^{-d})$ in higher rank. The smaller ball has the same order. A ball of radius $c t^{-1/4}$ gives the lower bound. For $d=3$ each of order $\log t$ annuli contributes order $t^{-3}$. This completes the induction.

For a commuting group tuple $H$, use the same splitting with $A_i=1-\operatorname{Ad}(H_i)$ on the orthogonal complement of the common fixed Lie algebra. The maps are commuting normal maps without joint kernel on that complement. Local coordinates are simultaneous conjugation of $(\exp(x_i+y_i)H_i)_i$ by $\exp b$ with $x,y,b$ as above. The differential of the group commutators in $y$ is the same alternating system up to sign. At $y=0$ one has the commutators of the small exponentials $\exp x_i,\exp x_j$ alone. Their logarithms are in $\mathfrak k$ and their norms are comparable to $|[x_i,x_j]|$. For this last fact, the difference $e^{\operatorname{ad}x_i}x_j-x_j$ is $[x_i,x_j]$ times the operator $\int_0^1 e^{s\operatorname{ad}x_i}ds$, close to the identity. Exponentiation on a small ball is bi-Lipschitz, and right multiplication is isometric. This proves (26) for the group potential as well. Proper centralizers obey (27). For the rank-one case the equality centralizer is abelian. At the central tuples the algebra ball estimate itself gives both the leading upper estimate and matching lower bound. Compactness finishes (25).

Now fix a maximal tree of the nonwrapping box by taking the route from the origin in increasing coordinate order to each site. Set its links to identity by a gauge transformation. The remaining $3V+1$ links have product Haar reference by successively changing coordinates. Reserve the four wrapping links $H_i$ whose transverse coordinates vanish. They are exactly the winding holonomies along the axes. The other $n=3V-3$ links can be replaced by $n$ distinct plaquette variables $P$ with product Haar reference, retaining the $H_i$.

Here are the triangular choices. For a nonwrapping link $U_i(x)$ outside the tree, choose the largest $j>i$ with $x_j>0$. The face $ij$ at $x-e_j$ uses $U_i(x)$, the earlier $U_i(x-e_j)$ and two tree links. Use increasing coordinate sum. Next, for a wrapping $i$-link other than $H_i$, choose a transverse $j$ with $x_j>0$. The face $ij$ at $x-e_j$ uses the earlier wrapping link at smaller transverse sum and two already available nonwrapping links. The selected faces are distinct, since each has one last unknown when used. Haar invariance under products and inversion proves the claim.

The total action $S_4$ is at least $\sum_P W(P)$. Also $D(H)\le N^2 S_4$. Indeed for each winding pair compare the paths $i^N j^N$ and $j^N i^N$ by $N^2$ adjacent swaps. Each plaquette of that plane occurs once, and the chord triangle inequality followed by Cauchy–Schwarz gives the bound, with disjoint orientations for distinct pairs. Thus
```math
 Z_N(\beta)\le (C\beta^{-d/2})^n I\!\left(\frac{\beta}{2N^2}\right).
```
For the lower bound use the $n$ untransformed links, restricting every nonwrapping one to a $c/\sqrt\beta$ ball about the identity, and every wrapping one to such a ball about its $H_i$. In the reference configuration only the doubly wrapping squares contribute, exactly $N^2$ copies per commutator. The squared triangle inequality yields $S_4\le2N^2D(H)+CV/\beta$. Consequently
```math
 Z_N(\beta)\ge e^{-CV}(c'\beta^{-d/2})^n I(2\beta N^2).
```
Equation (25), boundedness of $I(t)$ above and below for $0\le t\le1$, and $n/2+1=(3V-1)/2$ give (24). Changing the integral arguments by these powers of $N$ costs $O_G(1+\log N)$ in the logarithm, absorbed by $O_G(V)$.

### IV.2. High-action sets

On an even torus, for any set $S$ of distinct elementary squares and $A\ge1$, there are $c,C>0$ with
```math
 \Pr\{W(U_p)> A/\beta\ \text{for all }p\in S\}
                      \le (C e^{-cA})^{|S|}.
 \tag{28}
```
To verify this on the even torus, use the event on a closed unit 4-cube that at least one of its 24 boundary squares is hot. Assign each requested square to an incident cube, using at least $|S|/24$ different cubes. Reflection through a coordinate vertex plane and its antipodal partner is positive on real functions of one closed half. Condition on the links tangent to the two fixed planes. The complementary interiors are independent and have reflected laws, since no plaquette uses links from both open halves. This also allows observables using the common tangent links.

For the resulting reflection-invariant cube event $B$, let $p$ equal the probability of $B$ on every cube to the power $1/V$. The probability on any $k$ distinct cubes is at most $p^k$. Here is a proof of this version of the chessboard estimate. For $p>0$ maximize the probability divided by $p^k$ over subsets. Reflection and Cauchy–Schwarz bound the square of the ratio by the product for the two reflected repeated halves, since the new cardinalities sum to $2k$. Both repeated halves of a maximizer therefore maximize. If a ratio exceeds one, start from a nonempty maximizing set and repeat halves to fill the torus. A run of filled cubes along an axis of length below $N/2$ can be doubled by reflecting at its end. Once the run reaches $N/2$, repeat a filled half. Perform this successively along all axes on filled rectangular blocks. This gives the full set with ratio one, a contradiction. If the fully repeated event has probability zero, the same doubling from any positive-probability nonempty event via reflection contradicts that zero. See also [Biskup on chessboard estimates](https://arxiv.org/abs/math-ph/0610025v2).

When every cube has a hot face, at least $V/4$ squares are hot since each belongs to four cubes. The full probability is therefore at most $e^{-AV/8} Z_N(\beta/2)/Z_N(\beta)$ by separating half the action. Equation (24) proves (28). Two replicas obey the analogous bound by independence and summation over the assignments to replicas. This argument controls arbitrarily correlated exceptional configurations. A plaquette being typical gives no estimate on its own of what correlations it can transmit.

## V. A gapless process with the same finite-time information

Here is a test outside gauge theory for proposed inference rules based on finite records. It preserves **every joint count distribution** at the prescribed times, as well as positive transfer, a unique vacuum and a bounded observable that detects the hidden slow modes. Its representation uses independent arrivals of individuals with exponential lifetimes.

Use time units $h=1$ for convenience. Take a finite positive measure $\omega=\sum_j w_j\delta_{\lambda_j}$ with countably many atoms in $(0,1)$, and let
```math
 m_t=\sum_j w_j\lambda_j^t.
```
In population $j$, arrivals occur at rate $w_j(-\log\lambda_j)$ on the whole real line, and the independent lifetimes are exponential with rate $-\log\lambda_j$. Use measures supported away from zero so the total arrival rate is finite. The stationary population count has law $\operatorname{Poisson}(w_j)$. Over a time $t$ the survivors are obtained by independent thinning with probability $\lambda_j^t$, followed by addition of independent $\operatorname{Poisson}(w_j(1-\lambda_j^t))$ arrivals. This is reversible, since the joint counts at the ends consist of a common Poisson variable and two independent identically distributed remainders.

The transfer is a strongly continuous nonnegative self-adjoint contraction by reversibility, the semigroup property and approximation by finite cylinder functions. It gives reflection positivity since the past and future are conditionally independent given the present populations and have reflected conditional laws. The polynomials in $k$ generated as Taylor coefficients in $z$ by $e^{-w_j z}(1+z)^k$ have transfer eigenvalues $\lambda_j^{nt}$ for degree $n$, by the thinning formula. They are complete. Orthogonality to every derivative forces the entire generating function of that pairing to vanish by Poisson exponential moments and Cauchy–Schwarz. Expanding in $1+z$ then forces every coefficient of the paired sequence to vanish. Finite products are dense in the countable product law. Only the constant has zero energy.

Observe the total $Y_t=\sum_j Y_{j,t}$ alone. For any ordered sample $t_1,\ldots,t_k$, $0\le z_i\le1$, the complete joint law is specified by
```math
 \log\mathbb E\prod_i z_i^{Y_{t_i}}
 =\sum_{\varnothing\ne S\subset\{1,\ldots,k\}}
       m_{\max_{i\in S}t_i-\min_{i\in S}t_i}\prod_{i\in S}(z_i-1).
 \tag{29}
```
To see this, classify individuals by the set of times at which they are alive. The numbers of each nonempty type are independent Poisson variables by thinning. The mean count alive throughout any chosen list of times is $m_{\max-\min}$, since lifetimes cover intervals. Expanding the products of $1+(z_i-1)$ proves (29).

For any finite set of required nonnegative differences including zero, $t_0,\ldots,t_b$, take nodes $\lambda_j=\ell^{j+1}$, $0<\ell<1$, $0\le j\le b$. The matrix $(\lambda_j^{t_i})_{ij}$ is invertible by the Vandermonde determinant at the distinct points $\ell^{t_i}$. Start with any strictly positive weights. Add a tail of total weight $\alpha>0$ at $1-\eta2^{-n}$, $n\ge1$, with weights $\alpha 2^{-n}$ and $0<\eta<1-\ell$. Adjust the original weights by the unique linear solution leaving all prescribed moments fixed. The adjustments are $O(\alpha)$, so all weights stay positive for small enough $\alpha$. This constructs a gapped and a gapless model with identical joint count laws at the prescribed times. It also matches every statistic of any local processing of those counts, including conditional mutual information. When all integer differences up to $b$ are included this matches the entire observed window of that length.

The bounded event $F=1_{\{Y=0\}}$ has covariance
```math
 \operatorname{Cov}(F_0,F_t)=e^{-2m_0}(e^{m_t}-1).
```
In the tail model it is bounded below by $c\alpha/(1+t)$ from the terms with $2^n\ge2(1+t)$. Thus the gaplessness is visible to a bounded observable of the measured process. It cannot be removed by taking only the cyclic space of observed histories. For any putative $0<r<1$, at sufficiently late translated times the scalar three-time test fails on this observable. Indeed the vacuum-subtracted first differences are positive. If all late ratios were at most $r$, summing the geometric upper bound would force exponential decay. The ratios are nondecreasing by Cauchy–Schwarz for the positive measure of the first differences, so failure persists. The finite-horizon identity (29) does not include those arbitrarily long translations. This construction changes the dynamics and is a counterexample only to inference from those finite data.

## VI. The tunneling exponent of the Wilson transfer

We can sharpen (12) to a leading logarithmic equivalent and evaluate the action by a single integral. This section still takes the weak-coupling limit first at **fixed** $N$. The comparison with the continuum electric-flux calculation is useful for identifying the order of limits. See [van Baal and Koller, Annals of Physics 174 (1987), §7 and Appendix D](https://www.ilorentz.org/research/vanbaal/DECEASED/HOME/JOUR/APNY174_299.pdf). The argument below works with the unmodified Wilson transfer and does not assume a small-volume effective Lagrangian.

Let $\mathfrak t$ be a compact real Cartan algebra, with roots written as real linear forms so that the adjoint eigenvalues of $\exp X$ are $e^{\mathrm i\alpha(X)}$ and the unit eigenvalues on the Cartan. Define $c_{\rm ad}>0$ by
```math
 \sum_{\alpha}\alpha(X)^2=c_{\rm ad}|X|^2 .
```
This identity follows by invariance and simplicity, with both signs of each root counted. The coweight lattice consists of $\ell\in\mathfrak t$ with all $\alpha(\ell)$ integral. Its image under $\ell\mapsto\exp(2\pi\ell)$ is the center of the *given* group.

For $q\in\mathbb R^3$, put
```math
 \omega(q)=\gamma\!\left(4\sum_{i=1}^3\sin^2(q_i/2)\right),\qquad
 u_N(t)=\sum_{k\in(\mathbb Z/N)^3}
 \left[\omega\!\left(\frac{2\pi k+t e_1}{N}\right)
             -\omega\!\left(\frac{2\pi k}{N}\right)\right],
 \quad I_N=\int_0^{2\pi}\sqrt{N u_N(t)}\,dt .
```
For a nontrivial character $\chi=(\chi_1,\chi_2,\chi_3)$ of $C$, set
```math
 m_\chi=\min_{\substack{i,\ell\ \mathrm{coweight}\\
               \chi_i(\exp(2\pi\ell))\ne1}}\sum_\alpha|\alpha(\ell)|.
```
**Theorem VI.** In the notation of I.1,
```math
 \lim_{\beta\to\infty}-\frac1{\sqrt\beta}\log
       \left(1-\frac{\lambda^\chi_{0,\beta}}{\lambda^1_{0,\beta}}\right)
   =D_{\chi,N}=\sqrt{2/c_{\rm ad}}\ m_\chi I_N .
 \tag{30}
```
The full gap $a\Delta_{N,\beta}$ has exponent $\max_{\chi\ne1}D_{\chi,N}$ for nontrivial center, since the trivial-sector gap has only the power in (4). The correction replacing $1-x$ by $-\log x$ does not affect the exponent. Moreover
```math
 I_N=I_\infty(1+O(N^{-2})),\quad
 I_\infty=\int_0^{2\pi}\sqrt{
       \frac1{\pi^2}\sum_{m\in\mathbb Z^3\setminus\{0\}}
          \frac{1-\cos(m_1 t)}{|m|^4}}\ dt .
 \tag{31}
```
For $SU(n)$ in the defining representation $c_{\rm ad}=2n^2$ and $m_\chi=2(n-1)$ for every nontrivial character, since the generator of the cyclic center is detected in some direction and the minimal nonconstant root count is $2(n-1)$. Indeed the ordered eigenangles of a coweight differ by integers. At least $2(n-1)$ ordered distinct pairs differ if they are not all equal. The traceless coweight with $n-1$ entries $1/n$ and one entry $1/n-1$ realizes the minimum. For $SU(2)$, $\sqrt\beta=2/g_0$ in the usual Wilson convention, giving an action coefficient $2I_\infty$ in front of $1/g_0$ in this iterated limit.

### VI.1. The candidate action and an exact minimization

Use the configuration metric of I, the closed set $\mathcal F=\{\Phi=0\}$ of flat fields, and the central orbits $\mathcal O_z$ labeled by $z\in C$. Extend $E(U)=\tfrac12\operatorname{Tr}\gamma(D\Phi(U)^*D\Phi(U))$ continuously to all $M$ by the same expression with the induced matrix metric. It is gauge and seam invariant. On $\mathcal F$ put $V(U)=E(U)-E_*$. It is nonnegative and vanishes precisely on the central orbits. Consider lengths on flat paths $U$ given by
```math
 \int \sqrt{2V(U)}\,|\dot U|\,dt .
 \tag{32}
```
We use Lipschitz paths and the infimum over the actual orbits at both ends.

For a flat field, the three based holonomies commute. Their adjoint actions are simultaneously diagonalizable even when the triple does not lie in a common torus of the group. In each common eigenvector, with phases $\theta_i$, the contribution to $V$ is the sum in $u_N$ with $t e_1$ replaced by $\theta$. Indeed using a parallel frame on the covering lattice makes the shifts ordinary translations with the boundary phases of the holonomies, so a Fourier basis gives precisely these three momenta. This contribution is at least $u_N(\theta_i)$ for each $i$. To prove the inequality use
```math
 \gamma'(x)=x^{-1/2}(x+4)^{-1/2}.
```
Each factor is the Laplace transform of a positive density, by the ordinary gamma integral. Integrating from zero expresses $\gamma(x)$ as a positive integral of $1-e^{-t x}$. For one axis define $H_t(s)=\sum_{j=0}^{N-1}e^{-4t\sin^2((2\pi j+s)/(2N))}$. Then $0<H_t(s)\le H_t(0)$, by the power series in the twisted nearest-neighbor adjacency and the closed-walk bound from I.3, strict off $2\pi\mathbb Z$ when $t>0$. In the heat integral, the difference is $H_t(0)^3-\prod_i H_t(\theta_i)$, bounded below by $H_t(0)^2(H_t(0)-H_t(\theta_i))$. This proves the inequality, as well as positivity of $u_N$ away from $2\pi\mathbb Z$.

Fix an axis $i$. The $N^2$ parallel winding lines have mutually conjugate holonomies $g_b$ and use disjoint edges. For a path, $\sum_b|\dot g_b|^2\le N|\dot U|^2$ by bi-invariance and Cauchy–Schwarz. Consequently (32) bounds below the **average** over lines of
```math
 \int \sqrt{2N\, V_i(g_b)}\,|\dot g_b|\,dt ,
 \qquad
 V_i(\exp X)=\sum_\alpha u_N(\alpha(X)).
 \tag{33}
```
This uses the one-axis bound just proved and $\sum_b|\dot g_b|\le N^{3/2}|\dot U|$. It retains the normalization of the spatial metric.

A path in $G$ can be replaced, up to conjugation and with no increase of speed, by a path in a fixed maximal torus. Here are details for the path assertion. The metric on conjugacy classes induced by distance between the two compact orbits is the torus metric modulo the Weyl group. A shortest joining geodesic is normal to the first orbit, so its initial Lie tangent commutes with the initial element. After putting the latter in the torus one can conjugate the tangent into its Lie algebra within the identity component of the centralizer. This component contains the chosen torus as a maximal torus. The geodesic lies in the torus, and conjugacy inside it is precisely Weyl equivalence. For a Lipschitz path in this finite metric quotient, choose successively closest lifts at a uniform time partition and interpolate in the torus by shortest arcs. These paths have bounded Lipschitz constants and a uniformly converging subsequence. The limit lifts the given path. On every interval its length is bounded by the original group-path length, by the same assertion for partition arcs and lower semicontinuity. Thus its speed is bounded almost everywhere. A torus path starting at identity lifts to $X\in\mathfrak t$ starting at zero, and if its endpoint is central it ends at $2\pi\ell$ for some coweight.

Apply Cauchy–Schwarz in the root list to (33). This gives
```math
 \int \sqrt{2N\, V_i(\exp X)}\,|\dot X|\,dt
 \ \ge\ \sqrt{2/c_{\rm ad}}\sum_\alpha
       \int\sqrt{N u_N(\alpha(X))}\,|\alpha(\dot X)|\,dt
 \ \ge\ \sqrt{2/c_{\rm ad}}\ I_N\sum_\alpha|\alpha(\ell)|.
 \tag{34}
```
The last inequality integrates a nonnegative periodic function over each winding. Every coweight can be reduced to one with all root values in $\{0,\pm1\}$ without changing its central image or increasing the final sum. If $\alpha(\ell)\ge2$, subtract the coroot $\alpha^\vee$. This leaves the central image fixed, since coroots exponentiate to one with the $2\pi$ factor. The new point lies strictly inside the segment from $\ell$ to its reflection in $\alpha$. Its norm strictly decreases, and the Weyl-invariant convex sum in (34) cannot increase. Negative values are handled by reversing the root. Discreteness terminates the procedure.

For a minimizing reduced coweight, equality in (34) holds on the straight path $X=2\pi t\ell$, $0\le t\le1$, since all nonzero root magnitudes agree. Set every link parallel to the chosen axis equal to $\exp(X/N)$, with the other links trivial. The field stays flat, the holonomies have just this one varying coordinate, and $|\dot U|=\sqrt N|\dot X|$. Thus the least length (32) from $\mathcal O_1$ to any $\mathcal O_z$ with $\chi(z)\ne1$ is exactly $D_{\chi,N}$. For the lower bound one picks an axis in which the endpoint is detected. For the upper bound the minimizing one-axis path suffices.

### VI.2. Exponential upper bound for the splitting

Write $b=\beta^{-1/2}$ in this section, so a convolution step has width $b$ and the localization radius in I.2 is $b^{2/3}$. The following argument gives the upper bound on $1-\lambda^\chi_0/\lambda^1_0$ without an unknown exponential prefactor in the path length.

For $A\ge1$ introduce the ambient length density
```math
 w_A(U)=\sqrt{2(E(U)-E_*)_+}+A\operatorname{dist}(U,\mathcal F)
```
and the corresponding path distance $d_A$, which may vanish within an orbit. It is bounded above by a constant times ambient distance for each fixed $A$. Set $\rho_A(U)=d_A(U,\mathcal M)$, and $D_A=\min_{\chi(z)\ne1}d_A(\mathcal O_1,\mathcal O_z)$. Then $D_A$ increases to $D_{\chi,N}$.

For the last assertion the upper bound follows from flat paths. For the lower bound fix disjoint closed tubes of small radius $r$ about the central orbits. In near-minimizing paths retain the segments between different tubes, erasing loops of the finite sequence of tube visits and discarding excursions back to the same tube. At most $|C|-1$ segments are needed. There are finitely many changes of tube for fixed $r$ and bounded cost, because the density outside all tubes has a positive lower bound already at $A=1$. Each retained segment has bounded ordinary length there, uniformly in $A$. Parametrize with constant speed and extract limits as $A\to\infty$. These are flat paths since $\int\operatorname{dist}(U,\mathcal F)|dU|\to0$. More explicitly each retained segment has length bounded below by the tube separation, so the last integral also controls the time integral of the distance in this parametrization. Weighted length with the fixed continuous density $w_1$ is lower semicontinuous under this convergence, by partitions into short arcs and lower bounds on each arc's density.

The endpoints of the limiting segments lie within $r$ of the specified orbits and may be joined to them by flat paths of length $O_N(r)$. After a gauge change and a central seam multiplication the endpoint is near the identity links. Its commuting wrapping holonomies have commuting small logarithms. This follows by applying the local logarithm to the conjugation identity and using invertibility of $(e^{\operatorname{ad} X}-1)/\operatorname{ad} X$ for small $X$. Gauge fixing along a finite tree gives a path of length $O_N(r)$ to the corresponding commuting seam configuration, then contracting the logarithms stays flat. Within the orbit one can move at zero weighted length. Let $r\downarrow0$. The limiting cost is at least the flat infimum, as claimed.

For fixed $A$ and any $\eta>0$, the normalized ground state $\phi$ satisfies
```math
 \|1_{\{\rho_A\ge s\}}\phi\|_2\le C_{A,\eta}
            \exp(-(s-\eta)/b)
 \tag{35}
```
for all small $b$, uniformly in $s$. To see this, take a small tube around $\mathcal M$ where $\rho_A<\eta/4$. Approximate a slightly reduced multiple of $\rho_A$ by a smooth $F$ with $\|F-\rho_A\|_\infty<\eta/4$ and
```math
 |\nabla F|^2/2 < E-E_*
```
strictly on the compact flat set outside the tube. Indeed the slope of $\rho_A$ in short coordinate balls is at most the local supremum of $w_A$ with a metric error tending to zero. Mollification in finitely many sufficiently small charts and a smooth partition of unity give a gradient bound $w_A+o(1)$ for smooth approximants. Derivatives of the partition multiply the uniform approximation errors. The small fixed reduction gives strictness since $w_A$ is positive there.

The compression of $e^{F/b}K_\beta e^{-F/b}$ to the exterior has norm below $\lambda_*$ by a fixed amount for sufficiently small $b$. Use the two-function version of I.2, putting the same cutoff on both arguments of the bilinear form. The weighted kernel has bounded moments of orders zero and two, of sizes $O(1)$ and $O(b^2)$, by the Gaussian bound with an additional factor $e^{C d(U,V)/b}$. The partition error tends to zero. On balls of radius $b^{2/3}$ the linearization of $F$ costs $O(b^{1/3})$ in the exponent. For a sequence tending to a flat point $U$, the linearized kernel of I.3 has the extra tilt by the gradient $p=\nabla F$. A Gaussian of variance $b^2(1+o(1))$ tilted by $e^{p\cdot(u-v)/b}$ is a translated Gaussian times $e^{(1+o(1))|p|^2/2}$. Translation cannot raise the norm between identical multiplication factors $M_0$. In fact if $G$ is Gaussian convolution and $\tau$ translation, then $M_0G\tau M_0=(M_0G^{1/2})\tau(G^{1/2}M_0)$ has norm at most $\|M_0 G M_0\|$. Thus the limiting local upper bound is $e^{-E(U)+|\nabla F(U)|^2/2}<\lambda_*$. Nonflat limiting centers give zero. Compactness and the bilinear localization give the strict exterior norm bound. The weighted eigenvalue equation as in I.7 now bounds $\|e^{F/b}\phi\|_2$ by a constant times $e^{\sup_{\rm tube} F/b}$, giving (35).

For $0<\delta<D_A/2$ put $\zeta(U)=\chi(z)$ on the regions $d_A(U,\mathcal O_z)<D_A/2-\delta$ and zero elsewhere. Intersections have identical phases by the triangle inequality and seam symmetry. Choose the character or its conjugate according to the action convention. This is gauge invariant and character equivariant. By (35), $\|\zeta\phi\|\to1$. Its normalized transfer deficit is the ground-state difference form with $|\zeta(U)-\zeta(V)|^2$. Pairs at fixed positive distance have a superexponentially small kernel as $b\downarrow0$. For sufficiently close pairs with different values, both points have $\rho_A\ge D_A/2-2\delta$, by the Lipschitz bound on distance functions. Estimate both tails by (35) and the operator norm. Sending $\eta,\delta$ to zero and $A$ to infinity gives the lower bound $D_{\chi,N}$ for the limit inferior in (30).

### VI.3. Exponential lower bound for the splitting

We prove a lower estimate on the kernel of a long transfer power by integrating along a tube of configurations about a prescribed smooth flat path $U(t)$, $0\le t\le T$. Piecewise smooth paths with finitely many corners also suffice. For $L=\lceil T/b\rceil$ the estimate is
```math
 \liminf_{b\downarrow0} b\log
     \frac{K_\beta^L(X,Y)}{(\lambda_0^1)^L}
 \ \ge\ -\int_0^T\left(\tfrac12|\dot U|^2+V(U)\right)\,dt .
 \tag{36}
```
It holds uniformly for endpoints within $R_0 b^{2/3}$ of the endpoints of the path, with fixed $R_0$. The estimate can also be used for families of such paths with common bounds on their speeds, accelerations on smooth pieces and number of pieces.

Here are the details. Use a parallel orthonormal frame along $U$, set $U_j=U(jT/L)$, and integrate at the interior times over $X_j=\operatorname{Exp}_{U_j}(b\xi_j)$, $|\xi_j|\le R$, with fixed $R$. Let $m=\dim M$ and $B_j=D\Phi(U_j)$ in these frames. Apart from the first and last steps the kernel times one volume element equals, uniformly on these balls,
```math
 (1+O_R(b))(2\pi)^{-m/2}
 e^{-|\xi_{j+1}-\xi_j+v_j|^2/2}
 e^{-(|B_j\xi_j|^2+|B_{j+1}\xi_{j+1}|^2)/4}
 \,d\xi_{j+1},
```
where $v_j=b^{-1}\operatorname{Exp}_{U_j}^{-1}U_{j+1}$. This follows by the smooth embedding, the volume expansion, and $\Phi(U_j)=0$. The first and last steps with the indicated endpoints cost at most $O_R(b^{-2/3})$ in the negative logarithm and at most powers of $b$ in the prefactor, negligible on multiplying by $b$. The velocity cross terms sum to a bounded quantity by summation by parts, since the $v_j$ have bounded total variation. Also $b\sum_j|v_j|^2\to\int|\dot U|^2$.

For fixed $B$, the untilted Gaussian kernel on the radius $R$ ball with the two quadratic factors has positive maximal eigenvalue $l_R(B)$. On the compact family under consideration,
```math
 l_R(B)\uparrow e^{-\frac12\operatorname{Tr}\gamma(B^*B)}
```
uniformly as $R\to\infty$. The pointwise assertion follows from (5), using compact approximants to the Gaussian eigenfunction in positive directions and broader functions in null directions. The compressed norms are continuous by kernel continuity on each ball, and monotone convergence to the continuous limit on a compact family is uniform. This includes changes of rank of $B$.

Partition the time interval into finitely many pieces of diameter at most $\rho$ and freeze $B_j$ on each piece at a common value. At fixed $R$, uniform continuity makes the cost in the logarithm at most $L\,o_R(1)$ as $\rho\downarrow0$. The integral of the frozen products is bounded below by the product of the corresponding powers of $l_R$ times a positive constant per piece. For instance each radius-$R$ kernel is bounded below and above by common positive constants. The normalized positive first eigenfunctions, scaled to maximum one, have a common positive minimum by their eigenvalue equations. Starting the integration at the function one, compare to each first eigenfunction and then to a fixed positive multiple of one at the end of the piece. This avoids a spectral gap assumption for the frozen kernels. Take $b\downarrow0$, then $\rho\downarrow0$, then $R\to\infty$. Finally $\log\lambda_0^1\to-E_*$ by I. This proves (36).

Use the straight toral path attaining (34). Parametrize by speed $\sqrt{2V+\delta}$ in arclength. Its action in (36) tends to (32) as $\delta\downarrow0$, by integrating $(2V+\delta/2)/\sqrt{2V+\delta}$ against arclength. Smooth positive speed approximants give the same infimum. Motion along the central gauge orbits costs arbitrarily little in (36) by taking sufficiently long fixed travel times. Such paths between arbitrary points of a given orbit can be chosen with uniformly bounded derivatives by using bounded logarithms in the compact based gauge group. Thus for each $\eta>0$ a common $L=O_\eta(b^{-1})$ suffices in (36) for all pairs of points in the tubes of radius $R_0 b^{2/3}$ about the identity orbit and the selected orbit $\mathcal O_z$, at total cost at most $D_{\chi,N}+\eta$.

As in (13), $\|\phi\|_\infty$ grows at most polynomially in $1/b$. On these two tubes the normalized kernel is consequently bounded below by $e^{-(D_{\chi,N}+2\eta)/b}\phi(X)\phi(Y)$ for small $b$. Let $f$ be a normalized top eigenvector in character $\chi$. By (3), (9) and seam symmetry, the squared masses $a_\phi,a_f$ in *each* tube are at least $3/(4|C|)$ when $R_0$ is large. If $p$ is the restricted inner product in the first tube, in the second it is $\chi(z)p$ up to the character convention. The ground-state difference form on the rectangle of these tubes therefore gives
```math
 1-(\lambda^\chi_0/\lambda^1_0)^L
 \ge e^{-(D_{\chi,N}+2\eta)/b}
       \big(a_\phi a_f-\operatorname{Re}\chi(z)|p|^2\big).
```
The parenthesis is at least $a_\phi a_f\min(1,1-\operatorname{Re}\chi(z))>0$. Divide by $L$ and send $\eta$ to zero. This is the required upper bound on the limit superior in (30).

### VI.4. Evaluating the limit in the action

The Fourier coefficients of $\omega$, normalized by $(2\pi)^{-3}$, satisfy
```math
 \widehat\omega(m)=-\frac1{\pi^2 |m|^4}+O(|m|^{-6})
 \qquad(m\ne0).
```
Indeed $\omega(q)=|q|+O(|q|^3)$ near zero with derivative bounds $O_j(|q|^{3-j})$ for the remainder, by expansion on a rescaled annulus. For the leading term with a smooth cutoff equal to one near zero, distributional bi-Laplacian gives $-8\pi\delta_0$ plus a smooth term. For the remainder a smooth dyadic partition gives bounds $C r^6\min(1,(r|m|)^{-7})$ on a shell of radius $r$, by seven integrations by parts. Summing proves the stated error. The series converges absolutely, so averaging over the $N^3$ momenta gives
```math
 N u_N(t)=N^4\sum_{m\ne0}-\widehat\omega(Nm)(1-\cos(m_1t)).
```
The remainder in each coefficient is $O(N^{-2}|m|^{-6})$, at most $O(N^{-2})$ times the positive leading coefficient. All factors $1-\cos(m_1t)$ are nonnegative. This proves the relative estimate (31) also at the zeros.

The limiting number in (31) does not authorize an interchange of the two limits in (30). In (36) the radius-$R$ norm approximation, finite-dimensional Gaussian estimates, localization errors, and endpoint bounds depend on $N$. The order $\beta\to\infty$ first is essential to the argument.


### VI.5. Numerical consistency test

The finite-sum evaluation of $I_N$ in [the script](../checks/information.py) gives approximately $6.45785,\ 6.27104,\ 6.24075,\ 6.23404$ for $N=4,8,16,32$, respectively. A separate quadrature for (31) gives $2I_\infty\approx12.463724555$. This agrees at the precision printed in [van Baal and Koller, p. 332](https://www.ilorentz.org/research/vanbaal/DECEASED/HOME/JOUR/APNY174_299.pdf#page=34). It checks conventions and the numerical evaluation. It supplies no uniform bound for a joint limit.

For reproducibility, the second quadrature uses the transverse two-dimensional Poisson summation formula. For $n>0$,
```math
 \sum_{l\in\mathbb Z^2}(n^2+|l|^2)^{-2}=\frac{\pi}{n^2}+\Delta_n,\qquad
 \Delta_n=\frac{\pi}{n^2}\sum_{l\ne0}\int_0^\infty
                 e^{-u-\pi^2 n^2 |l|^2/u}\,du.
```
Insert $(n^2+|l|^2)^{-2}=\int_0^\infty t e^{-t(n^2+|l|^2)}\,dt$ and apply Poisson summation to the two Gaussian coordinates. The leading terms give $t-t^2/(2\pi)$ under the square root in (31), by the Fourier series of the quadratic on $[0,2\pi]$. The correction there is $(2/\pi^2)\sum_{n\ge1}\Delta_n(1-\cos(nt))$. The script compares two truncations and uses $t=\pi(1-\cos x)$ to smooth the integral endpoints. All reported decimals here are floating-point tests.

## Reproduction and independent challenges

Run `python3 -B checks/information.py` from the directory containing this report's parent folder. The check needs only the Python standard library. It tests the following distinct failure modes.

1. On the $4^3$ spatial lattice, compute Wilson spatial action on a noncommuting constant $SU(2)$ mode with a transverse perturbation. Verify the symmetric quartic coefficient, twisted oscillator ordering and the scalar Gaussian factor (5).
2. Bound the constants in II by rational Taylor enclosures and test the temporal-only $SU(2)$ square eigenvalue against (17). For that auxiliary action, independent central convolution gives eigenvalue $(I_2(\beta)/I_1(\beta))^4$ by multiplying the four fundamental coefficients. In the class angle the weight is $e^{\beta\cos t}\sin^2t\,dt$, so the single coefficient is the normalized mean of $\cos t$. Expanding the exponential or integrating by parts gives the displayed Bessel ratio. Separately enumerate a finite $\mathbb Z/2$ Wilson example and test cancellation after deleting leaves for all 2,048 activation masks. This finite-group example tests the combinatorics.
3. In the simplex use rational unit quaternions reduced modulo 65,537 and compare the ranks before and after a cut. A nonzero minor modulo this prime witnesses a nonzero rational minor. The first four tested cuts have projected rank sums $261,265,270,270$ against full rank 255 for both the nonlinear $SU(2)$ field and the independently framed linear curl. The universal argument is (19)–(23).
4. Check the pivot calculation for all links at sides $4,6,9$. Match all nonempty coefficients of (29) exactly for the integer times from 0 to 6 and for $0,2,9,12$. Verify an extra moment differs.
5. Compare the two evaluations in VI.5, which use different summation methods.

The sharp challenges are to derive (9) without constants that deteriorate with the number of oscillators, to control the discarded variables of a physical blocking while retaining the local cancellation of II, and to defeat (29) using specified Wilson dynamics at all time separations. A statement using the finite-volume limit in (30) with $N$ made a function of $\beta$ would require a new estimate.

## What a physical argument would still have to supply

Part I controls all low eigenvectors at each fixed spatial lattice in a coupling limit, including the electric sectors and the complement of the retained oscillator state. To use it at a physical matching scale one needs estimates stable as the spatial circumference in lattice units grows, with the running coupling correctly identified. The compactness step in I.3 and the normal slice in I.4 are explicit points of nonuniformity. Part II uses an actual local cancellation and a path bound at arbitrarily long times, but the bound fails at weak bare coupling. Part III rules out replacing that step by an unqualified assertion that full resolution positive replica exchanges become sparse on physical scales. Part IV controls rare large plaquette action even at weak coupling. It leaves the transmission of typical fields undetermined. Part V tests finite observations against slow modes without assuming the desired spectral exclusion. None of these results constructs the infinite-volume continuum theory, identifies the full field algebra or proves a positive lower bound for its spectrum.

