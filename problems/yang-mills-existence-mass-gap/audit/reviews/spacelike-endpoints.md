# Independent check of the spacelike-transfer theorem

20 December 2026. Review packet
**f6c5b92bf572b8821a69e9dc7805802892ffc4d3c513f53d019f34ba2172df42**.

## Verdict and a sharper statement

The conclusion $m\ge a$ follows under the stated physical hypotheses. The analytic proof requires care with the signed jump, the reconstruction of a *measure* from a distributional jump, and the tensor polarization at null mass. I found no need to assume a positive measure for the whole commutator, or analyticity of matrix elements in the external state. The argument below gives a stronger test using one prescribed spacelike length. It proves a conditional spectral statement. A uniform Wilson estimate and construction of the continuum system remain separate tasks.

Write $g=\operatorname{diag}(1,-1,-1,-1)$ and $J=T_{01}$. Define the closed joint block support $\mathcal S_J$ by excluding every open rectangle $U\times V$ of locally bounded momenta with $E(U)J(0)E(V)=0$. At a support point every product neighborhood gives a nonzero compression. No pointwise kernel or spectral atom is required.

**One-shell version.** Fix $L>0$. If $\mathcal S_J$ has no pair
\[
 p^0<a,\qquad (q-p)^2=-L^2 ,
\]
then $m\ge a$. The converse follows from the spectrum condition and vacuum simplicity. In particular any open neighborhood of this shell in transfer space suffices. Its thickness may shrink at infinity. The hypothesis concerns absence from the closed support. Merely setting a multiplier zero on a codimension-one surface says nothing comparable.

**Directional version.** For every $e>m$, $L>0$, $\delta>0$ and every prescribed pair of orthogonal spatial unit vectors $v,n$, the block support contains some pair
\[
 p=(e,r v),\qquad q=p+(t,\sqrt{t^2+L^2}\,n),\qquad
 r,t>0,\qquad m^2\le p^2<m^2+\delta .
\]
Consequently, given $0\le c<a$, it suffices to exclude from the support the lower endpoints $p^0\in(c,a)$ with transfers on the single curve
\[
 q-p=(t,\sqrt{t^2+L^2}\,n),\qquad t>L^2/(2a).
\]
In fact if $m<a$ choose $\max(c,m)<e<a$ and $\delta<L^2(1-e/a)$. The formula for $t$ below then gives the strict lower bound. In particular a multiplier test on open patches around this curve needs only positive transfer energies bounded away from zero. The curve is unbounded. The argument gives no uniform upper bound on $q$ as $\delta$ tends to zero. The transfer form evaluated on open neighborhoods can be heat buffered, since the heat factors are invertible on bounded cuts.

**Proof of the directional reduction from the one-shell result.** The nonvacuum spectrum satisfies $p^2\ge m^2$ by Lorentz invariance. Indeed the infimum of the time component on any nonzero future orbit is its mass. Take
\[
 m<b<e,\qquad b^2<m^2+\min(\delta,L^2).
\]
There is a supported pair with $p^0<b$ and $(q-p)^2=-L^2$. Neither endpoint is zero. Put $M^2=p^2$, $N^2=q^2$. Then $r=\sqrt{e^2-M^2}>0$ and
\[
 t=(N^2-M^2+L^2)/(2e)>0 .
\]
The displayed target pair has the same three Gram invariants. A proper orthochronous Lorentz transformation carries one ordered pair to the other. To see this, go to the rest frame of the timelike sum and rotate the opposite spatial momenta. This works also for null endpoints. On the spacelike locus the support of $J$ equals the support of the full stress tensor by the next paragraph. Thus covariance gives the claimed pair. The bound on $b^2$ matters for the sign of $t$. Where a large minimum transfer energy $D$ is wanted, $L^2\le4p^0q^0$ permits the independent choice $L>2\sqrt{a(a+D)}$.

## Stress components and words

If a bounded spacelike pair lies off $\mathcal S_J$, shrink its two neighborhoods so that their images under a nonempty open set of Lorentz transformations still give zero $J$ blocks. Tensor covariance gives an analytic linear combination of the original bounded blocks vanishing on that open set. Scalar testing and connectedness extend the equality to the group. Rotations give all $T_{0j}$ and infinitesimal boosts give $T_{ij}=-\delta_{ij}T_{00}$. Thus the block is $g_{\mu\nu}B$. Conservation on bounded cuts implies $P^\mu_U B=B P^\mu_V$ for every coordinate. Choose a coordinate with disjoint ranges after another shrinking. Continuous functional calculus in that coordinate forces $B=0$. Conservation on these cuts follows by smearing the distributional law, using energy-smooth words dense in all energy seminorms, and taking approximate deltas with bounded momenta. Disjoint compact products are handled by a finite rectangle cover and a partition of each factor by membership in the covering rectangles.

Fix $\psi$ of energy at most $b<a$. Put
\[
 d_{\mu\nu}(x)=\langle\psi,[T_{\mu\nu}(x),A]\Omega\rangle,
 \qquad d(x)=\int e^{ik\cdot x}\,h(dk)
\]
where measure notation is initially symbolic. First take $A$ to be a point stress component at zero. For a Schwartz smear of $T$, its $i,j$ unit-energy block has norm bounded by
\[
 C_N(\|f\|_1+\|\partial_t^N f\|_1)(1+i+j)^p(1+|i-j|)^{-N}.
\]
This is the estimate in ordered-fields, lines 397–433 of the snapshot. On separated bands it follows by inverting the time commutator and integrating by parts. Each term of $d(f)$ uses one exterior energy in a fixed finite range and an intermediate band. The other factor grows only polynomially in that band. Thus summation converges continuously in Schwartz seminorms, uniformly for a compact approximate identity for $A$ with bounded $L^1$ norm. On each fixed rectangle remove this identity by norm continuity of translations. These limits define the commutator without multiplying point distributions. Locality passes to the limit, giving $|\mathbf x|\le |x^0|$ on its support. The derivative law passes too, giving $k^\mu h_{\mu\nu}=0$. No chronological product is differentiated.

For a compact smeared product word $A$ the same formula uses $A\Omega,A^*\psi$ in the smooth-energy domain $\bigcap_j\operatorname{Dom}(1+H)^j$. The graph estimate and density in ordered-fields, lines 420–548, give this statement, the correct word products and their adjoints. The vectors $\psi$ themselves need no approximation by energy-truncated polynomial words inside products. The given word identities extend to the domain by continuity, or one can pair their vacuum-vector versions directly with $\psi$. The support now satisfies $|\mathbf x|\le|x^0|+D$ for a finite $D$ depending on the test supports.

In the first commutator term the transfer is $k=p-q$ with $p$ in the support of $\psi$ and $q$ future pointing. On a compact transfer test the possible $q$ lie in a bounded set by the cone condition. Finite spectral step approximations of both translation groups on bounded cuts justify this support statement. In particular one can first discard all energy bands beyond the test range. On the remaining compact product discard each zero rectangle, and use a partition subordinate to that cover and to the open complement of the transfer test's preimage. This proves vanishing without a joint complex measure on pairs of spectral variables. Under the one-shell hypothesis the compact fibers above each $k^2=-L^2$ are covered by zero rectangles. The same cover works in a neighborhood of that $k$, by compactness and a slightly larger energy cutoff. The second term has future support. Hence $h$ vanishes near every point of the shell. On $k^0>b$ only the second term remains. There it is a locally finite complex measure, a pairing against the joint spectral measure of the vacuum stress cut vector. For the point $A$ use its bounded compression to that cut in forming the other vector. Cauchy–Schwarz for spectral projections gives finite variation on each compact patch.

On a punctured positive null patch this second-term tensor is proportional to $k^\flat k^{\flat T}$ as a measure. For a rigorous passage from the vacuum Gram matrix, test its orthogonal complement with compact coefficient functions annihilating $k^\flat k^{\flat T}$. The squared norm of the corresponding vector integral is zero by the vacuum disintegration in ordered-fields, lines 1307–1319 and 1451–1468. Pair with the other cut vector. Smooth coefficient tests on the patch suffice. This transfers the polarization to a complex cross measure without assuming it positive.

## Splitting and continuation from one spacelike shell

Choose a splitting $d=d_- - d_+$ with supports in translates of the past and future cones. For the thickened cone multiply by a smooth time partition with transition in $[-1,1]$ and increase the translation by a constant. For the exact cone a split with vertex zero is needed. Off zero use a smooth degree-zero angular separator of the two cones. On Schwartz tests subtract the Taylor polynomial at zero through order $N$ times a fixed cutoff equal to one near zero before multiplying by the separator. If the tempered seminorm estimate for $d$ uses derivatives up to order $N$, the product and its derivatives of order at most $N$ vanish as $O(|x|^{N+1-j})$ at order $j$. Cutting out a ball of radius $\epsilon$ defines a Cauchy limit in the required seminorms, with error $O(\epsilon)$. This gives the past-supported piece. Defining the other by subtraction puts any residual point-supported terms into that piece.

With the indicated Fourier sign, the transform of $d_-$ is holomorphic in $\operatorname{Im} k\in V_+^\circ$ and the transform of $d_+$ in the opposite tube. Write $F$ for these two functions. Their boundary difference is $h$. For $k=p+iy$ let $\alpha=|y^0|-|\mathbf y|$. The estimate needed is
\[
 |F(k)|\le C(1+|k|+\alpha^{-1})^N \exp(D'|y|),
\]
with $D'=0$ for the exact split. Translate the supported cone to its vertex and test against $e^{-ik\cdot x}$ times a smooth cutoff equal to one near the cone and zero outside its $O((1+|y|)^{-1})$ neighborhood. Such cutoffs follow by convolution of a neighborhood indicator with a smaller mollifier. Derivatives cost powers of $1+|y|$. On this neighborhood the modulus is bounded by $C\exp(-c\alpha|x|)$ after translation. The finite Schwartz seminorm bound gives the estimate. Local fixed cutoffs justify holomorphic differentiation. A fixed-width cutoff and Schwartz testing give the distributional limits as $y\to0$ inside the tube by dominated seminorm bounds.

The [distributional edge-of-the-wedge theorem, Appendix A, Theorem A.3](https://arxiv.org/pdf/gr-qc/9511019#page=49) identifies the two germs near each real point of coincidence. For opposite tubes the convex hull of the profiles fills all imaginary directions. The germs on intersecting sufficiently small real-centered balls agree by uniqueness.

Fix $n\in S^2$ and put
\[
 G(\lambda,z)=F(i\lambda(\cosh z,\sinh z\,n)),\qquad z=x+iy.
\]
At real $\lambda=L$ this is entire in $z$ and $2\pi i$-periodic. The only seams have $\cos y=0$ and map to real spacelike points with invariant length $L$. The same holds for every normalized derivative $G_j=(\partial_\lambda^jG)(L,z)/j!$, since the germs are holomorphic near each seam point. There is no assumption of a common width of these neighborhoods.

For $\lambda=A+iB$ the imaginary part of the momentum is the real boost of rapidity $x$ applied to $(A\cos y,-B\sin y\,n)$. Off the seams the circle $|\lambda-L|=L|\cos y|/4$ and its interior stay in the original tube, with depth at least $L|\cos y|e^{-|x|}/2$. Cauchy's estimate yields
\[
 |G_j|\le \exp(C(1+|x|)+D''e^{|x|}) C_1^j |\cos y|^{-N-j},
\]
where $D''=0$ in the exact case. Apply disk submean to the subharmonic function $\log|G_j|$, with the zero function handled separately. The area average of $-\log|\cos(\operatorname{Im} z)|$ on every unit disk is uniformly bounded by periodicity and local integrability. The seams have zero area. Thus the last factor disappears at a cost of changing constants and replacing $C_1$ by another constant independent of $j,x,n$. The Taylor series in $\lambda-L$ consequently has a common positive radius at all rapidities. On a smaller disk it has the same growth class. For nearby real $\lambda$, off the seams it agrees with the tube function by one-variable continuation along the real $\lambda$ interval. We have obtained an open interval of entire periodic rapidity functions even from a single shell of coincidence germs.

For the original open-band hypothesis one can omit the derivative argument and use only $j=0$ with $\lambda$ in a closed subinterval of the given band.

## Two sheets and the compact-word extension

For $\operatorname{Re}\lambda>0$ and small complex spatial $u$, define the two rest germs
\[
 F_\pm(\lambda,u)=F(\pm i\sqrt{\lambda^2-u\cdot u},u),
 \quad P=(F_++F_-)/2,\quad
 Q=(F_+-F_-)/(2i\sqrt{\lambda^2-u\cdot u}).
\]
Choose the square root equal to $\lambda$ at $u=0$. These are holomorphic germs with Taylor coefficients holomorphic throughout the right half-plane. On any compact subset of that half-plane they have a common positive $u$-radius. For real $\lambda$ in the interval above, $z\mapsto i\pi-z$ fixes $w=i\lambda\sinh z$ and reverses $k^0=i\lambda\cosh z$. The even combination and the odd combination divided by $k^0$ give entire functions of $w$ restricting to $P(\lambda,wn)$ and $Q(\lambda,wn)$ at $w=0$. Indeed the two preimages modulo periodicity are interchanged by this involution. At a branch point the odd numerator vanishes to first or higher odd order and division removes the zero. The invariant germs then descend by an even Taylor series in the local branching coordinate.

For an exact cone the periodic function has at most polynomial growth in $e^z$ and $e^{-z}$. Laurent coefficient estimates give a finite Laurent polynomial with degree bounded independently of $\lambda$ in this interval and of $n$. Equivalently the two descended functions have polynomial growth in $w$, since $|e^{\pm z}|\le C(1+|w|)$ there and $|k^0|$ is comparable to $|w|$ at infinity. Hence they are polynomials of bounded degree. The homogeneous Taylor terms of the rest germs above that degree vanish on every real direction and consequently vanish identically. The identity theorem in $\lambda$ extends this conclusion to the whole half-plane.

For a thickened cone there is **no finite degree bound**. The following propagation argument replaces it. On each closed nontrivial subinterval of the real band and for any fixed sufficiently large $R$, the two entire functions of $w$ are uniformly bounded on $|w|=R$ over all real $n$. Choose $R$ larger than twice the maximum $\lambda$. The rapidity representatives then have uniformly bounded real part, and the denominator $k^0$ stays away from zero. Thus the degree-$j$ homogeneous Taylor terms on real unit directions satisfy $C_R R^{-j}$. Passing to all their monomial coefficients costs at most $C^j$. Indeed real symmetric multilinear polarization costs $j^j/j!\le e^j$ and the multinomial coefficient is at most $3^j$. As $R$ is arbitrary this proves decay faster than every geometric sequence on the interval.

Here is the propagation fact with its hypotheses. Let a finite family at each degree $j$ be holomorphic in a connected plane domain and bounded on each compact set by $C B^j$ uniformly over that family. If on a real subinterval the bound is $C_R R^{-j}$ for every $R>1$, it has the latter bound locally uniformly throughout the domain. Use a closed upper half-disk whose diameter is contained in the interval. On an interior disk the harmonic measure of the diameter is bounded below by some $\theta>0$. The two-constants estimate on the logarithms gives a bound of the form $C'_R R^{-\theta j}\max(1,B)^j$ there. The harmonic weight of the semicircle in a normalized half-disk is $2\arg((1+z)/(1-z))/\pi$. This also proves the stated estimate directly by the maximum principle. Once one disk has the faster decay, Hadamard three circles extends it to each larger concentric disk compactly inside the domain using the prior exponential bound at a still larger radius. Chains of overlapping disks and finite covers finish the proof. In the application the prior bound follows from the common local rest-germ radius. There are only polynomially many monomials of each degree. Therefore $P,Q$ extend to entire functions of the spatial variables, holomorphically in $\operatorname{Re}\lambda>0$.

In both cases
\[
 F(k)=P(\sqrt{-k^2},\mathbf k)+k^0 Q(\sqrt{-k^2},\mathbf k)
 \tag{1}
\]
on both tubes. The principal square root is single valued there. If $k=p+iy$ has timelike $y$ and $k^2$ is real, then $p\perp y$ and $k^2<0$. The two germs give (1) on open sets near the imaginary rest points in their respective tubes. Uniqueness extends it throughout each connected tube. In particular the two functions extend together across every real spacelike point even in the compact-word case. The continuation in (1) is holomorphic on the full domain $k^2\notin[0,\infty)$.

## Distributional jumps for the point commutator

Use $s=k^2$, $u=\mathbf k$, $E=\sqrt{s+|u|^2}$ on a real patch with $E>0$. Write $c_\alpha(s),d_\beta(s)$ for the analytic coefficient functions in (1), with argument $\lambda=\sqrt{-s}$. For a sheet sign $\sigma=\pm1$, approach via
\[
 k^0=\sigma\sqrt{s+|u|^2+i\epsilon}
 \quad\text{or}\quad
 k^0=\sigma\sqrt{s+|u|^2-i\epsilon}.
\]
The upper tube corresponds to the first approach for $\sigma=+1$ and the second for $\sigma=-1$.

To justify these curved limits for the whole tube functions, pair with a smooth compact test of $(s,u)$ in the chart before applying the supported distribution in $x$. The time phase derivative is $-i x^0\,\partial_s k^0$ with $\partial_s k^0=1/(2k^0)$ uniformly bounded away from zero on a slightly enlarged compact chart. Integrating by parts in $s$ gains arbitrary inverse powers of $|x^0|$ when $|x^0|\ge1$. Derivatives of the coefficients in that operation are uniformly bounded. On a fixed-width smooth neighborhood of the supporting cone the exponential has bounded modulus, and $|\mathbf x|\le|x^0|+C$. The same estimates apply after any fixed number of $x$ derivatives. Multiplying by a fixed cutoff equal to one near the support now gives uniform rapid decrease in all Schwartz seminorms with convergence by local smooth convergence and a stronger tail estimate. The limit is exactly the pullback of the scalar distribution under the chart diffeomorphism. For densities in the original $dk$ pairing one also includes $1/(2E)$.

Choose a high positive patch $|u|>b+1$, near $s=0$. The finite family $u^\alpha,|u|u^\beta$ is linearly independent there. A relation $A(u)+|u|B(u)=0$ gives $A^2=(u_1^2+u_2^2+u_3^2)B^2$ identically, impossible by parity of the multiplicity of an irreducible factor unless $A=B=0$. The quadratic has rank three and cannot be a product of two linear forms. Choose as many compact spatial tests as coefficients giving an invertible evaluation matrix, by approximating point masses at a spanning list of evaluation vectors. The matrix with $\sqrt{s+|u|^2}$ in place of $|u|$ is holomorphic and invertible in a small disk around $s=0$. The Jacobian can be inserted separately by testing.

Apply these tests first to each individual tube function at $s\pm i\epsilon$. Multiplying by the inverse matrix at **the same** complex argument shows that each coefficient has a distributional boundary value. Smooth convergence of the inverses on compact intervals and boundedness of converging distributions justify the products. Now take the difference. On the high positive patch this difference is a measure. The real inverse matrix consequently gives complex coefficient jump measures $\mu_\alpha,\nu_\beta$ in $s$, locally finite including zero. They vanish for $s<0$. This argument rules out derivatives of shell masses hidden by cancellations. In particular it does not invert a matrix of measure-valued coefficients prior to establishing its boundary limits.

Let $\tau$ be the sum of all componentwise variations of these finitely many measures, restricted to a smaller closed interval around zero. Their densities relative to $\tau$ are bounded by one. Denote the resulting tensor polynomials by $P_s,Q_s$. Returning to every chart in that interval off the vertex gives
\[
 h(dk)=\sum_{\sigma=\pm 1}
    \sigma\big[P_s(u)+\sigma E Q_s(u)\big]\,
       \frac{d^3u}{2E}\,\tau(ds),\qquad k=(\sigma E,u).
 \tag{2}
\]
The sum denotes a pushforward on the two sheets. The outside sign and the sign multiplying $Q_s$ have different origins. The former reverses the ordered jump, the latter evaluates the numerator. A single common normalization can be absorbed in the measures. The coefficient measures from one patch work everywhere by (1) and the chart limits. Countably many compact subcharts cover the region.

## Size at the vertex and the charge

Write $D_\sigma=P_s+\sigma E Q_s$. Conservation holds $\tau$-almost everywhere in $s$ for all $u$ on each sheet. Indeed use the measure identity, then continuity in $u$ and a countable exhaustion. For $s>0$, $D_{\sigma,0j}(s,0)=0$ at rest. Coefficient boundedness and the uniform Lipschitz constant one of $\sqrt{s+|u|^2}$ imply
\[
 |D_{\sigma,0j}(s,u)|\le C|u|
\]
for small $s,|u|$. If there is a mass-zero atom, the positive high-patch polarization proved above gives polynomial identities
\[
 (k^0)^2 D_{\mu\nu}=k^\flat_\mu k^\flat_\nu D_{00}
\]
on an open part of the null cone. Reduce each identity modulo $k^2$ to $A(u)+k^0 B(u)$. The same independence argument extends it to both sheets of the entire cone. Separate homogeneous degrees by radial scaling. A constant tensor with this polarization is zero. For a degree-one tensor on $k=(1,n)$, write $D_{00}=c+b\cdot n$. The identities for $D_{ii}$ require $(c+b\cdot n)n_i^2$ to be affine. Its even part forces $c=0$. Its odd part would be linear and vanish on the equator $n_i=0$, hence equal to $d_i n_i$. Dividing away from the equator and taking an equatorial limit gives $d_i=0$, hence $b=0$. All components then vanish on these rays. Thus the null $0j$ entry is $O(|u|^2)$.

For a Euclidean ball of radius $\rho$ the positive-mass contribution to total variation of (2) in the $0j$ entry is bounded by $C\rho^3\tau((0,\rho^2])$, since $|u|/E\le1$. The null contribution is bounded by $C\rho^4\tau(\{0\})$. Their sum is $o(\rho^3)$. In particular (2) defines a finite measure across the vertex locally for this entry. Subtract it after a compact smooth cutoff equal to one near zero. The remainder is supported at zero and has inverse transform a polynomial. The inverse transform of the cut original distribution is a Schwartz convolution of a causal distribution. It tends rapidly to zero at each fixed time along spatial infinity, by the distance from the supporting cone and the finite seminorm bound. The inverse transform of the cut measure tends to zero there by Riemann–Lebesgue, since multiplying by the time phase and projecting to $u$ gives an $L^1$ density by (2). Hence the polynomial tends to zero in every spatial direction for every time and vanishes. Using only time zero would miss polynomial factors of time.

The scaled charge test has transform bounded by $C_N R^3(1+R|k|)^{-N}$. Outside the cutoff all required Schwartz seminorms vanish faster than every inverse power of $R$. Inside, the ball of radius $1/R$ contributes $o(1)$. On annuli with radii $2^\ell/R$ use the ball estimate and dominated convergence in $\ell$, with majorant $C2^{(3-N)\ell}$ for $N>3$. Thus the integrated commutator tends to zero.

For the point stress $A$ first use the compact mollification at each fixed sufficiently large $R$. The same charge law holds for all these mollifiers once their supports lie in a fixed small ball. Its right-hand side paired with $\psi$ converges by boundedness of $P_j$ on the exterior cut and continuity of point blocks under translation. Therefore $P_j E_H([0,b])A(0)\Omega=0$ for each stress component and every $b<a$. The spatially invariant subspace is the vacuum line. A nonvacuum vector supported on the positive rest axis is orthogonal to each nontrivial boost of itself by disjointness of those rays, contradicting strong continuity. Alternatively rotate and boost the full family on smaller cuts. After centering, vacuum stress has no support at energies below $a$. Covariance of the full tensor eliminates every positive-energy orbit of invariant mass below $a$, including nonzero null orbits, because each contains a point of energy below $a$.

## Compact words and the final spectral conclusion

For every compact product word use the thickened-cone argument leading to (1). The first commutator term is absent at $k^0>b$. The second now vanishes on $k^0>b$, $k^2<a^2$ by the vacuum result, taking $b>0$. Together with all real spacelike points this is an open coincidence set containing nonzero positive null points. [Bros and Epstein, §2.4, Property C, pp. 13 and 16–18](https://arxiv.org/pdf/hep-th/0204118#page=13) applies directly to this pair of holomorphic functions. Its geometric hypothesis is holomorphy in both tubes and through that real set, with no growth condition or positivity of the commutator measure. The real continuation includes a neighborhood of zero. The discussion of the exceptional light ray and the isolated origin is on p. 18. Only one four-momentum varies, so ordinary Property C suffices.

There is also a direct check using (1) and the propagation fact above. At each large positive null momentum along a coordinate direction choose the corresponding nonzero light-front coordinate $z=k^0\pm k^j$. Write $z=\exp t$, let $w$ be the other two spatial components and put
\[
 k^0\mp k^j=(s+w\cdot w)e^{-t}.
\]
In these coordinates (1) is entire in $(t,w)$ whenever $s$ is off the positive real cut including its endpoint. Near the chosen positive null point there is also an open product neighborhood with $|s|<\epsilon$ where the original germs glue. They agree with (1) off the cut there by uniqueness on a small product using the connected slit disk. Expand the glued function in $(t,w)$ about the chosen center. The Taylor coefficients are holomorphic for $|s|<\epsilon$ with local exponential bounds in degree. On compact subsets of the slit disk they decay faster than every geometric sequence by the entire extension. Propagation from an interior disk gives the latter bounds locally uniformly on the full disk. Sum to obtain an entire function in $(t,w)$ for $|s|<\epsilon$. Periodicity under $t\mapsto t+2\pi i$ follows by uniqueness in $s$ and allows descent to $z\ne0$. Use all six choices of the coordinate and sign, with $\epsilon$ reduced to their minimum. The extensions agree on overlaps by density of the off-cut points and cover every nonzero momentum with $|k^2|<\epsilon$. Hartogs' isolated singularity theorem fills the origin. This verifies exactly the portion of Property C used here.

The transformed compact-word commutator consequently vanishes near zero. Its scaled charge tends to zero by the cutoff tail estimate, while the local translation law gives the fixed matrix element of $P_j A\Omega$ against $\psi$. Compact words are total and $P_j$ is bounded on each exterior cut, so $P_j E_H([0,b])=0$ for each $b<a$. The rest-axis argument again leaves just the vacuum. Hence $m\ge a$.

## Discriminating controls and limits

An instructive false weakening is to retain symmetry and conservation but discard null polarization. For a constant covector $c$ put
\[
 L_{\mu\nu}=k^\flat_\mu c_\nu+c_\mu k^\flat_\nu
                       -g_{\mu\nu}k^\alpha c_\alpha,\qquad
 h_{\mu\nu}=\operatorname{sgn}(k^0)L_{\mu\nu}\delta(k^2).
\]
This is conserved because contraction gives $k^2c_\nu$. It is causal on both sides by differentiation of the massless commutator. Take $c_1=1$ with other entries zero. Then the $01$ entry is $|k^0|\delta(k^2)$, whose time evolution after the sheet integration is $\cos(|u|t)$. With spatial Fourier measure $d^3u/(2\pi)^3$ the inverse transform is the wave kernel with initial value the spatial delta and zero initial time derivative. Testing on $c_R$ equal to one on the relevant ball gives one by finite propagation, and the normalized time test preserves one. This term has precisely order $\rho^3$ at the vertex. It violates the required vacuum polarization and is therefore a control on the analytic inference only.

The distributed numerical checks are run with **python3 -B spacelike_transfer_audit.py**. The original packet-file checks were local. The checks use Python's standard library. The recorded run gave the following results.

| Check | Result |
|---|---|
| $P,Q$ of degrees 3, 2 on a rational null cap | Full rank 30 of 30 |
| Restricting to one positive spatial ray | Rank 4 of 7 |
| Affine symmetric null tensors, 50 coefficients | Pure-polarization rank 50, conservation rank 46 |
| Scalar and linear residues | Correct sheet signs give 0 and 1, the wrong linear charge is 0 |
| Complex $\lambda$ disk tested through rapidities $\pm500$ | 672 cases passed, a constant radius fails near the seam |
| Prescribed orthogonal pair, including null endpoints | 54 exact invariant checks passed |

The rank lower bounds are certified by modular elimination over a checked prime. Explicit linear dependencies give the matching upper bounds. The rapidity numbers use floating-point light-front coordinates to avoid cancellation. The other algebraic checks use rational arithmetic. These checks distinguish common incorrect variants of the argument. The continuum conclusions rest on the proofs above.

The original review verification reported four exact files and no staleness. During the review the current thermal-edges source acquired changes outside the physical hypotheses. Comparing its current text to the exact packet output established that these affected the finite-period interpolation setup, the Wilson interpretation and acknowledgments. The first changed file digest observed was **507fd0aebc7c4ea03bba6b2339df7309a6a3f70432e46094e99362ac76bb1ab9**. The physical-hypotheses section in both copies has SHA-256 **b801220a2dff067f3cefe4ad6ae020086edeaf021fc520676e0e70ddab34e275**. The checker distinguishes whole-file matches and this section match. No change to a reviewed manuscript is part of this check.

For attribution, [Greenberg's 1962 single-hyperboloid result](https://inspirehep.net/literature/1110716) addresses vanishing or an infinite zero of a local Heisenberg field with a generalized-free-field conclusion. In the present proof the initial hypothesis concerns only blocks with one low-energy endpoint and the conclusion uses the translation-generating stress. This comparison supports citing that antecedent. It does not establish a priority claim.
