# Continuous limit and critical tail of the gauge lift

I verified Stack+ packet c3298443564f1882187a7153a40ce8642d1a5b247af37b38be66ad68160f54e8 for work/channel14/weak-lift.md, SHA-256 3ef3883d17e7d5c77659ebc5c1c405f0dd4d485cf6038ae50dd941ee0ae339fa. The continuum limit passes conditional on the stated graph lifting bound. I also checked how to retain the conical estimate, sharpen the regularity and obtain the opposite order of growth from Chern charge. These conclusions concern classical gauge choices. They do not control the physical Hamiltonian of a reconstructed quantum theory.

## Smooth data and discrete covariant compactness

Take a fixed smooth principal bundle over a unit flat four-torus and a fixed smooth connection. Use a faithful unitary representation and the associated matrix bundle with the left action. Its norm and the norm of its covariant derivative use the fixed invariant metric. Write $h=1/H$ and $P_{x\leftarrow y}$ for parallel transport. The link discrepancy of the chosen frames, up to an isometry, is
\[
    P_{x\leftarrow x+he_i}\sigma_{x+he_i}-\sigma_x .
\]
For every small square its holonomy in a smooth chart is identity plus the signed curvature term $h^2 F_{ij}$ and $O_A(h^3)$ uniformly. This follows by radial gauge at the center and first-order expansion of the radial connection there. In particular, the squared-defect sum is bounded by $C_G\int |F|^2+o(1)$ with the chart-dependent remainder tending to zero for this fixed connection. No uniform approximation in a varying family of connections is required.

Extend the discrete sections as constants transported radially from the lower vertex of each half-open cube. Extend the arrays of discrepancies divided by $h$ by the same isometries, writing $D_i^h$ for the resulting fields. For a smooth dual test $\varphi$ write $\varphi_x^h$ for the average over the cube based at $x$, transported to $x$. The exact pairing is
\[
 \int\langle D_i^h,\varphi\rangle=h^4\sum_x\left\langle\sigma_x,
       \frac{P_{x\leftarrow x-he_i}\varphi_{x-he_i}^h-\varphi_x^h}{h}\right\rangle .
\]
Taylor expansion in each chart gives $\varphi_x^h=\varphi(x)+(h/2)\sum_j\nabla_j\varphi(x)+O(h^2)$. Thus the quotient converges uniformly to $-\nabla_i\varphi(x)$, including the normalization and sign. On nested charts containing the relevant full cubes, ordinary forward differences are bounded by the covariant ones plus a finite chart constant. The multilinear interpolation on the smaller chart has ordinary $W^{1,2}$ norm bounded by the sum of the squared discrete differences times $h^4$ and a constant. Its $L^2$ difference from the transported step approximation is $O_A(h)$ by the same estimate for incident edges. Rellich, finitely many charts and the transition maps give an almost-everywhere and strong $L^2$ limit $\sigma$ with values in the original principal bundle. Testing the preceding identity identifies the weak $L^2$ derivative limit as $\nabla_A\sigma$. The use of moving orthonormal frames does not change the bound. Chart constants are used only to extract the subsequence.

A weak fourth-power budget $D$ for the difference arrays is equivalent up to universal factors to the family of bounds $\int_Z|D^h|\le (4/3)D^{1/4}|Z|^{3/4}$ for measurable $Z$. This follows by integrating $\min(|Z|,D t^{-4})$ and testing the converse on superlevel sets. Weak lower semicontinuity for $L^2$ convergence against bounded measurable vector tests retains the bound. This avoids identifying a weak-star limit in a nonreflexive space.

## Retention of the stronger pointwise estimate

In the proposed proof the polar-frame errors and the maximal function have a strong fourth budget. The number of bad-cell centers is at most $C(1+\int |F|^2)$ uniformly along the meshes. Set $D=1+\int |F|^2$. The additional term at a vertex, after physical rescaling, is bounded on its surrounding unit cell in lattice units by a constant times
\[
           \big(h+\operatorname{dist}(x,S_h)\big)^{-1}
\]
where $S_h$ denotes the physical positions of projected centers. After taking a subsequence, the cardinalities are constant and the points converge to a finite set $S$ with $\#S\le C D$. For no centers take zero as the singular term. Off $S$, on each compact set, the displayed functions converge uniformly to inverse distance. The nonnegative strong-budget envelopes have a weakly convergent subsequence in $L^4$. Test the pointwise derivative inequalities against bounded fields supported off $S$ and pass to the limit as above. This gives a nonnegative $g$ such that
\[
        |\nabla_A\sigma(x)|\le g(x)+C/\operatorname{dist}(x,S),\qquad
                    \int g^4+\#S\le C D .
\]
In particular the section is locally $W^{1,4}$ off a finite set and globally $W^{1,p}$ for $p<4$. The conical envelope is also sufficient for the integrability-radius estimate of [Yu Wang, Definition 1.1](https://arxiv.org/pdf/1808.01685#page=2). If $s_a$ is the fourth-power integrability radius there for $a=\sigma^*\nabla_A\sigma$, then
\[
    s_a^{-1}\le C(1+[M(g^4)]^{1/4}+1/\operatorname{dist}(\cdot,S)).
\]
Indeed all the radius-$r$ balls centered within $r$ belong to the concentric double ball. Use the maximal function bound on that ball for the first term and take $r$ a sufficiently small multiple of the distance to $S$ for the second. Maximal weak type $(1,1)$ and counting the volumes of balls around $S$ give the weak fourth budget $CD$.

The result extends to $W^{1,2}$ connections on a fixed smooth bundle. Approximate the difference from a smooth reference connection strongly by smooth adjoint one-forms in $W^{1,2}$. The convergence is strong in $L^4$, and the curvature converges strongly in $L^2$ by the algebraic curvature formula. Apply the smooth result to each approximant before taking the next subsequence. In fixed charts ordinary derivatives of the sections are bounded in $L^2$, and the product terms converge strongly in $L^2$ by boundedness of the sections and almost-everywhere convergence. The same limit of strong plus conical envelopes passes to this second limit. This uses a fixed smooth underlying bundle.

## A smooth section away from the finite set for smooth connections

For smooth $A$ one can preserve the conical estimate when smoothing the section off $S$. Take a smooth positive radius $\rho$ on the complement, bounded by a small constant times the distance to $S$, with $|\nabla\rho|\le1$. For example smooth a partition of unity subordinate to balls in the complement and sum the bumps with rapidly decreasing positive coefficients controlled by their distances to $S$ and first derivatives. One may further impose a uniform small upper bound on $\rho$, depending on this particular $g,A$. Let $b$ be a nonnegative smooth unit-mass bump supported in the unit ball. In the associated vector bundle set
\[
          q(x)=\int b(z)P_{x\leftarrow x+\rho(x)z}
                                  \sigma(x+\rho(x)z)\,dz .
\]
This is smooth off $S$ by the smooth integral kernel there. In the radial frame based at $x$ the connection coefficients on the ball are bounded by $C\rho(x)\|F_A\|_\infty$, by integration along radii. Poincaré and the bounded bump therefore show that the distance of $q(x)$ to the group fiber is at most
\[
 C\left[\left(\int_{B_{\rho(x)}(x)} |\nabla_A\sigma|^4\right)^{1/4}
                          +\rho(x)^2\|F_A\|_\infty\right].
\]
This is uniformly small for the stated choice of radius by absolute continuity of the $g^4$ integral and a sufficiently small ratio to the distance from $S$. Thus $q$ takes values in a uniform projection tube.

The transport variation identity gives
\[
      |\nabla_A q(x)|
       \le C\fint_{B_{\rho(x)}(x)}|\nabla_A\sigma|
                       + C\rho(x)\|F_A\|_\infty .
\]
Indeed the endpoint derivative is multiplied by $I+z\otimes d\rho$, of bounded norm, and the remaining curvature integral along the segment costs the path length times its bounded variation speed times the curvature bound. For weakly differentiable sections this computation follows first for smooth vector-bundle approximants on compact interiors, then by convolution. Impose $\rho\|F_A\|_\infty\le1$. Equivariant tubular projection commutes with parallel transport and has uniformly bounded derivative. The resulting smooth section has a derivative envelope of the above form, with strong term $C(1+Mg)$ controlled by maximal strong type $(4,4)$. It is still a global weak section since isolated points are removable for the distributional derivative of this bounded section, by direct integration against cutoffs at those points.

## Quantitative lower bound in the continuum

For a fixed smooth connection and a Sobolev section $\sigma$ with $f=|\nabla_A\sigma|\in L^{4,\infty}$, one has
\[
 \left|\int\operatorname{Tr} F_A\wedge F_A\right|
   \le C\limsup_{u\to\infty}u^4|\{f>u\}| .
\]
Here the trace uses the fixed unitary representation. To see this, cover the torus by a finite family of coordinate balls with slightly larger trivializing balls, using a fixed grid of smaller balls or refining at a common scale if necessary. Use local sections in unitary frames. For large $\lambda$, on $E_\lambda=\{M f\le\lambda\}$ the restricted values at Lebesgue points are $C\lambda$-Lipschitz in the smaller balls. This follows by telescoping dyadic ball averages, the usual $L^1$ Poincaré inequality and the chart estimate $|d\sigma|\le f+C_A$. For the few distances comparable to the chart radius, boundedness of the section suffices. Use $\lambda$ exceeding the chart and partition constants. Componentwise Lipschitz extension, truncation to a fixed bounded interval and partition of unity give a bounded matrix-bundle section $\tau$ agreeing on $E_\lambda$ with $|\nabla_A\tau|\le C\lambda$. One may use a bounded overlap cover so the last constant is uniform even as the connection and bundle vary. The trivialization and partition derivative constants disappear by taking the limit in $\lambda$ separately for each fixed configuration.

The ordinary globally defined matrix one-form $a=\tau^*\nabla_A\tau$ has weak derivative
\[
 da=(\nabla_A\tau)^*\wedge\nabla_A\tau+\tau^* F_A\tau .
\]
Here $\tau$ is allowed to leave the group outside $E_\lambda$. The integral of $\operatorname{Tr}(da+a\wedge a)^2$ (exterior multiplication) is zero by the Chern–Simons identity for smooth one-forms, then ordinary mollification of $a$ and $da$ on the torus in $L^4$ and $L^2$ respectively. On $E_\lambda$, $\tau$ is unitary and has the weak derivative of $\sigma$ almost everywhere by locality. There $da+a\wedge a=\tau^*F_A\tau$. Thus the absolute curvature integral is bounded by
\[
  C\lambda^4 |\{M f>\lambda\}|+C\int_{\{M f>\lambda\}}|F_A|^2 .
\]
The last term tends to zero. Apply maximal weak type $(1,1)$ to $f\mathbf 1_{\{f>\lambda/2\}}$ to obtain
\[
    \lambda^4|\{Mf>\lambda\}|
    \le C \lambda^3\int_{\{f>\lambda/2\}}f
    \le C\sup_{u\ge\lambda/2}u^4|\{f>u\}| ,
\]
using the layer-cake identity. This proves the claim without assuming the singular set finite.

For any compact simple group and faithful representation the embedded $\mathrm{SU}(2)$ in the clutching review yields a nonzero trace integral per clutched ball. Indeed one may use a radial cutoff times the Maurer–Cartan form of the map on the overlap, zero near the origin in the interior frame, and zero in the exterior frame with the corresponding transition convention. The Chern–Simons boundary term is a nonzero constant times the Cartan form integral because the trace inner product is nondegenerate on the embedded Lie algebra. Repeating on $k$ disjoint rescaled balls gives total trace charge proportional to $k$ and total curvature energy proportional to $k$ by four-dimensional scale invariance. The weak fourth-power upper order is therefore sharp.

## Scope of prior references and finite checks

[Petrache and Rivière, Theorem A](https://arxiv.org/pdf/1302.5659#page=4) give global ordinary weak $L^4$ control by a function of curvature energy for $\mathrm{SU}(2)$. [Wang, Definition 1.1 and Remark 1.2](https://arxiv.org/pdf/1808.01685#page=2) explains that the integrability-radius class and the ordinary weak space are distinct. His [main result](https://arxiv.org/abs/1808.01685) gives global Coulomb gauges for $\mathrm{SU}(2)$ with a bound depending on the manifold and the energy cap in the radius class. The calculation here does not impose Coulomb gauge. The controlled singular extension results of [Petrache and Van Schaftingen](https://arxiv.org/abs/1508.07813) and [Bulanyi and Van Schaftingen](https://arxiv.org/abs/2309.12874) concern prescribed traces of manifold-valued maps in a ball or related domains. Those hypotheses and outputs differ from choosing a section over a torus with a given connection. I found no global section theorem with the combined bounds and growth above in this scoped source check. This is no assertion of priority.

Run python3 -IB work/infrared-resume/lift_smooth_check.py at SHA-256 da094002c8d1f022ce9c1613ac5ee51555c7e0888487c8af1349a0990810fe7a. The script checked 3,774 distinct-scale center separations with the one-nearest-point sum estimate, and seven explicit periodic covariant summation-by-parts tests. Reversing the sign of the connection term fails the latter tests.
