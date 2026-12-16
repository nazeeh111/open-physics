# Small curvature on a simply connected base

I verified workspace-root Stack+ packet a515bfcac3a3bc9f3e8030109d3f15a6a5934555c3963d2c0d39aeb4139e451f against work/channel14/small-frame.md SHA-256 82370440af9444442914f598d9b9cb4fb7fce6837b87d554cbef000c595ec799. The small-energy reduction, transition normalization, variance concatenation and sharpness argument pass. I used the homogeneous descent and the continuous X-ray estimate from lift-general.md. The argument is deterministic and does not control typical quantum curvature.

## Local construction

For a segment from the variable endpoint $x$ to the integration vertex $z$ the covariant derivative of transport has only a curvature integral after cancellation of the endpoint connection. A fixed normalized interior bump in $z$ gives exact coisometry at every $x$ and has no derivative in $x$. The continuous ray estimate therefore gives a fourth-power integral bounded by $C\|F_A\|_2^4$, with no constant from differentiating an $x$-dependent weight. The finite-column approximation can be uniform in operator norm by compactness of the parameter cube, with covariant derivative bounded by the original Hilbert--Schmidt derivative after the fixed orthogonal truncation. Polar restoration has bounded derivative on this range. The second polar compression with a fixed number of Gaussian columns matters for a uniform quotient and tubular radius in the subsequent argument.

The reflected quotient on the doubled cube is Sobolev because the traces agree on shared faces. Its fourth-power derivative integral is bounded by the fixed number of copies times the original one. In the homogeneous construction, the top interpolation to the chosen point near the mean is controlled by the same derivative norm. The count of bad four-dimensional footprints, including all scales and the top, is then strictly less than one below a fixed threshold. There is no topological filling step in this branch. The descent with only good cells bounds the derivative by the maximal function and gives the strong fourth-power estimate. Returning from a lift of the quotient to a gauge uses the coisometry identity and the two derivative bounds. This works for connected compact groups regardless of simple connectivity of the group.

## Matching the transition constants

Choose sufficiently small geodesically convex balls compactly contained in the chart cubes. Any nonempty finite intersection is open and geodesically convex. For the Poincaré inequality one may use exponential coordinates at an interior point. Along radial rays the squared distance to the center of each defining ball is strictly convex in this small chart. At an exit point its outward derivative is positive, bounded below by the positive margin at the interior point divided by a fixed upper radius. Thus the radial boundary of the intersection is locally the minimum of finitely many Lipschitz exit functions, giving a bounded Lipschitz domain. Only finitely many such intersections occur.

For the local sections $e_i$, the derivative of $e_i^{-1}e_j$ contains the two covariant derivatives since the connection terms cancel. Compactness and the $W^{1,4}$ bounds justify the product rule. Approximate each transition in $L^4$ by its ambient mean and choose a nearest group element. The distance of the mean to the group is bounded by the mean oscillation on the overlap, so this operation changes only a fixed factor. Choose one orientation per edge, assigning its inverse on reversal. On a nonempty triple intersection,
\[
 |c_{ij}c_{jk}-c_{ik}|
 \le |c_{ij}-g_{ij}|+|c_{jk}-g_{jk}|+|g_{ik}-c_{ik}|
\]
almost everywhere. Taking the $L^4$ norm and dividing by the fourth root of its positive volume gives $C\sqrt E$, uniformly for the finite nerve.

Fix a rooted spanning tree. Rotate the local sections on the right by $h_i$, with $h_{\rm root}=I$ and $h_j=c_{ij}^{-1}h_i$ on each oriented tree edge from parent to child. Then $h_i^{-1}c_{ij}h_j=I$ on the tree. For a remaining edge this expression is the ordered product around its fundamental loop. The nerve of a finite good cover is homotopy equivalent to the base, hence simply connected. Each of the finitely many fundamental loops admits a fixed triangular filling, permitting backtracks. Every triangular move costs $O(\sqrt E)$ in the product by unitary invariance of the distance and the triple estimate, while a backtrack costs zero. This proves simultaneous matching after the indicated rotations. Commutativity of the structure group is unnecessary. The bound on the actual overlaps is an integral bound and gives no pointwise agreement.

## Concatenation

Write $a_i=\chi_i^2$ and extend supported products by zero outside their charts. In any common frame, the rotated matrices satisfy $e_i e_i^*=I$. Then with $m=\sum_i a_i e_i$,
\[
 mm^*+\sum_i a_i(e_i-m)(e_i-m)^*
     =mm^*+I-mm^*-mm^*+mm^*=I.
\]
The first block is $m$ itself. The construction is equivariant under changes of the common frame by left multiplication, so it produces a global coisometry with a fixed number of columns.

On $U_i$, $e_i-m=\sum_j a_j(e_i-e_j)$, whose fourth norm is $O(\sqrt E)$ by the finitely many matched overlaps. This also controls the region where $d\chi_i$ is supported. Using $\sum_i da_i=0$ gives
\[
 \nabla_A m=\sum_i a_i\nabla_A e_i+\sum_i da_i(e_i-m),\qquad
 \nabla_A(\chi_i(e_i-m))
    =d\chi_i(e_i-m)+\chi_i(\nabla_Ae_i-\nabla_A m).
\]
Both derivatives have fourth norm at most $C\sqrt E$. No inverse of $m$ is used. The quotient of the coisometry therefore has fourth-power derivative integral $O(E^2)$ and the same no-bad-cell argument applies on the closed manifold. At large energy $1+E$ is comparable to $E^2/(1+E)$ above any fixed positive threshold. At small energy the strong fourth-power bound yields the asserted weak-second bound by finite volume.

## Limiting data and order of vanishing

For a fixed smooth bundle, approximate a $W^{1,2}$ connection strongly in that space. In dimension four its local coefficients converge in $L^4$, hence curvature converges in $L^2$ by the product estimate. A sequence of resulting gauges has bounded ordinary $W^{1,4}$ norm in each chart using the compact fiber and the local coefficient bound. A subsequence converges almost everywhere and weakly in $W^{1,4}$, and the products of the coefficients with the gauges converge in $L^4$ by boundedness and dominated convergence. This proves the small-energy estimate by lower semicontinuity. For smooth data the smoothing radius can be chosen to keep the additional term $O(\sqrt E)$, with flat data handled by a global parallel gauge on the simply connected base.

For $A_t=tXa$ on a trivial bundle, the bracket term vanishes and the curvature energy is exactly a positive constant times $t^2$. An $o(t)$ bound on the first norm of the covariant derivative would imply $d\sigma_t/t\to-Xah$ in $L^1$ after taking a subsequence converging to a constant group element by Poincaré and compactness. Distributional exterior differentiation contradicts $X\,da\,h\ne0$. On the fixed finite-volume base the weak $L^2$ norm dominates the first norm up to a fixed factor, proving the asserted lower order.

Run python3 -IB work/dynamics-resume/small_frame_check.py, SHA-256 cb97fc6630896ae68143b5cce5775f03a673852cb0777f90a752af38241daa97. Exact quaternion tests cover 343 triples, tree normalizations, variance frames and differentiated weight identities. Reversing the order of the normalization factors fails 120 tests. Omitting the subtraction of the mean from the residual blocks breaks coisometry in all 343 examples.
