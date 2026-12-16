# Transverse heat and the wall comparisons

I verified Stack+ packet b70911da148729dd3d85181eef0c6dd543e5efa5c6f4fc45b2a6e39eb0d6960e in work/trace-resume with crossing-pressure-v1.tex SHA-256 e523132681721b199ee5f2bde3c73b744e0dfcfb5d57d0a48086550da6fe9808. Sections 1, 3 and 4 pass on the stated inputs. In addition I obtained a stronger transverse estimate with smaller constants and retained the boundary denominators below. These refinements are independent of any continuum trajectory.

## Product and boundary proof

At fixed lattice, a transverse interval with a conditional outcome function gives a nonnegative measure kernel. This is positivity on the cone of functions and suffices for the entrywise majorization used in Section 3. The sum over the outcomes removes the observation exactly. All spectral truncations used to bound the matrix entry sums are harmless since the collar powers annihilate the transfer kernel and have finite traces. For two or more marked factors, the trace inequality by two Hilbert–Schmidt norms and operator contraction estimates on the rest gives the product domination. Relative entropy to a product reference dominates total correlation. The common temporal arc hypothesis allows exactly the stated change of law since the measurements are common Markov kernels on that arc.

In Section 4 the two conditional halves share the links tangent to the planes. Reflection leaves those common variables fixed. Independent extra randomness gives the square of the conditional probability and the Jensen argument is optimized by the square roots of those second moments. The repeated positive transfer D has the correct orientation with B_i*B_i when the reflected observation occurs first. The mixed eigenbasis interpolation holds also for zero gap by completeness and zeroth powers equal to one. Every copy continues to use one ordinary time slice, independent of how many spatial repetitions are made. The zero-outcome convention is compatible across the temporal changes by strict positivity of the original finite-lattice densities.

For two walls the endpoint law contains K_l K_{P−l}. Conditional on the exterior the interior depends on both bounding configurations but on no additional exterior variables by locality of the action. Splitting the logarithm as in the proof gives W_T(2P−2l)/W_T(P) for the second Jensen factor since the endpoint square integrates to the heat trace, and 2P−2l≥P. For the other Jensen factor the endpoint terms cancel and the Hilbert–Schmidt norms have the stated numerator. One can retain the negative logarithm of W_M(2l) previously discarded after the change of the ordinary time period. In the rectangle estimate the slope g(x) is at the changed spatial triple. The secant for g follows from convexity in the first length and pressure monotonicity in the second. The terms F(q,1)−F(x,1)−(x−q)φ(P) reduce exactly to φ(M)−φ(b). At equal original lengths this cancels the previously incurred extra short-spatial factor. The uniform area estimate follows from a shorter scale u fixed before mesh removal, by absorbing (u/P) log W_M(u). Only the same bare parameters are used.

## A sharper transverse heat estimate

Let K=K_d^x be the normalized positive kernel on the transverse slice, with Haar measure. For each endpoint u put k_u=K(·,u) and f(u)=‖k_u‖=K_{2d}^x(u,u)^{1/2}. For observation outcome i, let dA_i be the nonnegative joint kernel measure of the marked interval; at zero width this is its diagonal measure. Then
\[
             K A_i K=\int k_u\otimes k_v^*\,dA_i(u,v).
\]
This is an integral in trace norm. At finite cutoff k_u is continuous in the Hilbert norm, and the measure and integrand norms are bounded on the compact spaces. Consequently
\[
 \sum_i\|K A_i K\|_2
 \le\sum_i\|K A_i K\|_1
 \le \langle f,K_b^x f\rangle
 \le \|f\|^2=W_M(2d).
\]
The first norm is Hilbert–Schmidt, the second trace norm. The only operator bound in the last step is the contraction of normalized empty heat, including the identity at b=0. The endpoint mark realizes equality for homogeneous kernels with constant return elements and constant ground vector, on a finite state space.

In the total-correlation estimate this gives m log W_M(2d)−log W_M(P) in addition to the original temporal ratio. In the reflected-wall estimate the new cost besides the temporal ratio divided by m is 2 log W_M(2d)−m⁻¹log W_M(P). With two walls, retaining −log W_M(2l) as noted above cancels the positive term +log W_M(b) for b=2l in the rectangle estimate. Thus the transverse remainder in (1.1) becomes 2 log W_M(2d)−(2l/P)log W_M(P). These improvements use the same arguments and impose no new condition on the periods.

## Controls

Run python3 -IB work/infrared-resume/crossing_wall_check.py, SHA-256 8d010e81fe2804aa1cea874f24a633cf56e596ca4bcf2659d23915ecccd752d4. It covers 735 exact rectangle comparisons including 600 strict ones, 72 exact sharp deterministic endpoint sums, and 36 numerical tests of nonconstant return profiles including zero-width intervals.


## Final deltas and shape comparison

I verified linked Stack+ packet 059820d621a2a1ed34e64b480215252fe772ecf7331c4c9c444576a731d300d0 under work/trace-resume, crossing-pressure-v3.tex SHA-256 c271701c48c736dda43f98baa9e0c1b53eab7ff779f19c9ec0fe1b81a1ee1eb6. The revised Sections 1, 3 and 4 implement the trace norm estimate and preserve all three denominators exactly. In particular the transfer on a zero-width mark is a multiplier, its measure is concentrated on the endpoint diagonal, and the integration against the continuous rank-one family is legitimate. The product bound uses the normalizing trace once and the repeated-mark bound uses its reciprocal before taking the m-th root. The two-wall proof cancels the term at $2l$ at the same time as the original rectangular ratio. I reran the controls, obtaining the counts above. These sections pass.

Section 6 also passes. For $r/P$ converging to a fixed positive number, a lower secant of the convex log trace from $P/2,P$ prevents an additional loss at $r>P$. At the short edge $q=u/P$ the exact expression for $F(x,q)-x F(1,q)$ has both transverse heat traces bounded by $C u P^2$ whenever $xP$ is bounded below by a fixed positive length. The constant is uniform also if that length grows. At fixed $u$ the interpolation above in the second variable gives an affine upper bound after sending $u$ to infinity. Convexity in the first variable and equality at first coordinate one force saturation, since this first coordinate lies between any given other coordinate and an auxiliary point on the opposite side. The secants for second coordinate tending to one are valid on either side, with $F(x,t)\le tF(x,1)$ for $t\ge1$ by monotonicity of the four-volume pressure. For $s/P\to b\in(0,1]$, both ground-term estimates then converge to $(1-2b)B_*$ after the independent large multiple $R$ tends to infinity. Substitution gives all the stated heat trace bounds, including the sublinear long-time case by the short edge with $u=L$ and monotonicity. I used the same coupled profile for every argument. This verification does not justify the separate condition $D_*=B_*$.
