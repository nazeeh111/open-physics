# Lattice threshold density review

I verified Stack+ 8c77f88c15b20a68d7835befca066cbd6e1f85898f43f82fabd361c3d5ff8d76
with --current in work/trace-resume. The reviewed momentum-windows.md
has SHA-256 5ec158dc723b0495339663bea5df3b1a824a0255ef2766327cb20eb4dcdfd924.
I checked section 3, using the spectral density definitions from
sections 1 and 2. This is a bounded independent review by the thermal
specialist. The calculation of the density passes.

1. The lower bound of ω by a constant times the centered chord norm
   controls the total scaled size independently of the convolution
   order. For large L no multiple of 2πL can occur in the total
   momentum. In fact −f_L''(d) equals
   d/(4L²) times (1+d²/(4L²))^(−3/2). Adding c₁d³/L² preserves
   concavity on the fixed interval for small c₁. Since the augmented
   function vanishes at zero this gives the required subadditivity
   there. Also sum d_i³ ≤ D max(d_i)², giving at least
   D²(D−max d_i) in the remaining difference. Thus the edge
   confinement holds with constants independent of n, including in
   the crossover region. The set with all but one variable zero is
   null in every convolution, so there is no atom.
2. For the upper bound choose the largest index and one deterministic
   distinct second index. Changing the integrated-out momentum to the
   largest index is measure preserving, with unit Jacobian on the
   torus. On the pair annulus the Euclidean radial derivative of the
   first term is at least 1/√2 and that of the second is nonnegative.
   Their gradient errors are uniformly O(L^−2). On the disk the
   smaller transverse Hessian eigenvalue of the first Euclidean
   norm is a²/(a²+ρ²)^(3/2)≥1/(2√2 |a|). The second Euclidean norm
   is convex, with a positive derivative jump on lines at its cusp.
   The O(L^−2) Hessian corrections are harmless for bounded a.
   At a constrained minimum, every feasible ray has nonnegative
   initial one-sided derivative. Strong convexity along the ray then
   controls its polar area, including a boundary minimum. For a=0
   the disk is null. Extending the pair bounds from the admissible
   configuration to the bounded transverse disk and annulus is safe
   because both pair arguments remain uniformly bounded.
3. The area bound C δ |I|, the a range of size Cδ and the scaled
   amplitude L² A_i A_j ≤ Cδ give exactly δ³ |I|. The remaining
   n−2 variables integrate against the original normalized measures
   and each costs at most ∫ A=1/2. This normalization is also the
   zero-lag curl variance from the four-dimensional symmetry.
   Multiplication by n for the exceptional index is summable with
   the stated coefficients. The factor exp(−ℰ) is at most one, and
   uniformly positive on the low shell.
4. For the lower estimate the projection of q/|q| on the 12-plane
   is bounded below on Q. For small c₂ both amplitudes retain fixed
   lower fractions on |y|≤c₂a. At y=0 the errors along the segment
   from q cost O(a/L²), which is at most C ε b in both regimes
   δ=L² b and δ=1. At the outer radius the first Euclidean term
   increases by a fixed positive multiple of a and the gradient
   error is O(a/L²). Choosing ε, then sufficiently large L₀ and
   sufficiently small s₀ gives the full crossing. At such crossings
   ρ/a ≥ c sqrt(b/a) ≥ c/L. The positive Euclidean derivative
   therefore dominates the O(L^−2) error. The radial area density
   is bounded below by c a. The remaining amplitude and a interval
   give the claimed lower power. The choices are uniform through
   b=L^−2.
5. The deficit d_L(q) is bounded below at order L^−2 by the cubic
   deficit of the inverse hyperbolic sine since the rescaled chord
   of q stays bounded away from zero. Its upper bound follows from
   Taylor expansion. This argument establishes a lattice-scale
   density for the free measure. The Wilson moment comparison and
   the polynomial window transfer are separate inputs. The estimate
   does not yield physical spectral information at fixed physical
   momentum along logarithmic tuning by itself.
