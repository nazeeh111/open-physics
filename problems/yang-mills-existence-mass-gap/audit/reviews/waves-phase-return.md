# Phase, visible projections and threshold audit

Verified current Stack+ packet e520d768808cbb259bed16a40e61e82b637cafb060e46e904aacf5e7f06635a5 in work/wilson-resume, source langevin-waves.tex SHA-256 b25fc5ab210ea03806f829348192877321d6db820b9e92a177b00c4db2bd5845. Sections 4 through 6 pass conditionally on the listed one-phase hypotheses.

The norm of the wedge on three independent components is exactly the momentum magnitude. The spectral cone therefore bounds F_D by F_J'' and gives the factor 72 after two integrations by parts, dropping a nonpositive upper boundary term. The model F_J=t^{-8}, F_D=F_J'' saturates that ratio. The heat and spectral lower inputs match the curl paper for the same vacuum and need its assumptions beyond two-point positivity.

In the diagonal argument the finite list includes the square of the approximating indicator and both orientations. Its errors are set after p_j is fixed. Conditional Jensen gives the divided single-copy bound, while support separation gives independent auxiliary draws for the crossed product. These are different operations. The support assumptions need joint covariance of the trajectory, not just one-level marginals. An approximation depending on increasingly remote sites is allowed because time is then fixed before j increases. Taking the period large and then the mesh small at that period approximates the mesh-first iterated limits on each fixed finite list. Centering removes constants for the original generator.

For each fixed t, all late j have circular separation at least (1−3ε)t/a. The auxiliary time ct/(a√β) lies in the propagation range with c' slack. Absolute spectral Cauchy–Schwarz uses equal marginals, and the absolute continuous multiplier extends to infinity by zero. The threshold bound uses the closed interval, with the correct upper semicontinuity. The converse transfer of visible weight uses the relative open interval [0,2s). A limiting atom at zero is allowed even though all finite witnesses are centered.

The fourth-root minimum inequality and the regularized choice R=(s log(1/s))^{-1} give the stated universal coefficient. The growing-resolution example has κ_r/t bounded below by a constant times H_r^{5/3−α}/B_r^α, sufficient for κ_r t^{α−1}→∞. The timelike mixed components after a small nonzero momentum boost carry positive weight arbitrarily near M_2, so the final factor 1/2 comes from the separate Ward input. No bound on the auxiliary generator's gap or on the selected mass gap follows unconditionally.

The independent script work/dynamics-resume/waves_phase_audit.py passes 64 exact rare-label and 39 shrinking-frequency controls. Without the 1/√p_j normalization the desired pairing shrinks by p_j. Reusing a centered sign draw on opposite sides changes the crossed moment from zero to one. Strictly positive frequencies tending to zero distinguish the open-window argument from any finite zero-eigenspace claim.

## Linked exterior prediction revision

Stack+ 62bb8f662a6bc479af7b9b6b46750c401f8c05ff5c73259e140779ff1d108fd1 verifies current source c430365324169f83142a7fdf3e14803201adae1602ca42568f2975d70d4a0a89. The maximum-metric variant and Section 5.3 pass. There are six parallel neighbors at unit maximum distance and twelve perpendicular neighbors at half distance, yielding row sum nine. Putting selection cylinders on opposite sides avoids overlap for every fixed exterior cylinder, irrespective of its own time signs. The diagonal includes the required products before normalization. The common subsequence gives weak convergence of the sum of the measures, which suffices because the sum of nonnegative componentwise lower limits is bounded above by the lower limit of the sums. The dual test extends by density after passage to this subsequence. The threshold variant uses closed intervals as before.

There is a sharpening to c<√(2/3) for arbitrary supports in this metric. Smooth the real periodic distance to each support on the universal covering space by convolution with a smooth probability supported in the maximum ball of fixed large radius h. The error is at most h. The smoothed gradient has ℓ¹ norm at most one and Hessian O(1/h), uniformly even on small periods. For two neighboring midpoints use a shortest displacement v. Taylor and weighted Cauchy–Schwarz bound the squared distance increment by
\[
\sum_\mu \sqrt{w_\mu(e)w_\mu(f)}\,v_\mu^2 + O(1/h),\qquad
w_\mu(e)=|\partial_\mu d_h(e)|.
\]
Here the geometric mean lies between the endpoint weights, differing by O(1/h). Each coordinate contributes the previous norm-three estimate to the vector weighted by √w_μ. Summing the squared weighted norms costs at most the original squared norm. This gives 3+O(1/h) and only a constant factor exp(2αh) in the wave estimate. Fix h before choosing α and σ. The independent script now includes all eighteen displacements per orientation and 23,040 exact convexity checks.


## Euclidean sharpening

Stack+ packet b9316a192a0da8420783460829c8f20da758d5c929b72a2e6fbb8dc473f107f1 verifies current source 3e787375b052064daebb05c5ef4e893b6a5c90918e057c337f37876c25fda908. The author's improved Euclidean argument passes. In each orientation the second moment matrix of the eighteen short displacements is exactly 3I, now also verified in the script. The positive part applied after subtracting h keeps both initial support weights zero and cannot enlarge differences. The cost relative to true distance is at most 2h per support, giving exp(4αh) for the pair. The order of choices h, α, σ allows every c<√(2/3). The lower bound on maximum distance in §5.3 is also a lower bound on Euclidean distance, so no additional geometric factor enters that result.
