# Final projected interpolation audit

Verified Stack+ 2b684b95249128ec67c3460b45c55167c17fef235b8acf3cd11fbeba9786e255 against work/infrared-resume/flat-comparison.tex SHA-256 312926c68401d79548f301f93c243dce171d48a817823d1153fd7bc035b61468. Sections 3 and 4 pass, including the new direct two-dimensional estimate and polynomial recurrence argument.

The shifted filling estimate uses \(v^d\) uniform offsets at scale v. The face forces \(d-2\) coordinates, resulting in the factor \(v^{2-d}\) on the \(O(uv^{d-1})\) possible translated starts. The exponent \(2-d+(d-1)/a\) summed over v is positive at the selected \(a=d/(d-1)\). Folding across the periodic seam costs only bounded multiplicity even at \(u=H\), and signed orientations are accounted for by shifts of the underlying positive defects.

The grid average at each fixed shift is exact because every grid vertex has \(u^d\) descendants and is present for exactly a fraction \(u^{-d}\) of offsets. Thus the nonnegative operator has the stated estimates into the product of counting and probability measure. In the new direct interpolation calculation the exponent of \(\lambda\) after applying the weak estimate and bounding the surplus powers of the truncated input norm is
\[
 d-q_j+(2p_j-d)(q_j-p_j)/p_j = d-2p_j .
\]
At each site the integral over \(\lambda<\sqrt f\) uses \(d-2p_->0\) and the tail over \(\lambda\ge\sqrt f\) uses \(d-2p_+<0\). Each gives a constant times \(f^{d/2}\), so the strong output estimate includes arbitrary fixed \(d\ge3\). The subsequent block count uses this same selected offset for every scale.

For \(d=2,p=1\), filling a u-square directly makes the total at a base point bounded by C times the mass at distances \(\le Cu\), including translations by finitely many grid neighbors. Each assigned coefficient has a geometric sum bounded by \(C/(1+\operatorname{dist})\). The direct weak estimate is uniform in the offset and ordinary squared norm costs \(C\log(2H)\). The equivalent rearrangement norm has the required triangle inequality. This avoids any need for a simultaneous weak-norm choice from a product measure.

In the group interpolation one end of each u-edge has the moving coordinate on the parent grid. Reversing the comparison uses transport isometries. With coupled signs there is exactly one cancellation or one parent edge after commuting steps, retaining probability one half even when the two parent vertices coincide. Each commutation square has a base among the predetermined shifted starts. All parents used lie strictly within the \(20u\) defining neighborhood of the next scale. The projection derivative bound holds on the whole segment between the transported raw averages by the single-sign flip comparison and compact smoothness. Scaling the inequality by K with K at least the quadratic coefficient gives the stated normalized recurrence. At \(0\le t\le1/10\), \(\phi(t)=t+8t^2\) is increasing with derivative at most 3, and
\[
  \phi(t)/2-\phi(t/2+t^2)=t^2(1-8t-8t^2)\ge0.
\]
Both the actual new value and \(t/2+t^2\) lie in that interval by the preceding smallness step. Monotonicity with the derivative bound therefore gives the one-sided comparison including \(C y_u\), irrespective of whether the coarse upper estimate with the additive term itself belongs to the interval. The exact linear coefficient then gives the asserted pointwise final scale sum.

Padding the circles by stationary steps preserves face defects up to bounded multiplicity. The first representative of each fiber ensures a single seam on restriction. The weak estimate uses a union at half height on paths of length at most two. The two punctures in the logarithmic example and the constant-link noncommutation example have the claimed disjoint cycles and lower bounds. The all-energy comparison for \(d=2,3\) correctly adds the previous coarse fourth-power estimate outside the small-energy range and uses commuting logarithms only for \(SU(q)\).

The exact control work/trace-resume/flat_grid_final_check.py SHA-256 c995cd5a2f22fdb7b72d5f53b286c4ed666c32e4b2ea9a41095515f03f46873e checks 248 rational interpolation exponents in dimensions 3–64, 1,111 polynomial comparisons including forcing, and 520 periodic distances. Extending the polynomial inequality to \(t=1/2\) fails as expected. The earlier panel and flux tests continue to apply.
