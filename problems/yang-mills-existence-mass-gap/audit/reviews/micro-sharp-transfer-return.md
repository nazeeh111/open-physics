# Two-scale conditional means and repeated transfer audit

Stack+ c110c7d16b8dc698778d9f26033dbdd500f3deff86d073423710d43423eeb1b5
verified with --current in work/trace-resume. The reviewed
local-compression-sharp.md has SHA-256
151a80fd557ba17f1b60b6def72bdc6d5e64c42d6705d23bad82de36198b918b.
This is a bounded audit by the thermal specialist of sections 3 and 4
using the current strengthening and the earlier conditional-law review.

I found no blocking gap in these two sections. The following details
are important in the longer proof.

1. Form the conditional insertion a_i before fixing the outer forest.
   A vertex gauge, even one chosen with dependence on all inner variables,
   only changes the representative of its boundary. Thus a_i, already
   a gauge-invariant function of the boundary, can be evaluated on the
   outer chart. Conditioning **after** fixing the outer forest and then
   applying the unrestricted inner conditional law could be incorrect.
   No such conditioning is needed in the argument as written.
2. Standardize the inner Gaussian and write the outer covariance as I+D
   with D positive and trace O(t²). The log likelihood of the outer
   Gaussian is a nonnegative quadratic plus a linear form of coefficient
   bounded by C t and a constant bounded below by −C t². This proves
   the uniform inverse second moment. To compare the likelihood
   difference against an unbounded test, first use the second moment
   against the outer Gaussian, then Cauchy with the inverse second
   moment and the fourth moment of the likelihood difference against
   the inner Gaussian. Conjugation averaging is done in the centered
   reference before this comparison. The linear term vanishes for
   semisimple G. The relative chart error separately costs the full
   shifted likelihood times O(L^−10).
3. The exponent in the stationary density lower bound uses the squared
   loop-coordinate norm O(r⁶ L^(1/16)) and the log determinant bound
   O(r⁴ log L). The estimate by conditional single-edge densities is
   needed only on the restored non-tree links, with at most O(r⁴)
   powers of fixed constants. Thus a uniform crude exponential bound
   exp(C L^(6+1/16)) suffices even on an unqualified inner boundary.
   The outer chart comparison is applied to a nonnegative majorant,
   so the relative log-density error is paid once per outer block.
   For fixed small c the powers in the product are absorbed by
   exp(c |h_i|²/t²) using the small upper bound on t.
4. The integrated kernels of the nonnegative products need only
   preserve positivity. They need not be positive quadratic forms.
   For k a multiple of 4m there are 2k/m blocks and k/(4m) per color.
   A block has time width 2Lm=R/2. Its next block in that color is
   centered 4R later, leaving a 2R gap between the two outer slabs.
   The eighth-power estimate has total exponent 8m·k/(4m)=2k in
   one color. A single gap in trace norm costs Z_(2R) at fixed
   regulators. Hölder gives the common factor Z_(2R)/Z_(4kL) once.
   Restoring the trace normalization cancels Z_(4kL) before taking
   roots. The limit in k therefore has no volume loss.
5. The proposed outer boundary tolerance R^(31/40) is valid for this
   argument. The mean bound becomes R^(−9/40)=L^(−9/4), the failure
   exponent becomes R^(31/20)=L^(31/2), and its margin over the
   crude product exponent 9+6+1/16 is 7/16. The boundary energy cost
   R^(3+31/20) is o(R^5). These are strict inequalities, so fixed
   constants, the eighth power and m log L are absorbed. The centered
   harmonic part is still of order L^−2. The improved deterministic
   term alone does not improve that fluctuation estimate.

This review concerns the upper bounds. It does not prove a matching
lower bound or promote a shrinking observation family to density at
positive physical diameter.
