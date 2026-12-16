# Independent review of the finite label inequality

I checked work/wilson-resume/pressure-phases.tex, SHA256 8108de5e82f009e3191a5914dc03dddbd1f9136fc17ed9a209926b249413202e, Sections 3 and 4. The Stack+ packet 299f17831eef7dd4e7873873396a100647cae7c94171972cf670dd57738a89f6 was current and verified. Pass on these sections. The use of the common short-period comparison and any continuum matching remains conditional. I did not develop this lemma.

## Operator estimate

The Hilbert–Schmidt vectors B_i K and B_i* K have squared norms r_i^+ and r_i^− and their pairing in the appropriate order gives r_i. The two mismatches are individually nonnegative by the kernel expansion. Their sum is at most twice the ordinary mismatch by the arithmetic-geometric inequality. In particular the replacement of the ordinary pair by a reflected pair has the correct loss without label reflection symmetry.

The domination of E = U − S is entrywise. It gives Tr E² ≤ Tr EU and Tr ES ≤ Tr EU. No operator positivity of E is required. Retaining the middle unequal labels in Tr B_i* B_i B_j* B_j and summing the outer two freely gives 1 − Σr_i^−. The block row construction then makes ∥F∥²_HS exactly the off-diagonal sum, so both perturbations have squared cost at most ε. The operator bounds use the two costs as successive additions of √ε. The squared norm of the diagonal sum D is bounded by summing the individual p_i.

The second-order trace expansion needs no simultaneous diagonalization. Each term contains two Hilbert–Schmidt factors and operator norms bounded by α on the straight segment. The first-order off-diagonal term vanishes on D. For the correction S^(n−1)−qS, the deficit d bounds its diagonal square by qd. The total error at powers 2n−2,n,2 after their coefficients is bounded by (3n²−4n+4) α^(2n−4)ε. The term n√(ε qd) costs at most d+n²qε/4 and cancels the explicit deficit. The final coefficient divided by n² is bounded by 1+√3+1/4+1/n < 4 for n≥4. This gives 16k² in the proposition.

In the two-state example Tr M⁴ = 2(1+6u²+u⁴) and the numerator for r_i is (M³)_{ii} = 1+3u². The correction in the logarithmic k-fold trace is binom(4k,2)−6k = 8k(k−1). The coefficient of the ordinary logarithmic pair error therefore grows at least quadratically even for positive definite K. This concerns estimates based on those probabilities.

## Quantifiers and constants

The placement uses equal orientation and disjoint dependence windows in consecutive quarters inside a common half-sized parent. The union bound under each stationary law supplies success at least 1−2η. The binary entropy correction is valid for η<1/4 by monotonicity on the smaller half. The KL comparison is required only after fixing each rectangle and each error. For the dilation inequality, the pair lower bound gives gp_* ≤ 1+gx and ε≤2x in the limit. At gk²x ≤ 1/64 the exponent controlling (√g α)^(2k−2) is at most 1/64+√2/2 < 1, and kgx ≤ 1/(64k). The two elementary exponential estimates and k+2kg+96k²≤100k² for 1≤g≤k imply the displayed dilation. The h correction subtracts a common bulk term proportional to volume, which cancels exactly.

## Discriminating control

Run python3 work/infrared-resume/phase_traces_check.py, SHA256 0533744c7ed2f53a3e3efd6fc8eab9f7b32bc932a1eb43333c5b1b20260d8cf1. The exact rational checks covered 752 nonnegative two-state masks and 5,264 moment comparisons. The tested upper bound used p_*+4ε ≤ α² in place of α². The controls included 372 indefinite E, 212 different reflected mismatch totals and 104 failures of replacing the factor two in ε by one. The script also tests 127 quadratic coefficients and boundary constants.
