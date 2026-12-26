# Unit means in the ten small-square comparisons

[WeylSquare.lean](CQC/WeylSquare.lean) reduces the two independently signed means and two unrestricted centered scores to the case in which **both scalar means equal one**. The unit value is a substitution in a polynomial inequality. No physical state with two certain complementary outcomes is postulated.

## The reduction

Write $A,D$ for the two scores and $x,z$ for the means. In Appendix B of the [paper](../paper/cover.tex) the terms $A\circ D,zA,xD$ all acquire the factor $xz$ under $(A,D,x,z)=(xA',zD',x,z)$ relative to $(A',D',1,1)$. The two ordered prices, both skew contributions and the desired lower bound consequently acquire the factor $(xz)^2$. Lean proves the identities for real $x,z$ without a sign condition.

When $xz$ is nonzero the division needed to construct $A',D'$ preserves both centering and diagonalization in the original unbiased frames. There is no score interval in [SmallChecks](CQC/SmallCorners.lean). For a vanishing mean the proof instead fixes the original matrices, uses continuity of the trace polynomials and applies a one-sided limit, first in one variable and then the other. The argument covers two zero means as well.

[Square.target_eq](CQC/WeylSquare.lean) evaluates the homogeneous polynomial at the actual Weyl coefficients of $T=\sqrt C,A,D$. If $\operatorname{Tr}C=1$ it gives exactly one ninth of the difference between the two sides. The factor comes from two normalized traces. The proof uses the positive semidefinite square root and works for singular $C$.

## What remains to check

For each ordered pair $0\le j\le i<4$, the hypothesis `Square.Suffices i j` requires the real part of the specified quartic trace polynomial to be nonnegative on conjugate-symmetric coefficients with the two centering equations. The first and second parameter choices are independent. The proof of [Square.ten](CQC/WeylSquare.lean) applies the ten hypotheses to the physical small-square reduction.

[WeylSquareCheck.lean](CQC/WeylSquareCheck.lean) supplies the proof rules for the ten coefficient checks. The two constant score modes, the separate trace of either score, and unrestricted scalar signs all enter the calculation. A list of integer matrices and a set of coefficient summaries still have to satisfy the checks. The general implications alone leave these ten comparisons open in Lean.

## Replay

~~~sh
lake build CQC.WeylSquareCheck
lake env lean -s131072 -DwarningAsError=true SquareTraceAcceptance.lean > squaretrace-check.txt
cmp squaretrace-check.txt squaretrace-axioms.txt
~~~

[SquareTraceAcceptance.lean](SquareTraceAcceptance.lean) checks signed and zero means, parameters at opposite corners, and an application to arbitrary positive semidefinite qutrit states. The [reports](squaretrace-axioms.txt) are for this reduction. See also the [matrix](Gram.md) and [coefficient](Ledger.md) proofs.

Nazeeh Abdul-Hadi directed the investigation. Codex developed the formalization. The companion proof supplies the signed scalar and operator estimates, [SmallCorners](CQC/SmallCorners.lean) and [SmallRegion](CQC/SmallRegion.lean). This development supplies the homogeneous reduction, trace expansion, and the proof rules for checking the integer identities.
