# Binary mixing and qutrit line orientations

[Paper](../paper/flag.pdf) · [Exact arithmetic](../checks/flag/README.md) · [Acceptance file](FlagAcceptance.lean) · [Axiom report](flag-axioms.txt)

## Reproduction

Use the Lean and mathlib 4.19.0 versions pinned in this directory.

~~~sh
lake build CQC.FlagAngle CQC.FlagArithmetic CQC.FlagBoundary CQC.FlagConcavity CQC.FlagTransfer
lake env lean -DwarningAsError=true FlagAcceptance.lean > flag-check.txt
diff -u flag-axioms.txt flag-check.txt
~~~

The five modules have 45 named theorems or lemmas. The acceptance file checks 66 declarations and six examples. It uses the Lean kernel for the natural number checks. There are no admissions or added axioms.

| Module | Scope |
|---|---|
| [FlagConcavity](CQC/FlagConcavity.lean) | Bounds on the logarithmic coefficient, its monotonicity and the comparison between priors given the relative entropy convexity, derivative and continuity hypotheses. |
| [FlagTransfer](CQC/FlagTransfer.lean) | The mixing and two-table implications from information identities and data processing, comparison of weights along polygon edges, coherence bookkeeping and constants in Section 6. |
| [FlagAngle](CQC/FlagAngle.lean) | Identities for the two-ray matrix, the support penalty given the projection estimate, scalar Cauchy inequality, Bernstein interpolation, and the area implication. |
| [FlagArithmetic](CQC/FlagArithmetic.lean) | All 144 cleared integer comparisons from Section 4, the 8 rational integrals and their sum. |
| [FlagBoundary](CQC/FlagBoundary.lean) | Algebraic form of the weight test and its one-sided threshold, a nondegeneracy implication, the Jacobian product and multiplicity. |

For the finite angular tests write $t=T/1000$, $P_i=U/1000$, $Q_i=V/1000$. Let $\alpha=A/H$, $\beta=B/H$ be the output of `makeLine` and $K=(3000+T)(1000+T)$. At endpoints $i/8,j/8$ use $577360/10^6$ as an upper bound on $1/\sqrt3$. Multiply the comparison in the proof of Theorem 1.2 by $64\cdot10^6 K H$. The integer test has the form $m+\sqrt z>n$. If $m>n$ the comparison holds immediately. Otherwise the test uses $(n-m)^2<z$. In the integral check the numerator and denominator are kept as natural numbers. The positive numerator checks rule out truncation at zero.

These modules give partial formal coverage. The operator entropy and support arguments, the identification of the scalar inputs with measured states, optimality and asymptotics, the Haar density, and the reduction of the printed entries to integers are manuscript proofs. The weight-polynomial subdivisions and the endpoint enclosure are checked in Python. The earlier plane theorem is used as a mathematical input.
