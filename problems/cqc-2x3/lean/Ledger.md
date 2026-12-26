# Checking trace polynomials in the Lean kernel

This part of the [qubit–qutrit project](../README.md) connects Hermitian trace expansions to the integer matrix checker. It covers the general rules for combining an ordinary Gram form, a localizing form for a spectral interval, and the two centering equations. The final [Weyl.settle](CQC/WeylRecords.lean) is an implication. A proof of a particular endpoint still requires the coefficient data and the checks in its hypotheses.

## What a checked identity says

Given two unbiased qutrit frames, [WeylTrace](CQC/WeylTrace.lean) supplies the nine matrix modes, and [WeylSymbols](CQC/WeylSymbols.lean) supplies both triples of score coordinates. A monomial has fifteen exponents. The digit for each exponent is four bits wide, so a product of length at most fifteen never carries into the next exponent. [WeylAtoms](CQC/WeylAtoms.lean) proves that evaluating the exponent vector agrees with the original ordered product of scalar coefficients.

For the two endpoints of [Appendix C](../paper/cover.tex), let $f_w(k)$ be the sum of the evaluations of monomial $k$ over the four independent sign choices and nine translations of the Weyl coefficients $w$. Each trace polynomial is invariant under all 36 substitutions. For a list of signed integer coefficients and exponent labels the checker computes with a single 224-bit digit per term. Its mathematical interpretation is

$$
\sum_{j=0}^{n-1} c_j f_w(k_j).
$$

Here $k_j$ uses the lower 64 bits. The upper 160 bits store $c_j+2^{159}$. Reflections operate on the exponent fields. Only 60 of the 64 label bits are needed for the fifteen exponents.

1. [GramNetwork](CQC/GramNetwork.lean) proves that each collection of disjoint exchanges preserves the value for every function of the digit. The proposed exchange distances and masks may be arbitrary. A malformed set of pairs cannot change the value.
2. It also proves an exact summation rule. The checking equation recovers the coefficients as differences of adjacent running totals. A separate mask verifies that the running total is zero at every change of label, and the last total is zero. The sum thus telescopes. Bounds on each digit difference exclude a spurious equality caused by a carry.
3. [GramTables](CQC/GramTables.lean) proves the matrix expansion, the signed coefficient rescaling, and both allowed permutations of the exponents. [GramPlan](CQC/GramPlan.lean) groups the controls and permits padding with zero coefficients. Neither a successful sort nor a choice of canonical representative is assumed.
4. [WeylMatrix](CQC/WeylMatrix.lean) proves that the averaged evaluator respects both variable permutations. An ordinary matrix contribution is nonnegative for every admissible coefficient vector. A stored summary has the **opposite** sign because the proof checks that the sum of the generated list and the summary is zero.

## Interval, centering and trace factors

The two endpoint files use the reciprocal score scales $5/9$ and $20/7$. The factor $(v+2)(1/100-v)$ is nonnegative throughout the required interval. After multiplication by $34000$ and substitution of the scaled second score, the constant, linear and quadratic coefficients are $680,-23681,-4165$. For the constant term only equal projected indices survive the translation sum. There is one linear frequency and two unordered quadratic pairs at each difference of projected indices. The mixed pair has coefficient $-8330$. [WeylInterval](CQC/WeylInterval.lean) proves these rules, their packed matrix interpretation, and the resulting sign.

[WeylRecords](CQC/WeylRecords.lean) eliminates the first qutrit frequency in a trace word and restores its exact scale. A second factor accounts for the trace of $T^2$ and, when required, the separate normalized trace of $U^2$. The multipliers of the two centering equations are unrestricted polynomials of the sizes checked by the program. Checking their integer coefficient lists is sufficient because each such equation vanishes on the stated domain.

The [matrix audit](Gram.md) and the [coordinate reduction](Weyl.md) describe the positive forms and the factor $4/9$ in the comparison. No positive lower bound on an eigenvalue of the input qutrit state enters these polynomial manipulations.

## Reproduction and credits

Run the following from the pinned Lean 4.19.0 project. The [acceptance file](LedgerAcceptance.lean) includes an explicit successful cancellation, a one-unit change to a coefficient, a wrong second list, and trace checks at degenerate inputs.

~~~sh
lake build CQC.WeylRecords
lake env lean -s131072 -DwarningAsError=true LedgerAcceptance.lean > ledger-check.txt
cmp ledger-check.txt ledger-axioms.txt
~~~

The [audit](ledger-axioms.txt) lists the dependencies of the checked declarations. It does not establish that a particular set of numerical witnesses meets every hypothesis. The exact integer tests use kernel reduction. They do not require a trusted evaluation primitive added to the logic.

The coordinate conventions and inequalities follow Sections 7 and 8 and Appendix C of the [manuscript](../paper/cover.tex). Nazeeh Abdul-Hadi directed the project. Codex developed the Lean proofs of the packing, transformations, exact cancellation rules and endpoint reductions. The companion development contributed the common physical estimates.
