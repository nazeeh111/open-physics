# Lean 4 coverage for the conditional mean tests

The [fourth paper](../paper/signals.pdf) proves three sufficient tests from two probability tables. The [finite certificates](../checks/signals/README.md) and the [Lean source](CQC/Signals.lean) cover different steps. The unrestricted inequality remains open.

Use the [main library's Lean 4.19.0 environment](README.md). From this directory run

```sh
lake build CQC.Signals
lake env lean -DwarningAsError=true SignalsAcceptance.lean
```

[SignalsAcceptance.lean](SignalsAcceptance.lean) imports the module, exercises the rounded quadratic form and audits 18 theorems. The [dependency report](signals-axioms.txt) contains only `propext`, `Classical.choice` and `Quot.sound`. No admissions or new axioms are used.

## What the module proves

* The scalar estimates for cutting and rotating an ordered word, completing the two sixth-order squares and paying for the cubic term in Sections 3 and 4.
* The numerical majorant for the infinite tail once the ratio comparison is given. The closing quadratic inequality is proved with a direct sum of squares using the weights 135, 200 and 31. The gap deduction uses the trace, Jordan product, skew, cubic and series estimates as hypotheses. A final lemma converts nats to bits.
* The divided-difference comparison used when the third coordinate is larger in magnitude than the two measured means. An independent calculus proof differentiates the scaled divided difference, with a separate formula at coincident inputs. The conditional sign theorem combines this comparison with the small-coordinate and fixed-marginal implications.
* The numerical coefficient and second-variation deductions in Section 6, the relative cutoff from the two analytic estimates, the loss and transfer arithmetic at a measured pole, and the last absolute cutoff comparison.

The file leaves the density-operator realization, the matrix and ordered-word identities, the analytic norm and entropy estimates, the eigenvalue and support arguments, and the identification of these hypotheses with measured probability tables to the article. The integer and rational checks for the finite expansions are separate programs in the source archive.
