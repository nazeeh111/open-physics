# Lean coverage of the two qutrit distance estimates

The [article](../paper/roots.pdf) and its [source](../paper/roots.tex) use natural logarithms for the metric estimates. Divide an entropy in nats by the natural logarithm of two for bits.

Use the [same Lean and mathlib versions](README.md) as the other files. From this directory, run

```sh
lake build CQC.RootMetric CQC.MeanRemainder
lake env lean -DwarningAsError=true RootsAcceptance.lean
```

[RootsAcceptance.lean](RootsAcceptance.lean) instantiates the squared chord inequality for two three-outcome readouts. Its [audit](roots-axioms.txt) reports 13 declarations, each using only the usual dependencies `propext`, `Classical.choice` and `Quot.sound`.

* [RootMetric.lean](CQC/RootMetric.lean) treats readouts of amplitudes in real inner product spaces. From a centered quadratic bound it derives the bound on squared speed, then on squared chords between equal-norm amplitudes. The argument allows a vanishing outcome. The scalar lemma `from_grams` proves the weighted comparison from two quadratic inequalities. The final two lemmas deduce the small-skew gap from the scaled covariance estimate and the stated entropy and variational bounds.
* [MeanRemainder.lean](CQC/MeanRemainder.lean) proves the reciprocal mean comparison, its variational consequence in spectral coordinates and the measured metric bound with the coefficient $7/24$. The increment must be supported on the positive spectrum. Entries involving a zero eigenvalue are handled separately. The metric theorem takes a centered quadratic estimate for the supplied bases as a hypothesis.

The realization on Hermitian matrices, the proof that the qutrit bases satisfy the certificates, the arc comparison, integration to relative entropy, the applications to physical states and the example are in the article. The [exact polynomial calculations](../checks/roots/README.md) run separately. These files give a partial formalization and leave the general complementary correlations inequality open.
