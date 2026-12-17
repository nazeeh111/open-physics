# Lean 4 coverage of the bias threshold and uniform estimate

This is a partial formalization of [A bias threshold for qubit–qutrit complementary correlations](../paper/biases.pdf). Use the Lean 4.19.0 toolchain and mathlib revision in [the project instructions](README.md). The three modules build separately from the main library entry point. From this directory run

```sh
lake build CQC.Ceiling
lake env lean -DwarningAsError=true BiasSumAcceptance.lean
```

The [acceptance file](BiasSumAcceptance.lean) tests the implication for two three-outcome laws at the cutoff and the endpoint formulas for zero spectral weight and a zero residual weight. It also tests the zero quadratic parameter, a degenerate ellipse and the two-plane implication for zero functions. It prints the axioms of [31 declarations](biases-axioms.txt). They use only the standard dependencies `propext`, `Classical.choice` and `Quot.sound`. There are no admissions or additional axioms.

## What is formalized

* [Paired.lean](CQC/Paired.lean) proves the logarithmic-mean upper bound, including either input zero, expands the two quadratic forms and performs the simultaneous variational tests at the rational parameters of Theorem 1.1. The theorem `CQC.Paired.metric` applies to two supported traceless arrays in a spectral frame and uses actual orthonormal bases, including rays of probability zero. It reuses the variational and measurement definitions from [Fisher.lean](CQC/Fisher.lean).
* [BiasSum.lean](CQC/BiasSum.lean) verifies the two feasible weights and their polynomial coefficients. It carries the pointwise threshold inequality to the residual integrand. For two finite weighted laws on the disk it then combines the two entropy estimates, the integrated loss estimates and the quadratic bound. It proves the consequence of the supporting planes, converts to bits and proves the relative factor via a binary relative entropy inequality. The binary inequality allows zero probabilities in the first law.
* [Ceiling.lean](CQC/Ceiling.lean) proves the cost comparison with a free parameter, finite mixing and the threshold inequality for nonnegative scaled weights. The latter uses the spectral result of [Born.lean](CQC/Born.lean) for actual qutrit bases and allows a zero scale. The theorem `upper` derives the strict bit bound from the two planes, the estimate at the mean and the combined entropy inequality. For Proposition 7.1 the module verifies the moments, the rational cost bound, the quadratic discriminant, the ellipse bound and the final scalar combination with explicit analytic hypotheses. The theorem `impossible` proves that no probability mixture in a spectral basis can realize the two specified conditional probabilities. It uses the two-ray inequality, independently of the spectral calculation in the paper.

## Boundaries

The angular inequality and its representation in spectral coordinates enter through `Angular`. The [rational qutrit certificates](../checks/roots/README.md) are separate. The threshold integral, the identification of the two probability laws with conditional states, the conversion between spectral and classical variances, the integrals and logarithm bounds for the obstruction, and the analytic disk arguments with their [integer checks](../checks/biases/README.md) are established in the papers. The formal statements about the final gap expose the inputs they require. Neither these modules nor the paper prove the unrestricted sign.
