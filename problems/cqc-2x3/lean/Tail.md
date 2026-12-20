# Joint spectral bound in Lean 4

[Paper](../paper/tail.pdf) · [Arithmetic and examples](../checks/tail/README.md) · [Acceptance file](TailAcceptance.lean) · [Axiom report](tail-axioms.txt)

## Reproduction

Use Lean and mathlib 4.19.0 as pinned in this directory.

~~~sh
lake build CQC.TailApply
lake env lean -DwarningAsError=true TailAcceptance.lean > tail-check.txt
diff -u tail-axioms.txt tail-check.txt
~~~

The seven modules in `CQC.Tail` contain 51 theorems, 20 definitions and three structures. The acceptance file tests eight cases, including an empty group, tied leading eigenvalues, four zero eigenvalues and endpoint constants. It checks the axiom dependencies of 74 declarations. They use only `propext`, `Classical.choice` and `Quot.sound`. There are no admissions or added axioms.

| Module | What Lean checks |
|---|---|
| [TailTrace](CQC/TailTrace.lean) | A potential for decreasing sequences, the rearrangement inequality for doubly stochastic weights and the resulting trace bound for two complex orthonormal bases. |
| [TailGibbs](CQC/TailGibbs.lean) | The grouped Gibbs estimate on finite sets, including zero mass. |
| [TailChord](CQC/TailChord.lean) | Chord bounds on a closed interval, sums with column weights and the binary entropy correction for two measured tables. |
| [TailProfile](CQC/TailProfile.lean) | Mass outside the top two eigenvalues, Lemma 2.1 in spectral coordinates, interpolation from the three endpoint inequalities and the low qubit entropy implication. |
| [TailCutoffs](CQC/TailCutoffs.lean) | Rational upper bounds on binary entropy from integer powers in the kernel and the rate estimate used for the 4% and 7% cutoffs. The 4% proof uses the weaker sufficient bound $h_2(1/25)<61/250$. |
| [TailScores](CQC/TailScores.lean) | The expectation of the affine functions from the Born probabilities and the implication from a spectral certificate for the shifted operator. |
| [TailApply](CQC/TailApply.lean) | The bound at all masses, its extrapolation beyond 7%, and the three strict gap criteria in Theorem 1.1. |

## Inputs that remain external

`Model` takes an ordered probability vector, a complex orthonormal eigenbasis, two measurement bases and binary tables agreeing with the Born probabilities. The values supplied as qubit means and as the qutrit spectrum must correspond to the physical marginals in the application.

The theorems `all_masses`, `rank_two_entropy`, `four_percent` and `seven_percent` assume `Available`. This is either a `Certificate` or the two bounds $S(A)\le 0.109$ and $M\le 2 S(A)$. A certificate includes affine bounds at the six conditional means, a spectral decomposition of the shifted operator as an equality of quadratic forms, the three pressure bounds and the strict comparison on the qubit correction. The article obtains the alternative by splitting on the Bloch radius.

Constructing this input for the physical measurements, the change of bases and sign symmetries, the two finite covers, the compression for a missing cell and the low entropy data processing argument are outside this development. The examples, structure of the maximizers and expansion in Theorem 1.2 are also outside Lean. These modules are a partial formalization of Theorem 1.1.
