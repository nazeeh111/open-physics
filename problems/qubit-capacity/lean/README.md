# Lean 4 coverage

There are two Lean environments. This directory pins Lean and Mathlib 4.19.0 for the local results. [The separate operational check](../checks/goel/README.md) uses Goel's pinned Lean 4.35.0 source and imports both real channel proofs into that environment.

## Rebuild the local library

Use a fresh local Lake package directory and run from this directory.

```sh
lake exe cache get
lake build QubitCapacity
lake env lean -DwarningAsError=true Acceptance.lean > audit-output.txt
python3 -B audit.py audit-output.txt
```

[Acceptance.lean](Acceptance.lean) imports the built library, exercises concrete and parameterized claims and prints the axioms of 673 named declarations. The [audit](audit.py) checks every name, rejects duplicates and permits only `propext`, `Classical.choice` and `Quot.sound`. [axioms.txt](axioms.txt) is the local reference output. Rebuild before auditing a changed proof. No project axiom, admission or native proof shortcut is required.

## Boundaries

| Source | What the kernel checks |
|---|---|
| [Angular](QubitCapacity/Angular.lean) | The three-qubit matrices, two-mode and one-momentum comparisons, and positive-width determinants and angles in the [solo proof](../transition/main.pdf). The strip margin uses four explicit bounds from the separate interval calculation. |
| [Majorants](QubitCapacity/Majorants.lean) | The three positive matrix bounds from the grouped test, spectral compression, tensor powers, removal of losses and the resolvent estimate for singular costs. The physical group estimates and the analytic Fourier identities remain hypotheses. |
| [Crossing](QubitCapacity/Crossing.lean) | The two-dimensional sandwich, spectrum, positive roots and strict rational counterexample in [Proposition 1](../crossing/main.pdf). The general operator functional calculus and tensor estimates are proved on paper. |
| [Feedback](QubitCapacity/Feedback.lean) | Prefix weights, two converses for arbitrary reply trees, the one-reply cost identity and the budget exponent with its positivity threshold. The [paper](../feedback/main.pdf) supplies the quantum reduction and the physical closure conditions used by the scalar model. |
| [Boundary](QubitCapacity/Boundary.lean) | The cubic endpoint, singleton constraints, Gram sums over the reals and integer intervals, and the 136- and 137-site inequalities. The [readout paper](../readout/main.pdf) supplies the physical symmetry reduction, projections and incidence bounds. |
| [Flagged](QubitCapacity/Flagged.lean) | The moment coefficients, nonnegative slack, strict separation and two exact erasure cutoffs in the [companion paper](../flags/thresholds.pdf). |
| [Mixture](QubitCapacity/Mixture.lean) | The piecewise greatest lower bound for one multiplier, common scalar transition family, finite-mixture reduction, two quadratic maxima, qubit criterion and exact qutrit sign change. The operator reduction is a written argument. |
| [PauliFlags](QubitCapacity/PauliFlags.lean) | Scalar Gram and projection identities, positive denominators, contact equations, low ranks, strict erasure interval and depolarizing specialization. The quantum maps, extension test and general capacity implications are in the paper. |
| [Rail](QubitCapacity/Rail.lean) | The Pauli and damping maps on real matrix units, two normalized vectors, Sylvester solution, quadratic inequality, exact excess and the physical two-pair indexing including the spectator. The separate operational proof transports this to complex Kraus channels. |
| [Six](QubitCapacity/Six.lean) | The two independent erasure routes, normalized pole and tangent, reduced matrix equations and exact sign. [The operational proof](../checks/goel/AllDepolarizing.lean) verifies their physical realization by six damping uses. The general nonunital reduction is proved in the paper. |
| [Shell](QubitCapacity/Shell.lean) | The uniform laws, exact adjacency coupling, moments and uniform bound in nats. The general functional result takes flag data processing and Pauli invariance as explicit hypotheses. Their quantum interpretation is proved on paper. |
| [Sharp](QubitCapacity/Sharp.lean) | The finite lower-bound estimates, with explicit conditions on collisions, entropy and length. This file does not formalize the limiting leading constant. |
| [Symplectic](QubitCapacity/Symplectic.lean) | The finite symplectic orbit, syndrome and coset dimensions, entropy and flag inequalities, and both square-root bounds for the stabilizer entropy expression at the target along the indicated lengths. Identifying this expression with the physical coherent information uses the written stabilizer argument. |
| [Spin](QubitCapacity/Spin.lean) | Algebraic identities and signs for the two-spin obstruction, positive weights and three-spin moment equations at 17/25, and the decomposition of lengths into twos and threes. The representation argument and the sharper threshold for minimum size three are separate calculations. |
| [Three](QubitCapacity/Three.lean) | A strict three-site integer quadratic inequality and its transport to real arithmetic. Its relation to the physical power is also checked on every Pauli by [precision.py](../checks/goel/precision.py). |
| [Monogamy](QubitCapacity/Monogamy.lean) | A determinant identity for 16 amplitudes over commutative rings and the complex real-phase trace inequality. The skew-form decomposition, volume inequality and channel consequences are written proofs. |

The 4.19 run here used the pinned local Lean executable and existing compiled Mathlib imports, with warnings treated as errors. It was followed by the consumer test and the axiom audit. A description of a mathematical result outside the table is not a claim of Lean formalization. In particular the library does not decide the all-length solo inequality or the existence of a superactivating qubit pair.
