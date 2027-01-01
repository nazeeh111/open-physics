# Checking the results

From the repository root run

```sh
python3 -B problems/qubit-capacity/checks/run.py
```

The driver calls each check in an isolated interpreter and stops on the first error. It needs Python 3.11 or newer and the standard library. The expected last line is `All 18 finite checks passed.` The [recorded output](results.txt) includes the rational margins and the separate finite thresholds. These checks are local and require no network access.

| Check | Evidence |
|---|---|
| [rails.py](rails.py) | Rebuilds both erasure tests, verifies the Sylvester identities over rational quadratic extensions, and checks five noise values, including the sign at the target and endpoint. |
| [goel/three.py](goel/three.py), [goel/precision.py](goel/precision.py) | Check three-use lower bounds. The high-precision search uses decimal arithmetic for discovery and rational evaluation for the signs, including a negative control. |
| [parameters.py](parameters.py) | Verifies the rational estimates in the orientation argument for arbitrary tangents at a diagonal input. |
| [monogamy.py](monogamy.py) | Checks the determinant expansion behind the extension inequality for three qubits. |
| [symmetric.py](symmetric.py) | Tests the two- and three-spin constructions on a matrix unit basis. |
| [blocks.py](blocks.py) | Isolates the minimum-size-three threshold, checking the positive mixtures and the separating matrices. |
| [cloner.py](cloner.py) | Tests finite instances of the decrement, Choi sector and generating function identities in the asymptotic argument. |
| [large_spin.py](large_spin.py) | Reconstructs the 381 columns in [spin_columns.json](spin_columns.json). Integer elimination and rational back substitution give positive mixtures with exact zero residuals at sizes 8, 9, 14, 15, 17 and 18. |
| [ranktwo.py](ranktwo.py), [orbits.py](orbits.py) | Check finite identities and estimates used for the irreducible channels, the pair construction and mixtures of rearrangements. |
| [cut_spectra.py](cut_spectra.py) | Certifies the logarithmic bounds on the spectral and classical-site tests. |
| [predictors.py](predictors.py) | Checks the binomial comparison and degree restrictions for the specified observables. |
| [degree.py](degree.py) | Certifies the first five thresholds for the uniform partial-transpose criterion using exact linear systems and sign tests. It does not optimize over physical input states. |

## Flagged channels

The last four checks accompany the [paper on flagged loss](../flags/README.md). All use exact rational arithmetic.

| Check | Evidence |
|---|---|
| [flagged.py](flagged.py) | Two moment identities on all ordered matrix-unit pairs for seven parameter choices, three Sylvester equations at each point and reversed-order controls. |
| [reverse_flags.py](reverse_flags.py) | The reverse comparison through the cloning point, including the change of formula in dimensions three and four and mixed terms of the two independent observables. |
| [mixture.py](mixture.py) | A shared family of perturbations, 2,625 ordered products, 282 witness cases, and a qutrit mixture whose minimum cannot be decided at the two endpoints. |
| [pauli_flags.py](pauli_flags.py) | The anisotropic Pauli formula for 267 tuples, with a check of both odds at the requested depolarizing noise. |

## Beyond the standard-library checks

- [Operational Lean 4.35 check](goel/README.md) compiles against the pinned Goel development and checks the joint sign all the way to the cloning threshold.
- [Local Lean 4.19 library](../lean/README.md) lists the hypotheses retained by each theorem and the exact axiom audit.
- [New three-line certificate](strip/README.md) verifies the comparison at total error 0.2214489. The [transition check](../transition/README.md) supplies the other half of that proof and checks agreement between the two parameter sets.
- [Interval replay](osman/README.md) tests the many-repetition lower bound using external input data, C++20 and MPFR. Its large run is separate from the 18 checks.

The [paper](../paper/capacity.pdf) contains the general mathematical arguments. No finite negative search or finite list of passed checks establishes the missing solo sign.
