# Lean scope

The development uses Lean 4.19.0 with the mathlib revision recorded in `lake-manifest.json`. Run these commands in this directory. The cache step is optional when the dependencies have already been built.

```sh
lake exe cache get
lake build Cloning
lake env lean -DwarningAsError=true Acceptance.lean
```

[Acceptance.lean](Acceptance.lean) imports the library as a consumer. It constructs the positive eigenvector of the three-class quotient, combines the trace and mixed-form estimates, and applies the residual theorem at the printed constants. [axioms.txt](axioms.txt) records the output of its 53 axiom queries. The only dependencies reported are subsets of `propext`, `Classical.choice` and `Quot.sound`. There are no admissions or new axioms.

| Module | What the kernel checks |
| --- | --- |
| [Cubic](Cloning/Cubic.lean) | A root in the stated interval, maximality, the shift, the quotient, the resolvent polynomial, and the scalar inequalities |
| [Permutation](Cloning/Permutation.lean) | The two finite pullback permutations, the normalized partial trace pattern and the three class sums on every one of 64 rows |
| [Private](Cloning/Private.lean) | The 16 rows for trivial private registers, the reduced quotient, the two scalar majorants and the one-sided numerical comparison |
| [Estimates](Cloning/Estimates.lean) | Inner-product inequalities, transfer of projection loss and addition of the trace estimates |
| [Pauli](Cloning/Pauli.lean) | Lemma 4.1 from norm preservation of the four signed sums, self-adjointness and anticommutation of terms on different axes |
| [Resolvent](Cloning/Resolvent.lean) | The finite-dimensional resolvent argument from symmetry, the norm cap and the moment and trace bounds, including the final quadratic form |
| [Joint](Cloning/Joint.lean) | The $9/16$ estimate from the single Bell contractions under commutation, the overlap interval from the angle constraint, and both commutator thresholds, including the bound on the two unit vectors |
| [Blocks](Cloning/Blocks.lean) | The cubic inverse entries and endpoint square, cancellation under an isometry, the finite positive-part test, summation of the local gap and the final estimate $50190\,\varepsilon^2$ |
| [Clifford](Cloning/Clifford.lean) | The parity encoding and all 64 physical rows, the 16 entries of the exceptional component, the largest quartic root and positive eigenvectors for both quotients |
| [Translations](Cloning/Translations.lean) | The quadratic-form estimate from a positive row certificate and the lower threshold on commutation errors |
| [Variational](Cloning/Variational.lean) | A scalar limiting sign lemma, the self-contained bound using the input cost, the residual inequality at the printed integers and strict comparisons |
| [Schmidt](Cloning/Schmidt.lean) | The weighted norm and Gram entry bounds, reshuffling of two factorizations, the two slice tests, the transposed quadratic form, the pairwise ratio inequality and the strict numerical margins |
| [Bounds](Cloning/Bounds.lean) | The residual estimate from an abstract integer expansion, and strict comparisons with Patel’s upper bound |

The norms and quadratic forms are over real inner product spaces. The paper passes from a complex space by taking the real part of its inner product.

**Boundary of the formalization.** The reduction of arbitrary quantum channels to unitaries, the tensor contractions, the origin of the Pauli identities and moment estimates, the rank argument and the perturbation theorem have written proofs. The angle inequality and identification of projected unit vectors in [Fixing one player](../paper/fixed.pdf) are also supplied by the paper. The Lean proof of the vector threshold uses two nonnegative squared norms with rational coefficient $3/16$. The fixed-channel SDP, trace-norm characterization and two-way array reduction have written proofs. The executable permutation checks certify integer tables. Their interpretation as Bell insertions is in the paper. The [Python verifier](../certificate/verify.py) checks the group-algebra expansion with exact arithmetic. Lean takes that expansion as a hypothesis and verifies its numerical consequence. For [block permutations](../paper/blocks.pdf), the construction of the pairings, the local spectral bound and the stationarity calculation are external. The [finite checker](../checks/blocks.py) works over the cubic field. For [Clifford responses](../paper/clifford.pdf), the rank and compression arguments, derivation of the translation matrices and perturbation construction are in the paper. The [table enumeration](../checks/translations.cpp) is separate. For [the variational improvement](../paper/variational.pdf), Lean assumes the limiting inequality, input norm bound and numerical coefficient identity. The two executable expansions check the latter with exact arithmetic. For [Schmidt spectra](../paper/schmidt.pdf), Lean proves the coordinate inequalities for arbitrary finite index sets and checks the consequence of both exact residual records. The reductions to the arrays, symmetrization, derivation of the positive matrices, the two finite coefficient expansions and semidefinite duality are outside the formalization. The library contains no theorem asserting the exact unrestricted optimum.
