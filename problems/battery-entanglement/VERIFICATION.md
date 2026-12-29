# Verification record

The mathematical claims, model and proof of each bound are in the [manuscript](paper/initial.pdf). This record separates the proof obligations from the tests used to find mistakes.

## What the evidence establishes

| Evidence | Scope |
| --- | --- |
| Analytic derivations | The matching product ceiling and relative entropy formula for all uniform sizes, entropy rates, preparation bounds, Hamiltonian reductions, time and power orders, and the constructions. The random Pauli estimates are existence proofs. |
| Integer certificates | Appendix B’s strict one-eighth-bit error and ordered-weight result through 14 directions, and Appendix F’s finite ranges for the regularized Rains comparison. See the independent replay below. |
| Lean 4 | `InitialPower.matching_product_max` is an `IsGreatest` statement. It bounds every ground product and constructs one attaining the exact result for each parity, starting from the abstract operator relations. The graph realization, dynamics, general mixed states and other theorems remain outside this formalization. |
| Matrix and scalar calculations | Check predictions against direct Hamiltonian evolution, finite-volume sign and energy sectors, weighted optima, code embeddings, ground-state spectra, and autonomous clocks. These are tests at specified sizes. Sampled large-size tests do not replace proofs. |
| Internal reviews | Separate derivations and attempts to disprove the statements, including checks of the supplied draft and prior work. These are internal checks. There has been no external peer review. |

All entropy numbers in the calculator, examples and guide are in bits. The manuscript uses natural logarithms except where it explicitly switches to bits.

## Replays

Run in this folder. `-O` disables Python assertions. The executable checks raise explicit exceptions on failed conditions. `-B` avoids cache files.

```sh
python3 -OB -Werror checks/verify.py --figure --paper
python3 -OB -Werror checks/guide.py --match
```

The first command runs 44 mathematical modules in fresh interpreters, compares every row of the table and every cost coordinate of Figure 1 with the current model, runs the JavaScript tests and compiles a clean copy of the archived manuscript. Drop `--figure` to omit Node and `--paper` to omit pdfLaTeX. The second command is optional and uses ReportLab. For a strict binary comparison of the manuscript, replace `--paper` with `--match`. TeX distributions and compression libraries can give different bytes for equivalent content.

The primary replay environment used CPython 3.12.16 with NumPy 2.3.5, ReportLab 4.4.10, Node 24.14.0 and pdfTeX 1.40.29 from TeX Live 2026. The archive writer used zlib 1.2.12. The additional mathematical replay used CPython 3.13.2 and NumPy 2.5.2. The single-thread settings for numerical libraries are in [verify.py](checks/verify.py). The [Lean instructions](lean/README.md) cover the separate Lean 4.19.0 project and pinned mathlib revision. The local clean build used those dependencies from an existing cache. The axiom audit checked 26 declarations and found only `propext`, `Classical.choice` and `Quot.sound`.

### Independent certification of the displayed prices

An additional check, `python3 -OB -Werror checks/certified_cost.py --check`, recomputes all 95 minimum relative-entropy prices in `examples.csv` without importing the cost calculator. It proves the eight-place rounding of both minimum-cost columns and brackets the four-bit inverse at 32 edges between 0.45391891105 and 0.45391891115. This optional check is separate from the 44 modules.

It uses a rational change of variable in the uniform sign formula. The stationary equation becomes a monotone ratio of polynomials with integer coefficients. The verifier brackets the root, rounding every power outward on a binary grid. It bounds the logarithm by an odd-power series and a geometric remainder. At the endpoints it uses the exact optimum or a one-sided trial bound. The benchmark uses integer square-root bounds. Near the product threshold a convex chord controls the cost. No double-precision logarithm or optimizer enters the certificate.

### The three proof certificates

```sh
python3 -OB -Werror checks/certificates.py
```

The same scripts and the decompressed integer witness table are in the `anc` subdirectory of the [standalone source archive](paper/arxiv/initial.tar.gz). From its extracted root run `python3 -OB -Werror anc/certificates.py`. This version is tested independently of the surrounding project. Only `proof14.py` requires NumPy. No solver, network or random search is part of acceptance.

* `eighth.py` covers 1,253 boxes by outward integer bounds. The counts at depths zero through five are 254, 71, 189, 446, 200 and 93.
* `proof14.py` checks 16,384 coefficients against 2,080 sign classes. There are 880 pointwise certificates and 15,504 nontrivial identities, of which nine use the projected inequalities. The 7,809 stored records exploit symmetry. All coefficients and sign classes are covered. The certifying arithmetic uses bounded integer operations.
* `odd_benchmark.py` checks 206,535 coefficient inequalities at the small odd sizes and the quartic-moment range through 335. The remaining sizes follow from the analytic estimates in Appendix F. This extra finite check concerns the Rains bound. The ordinary relative entropy curve at uniform weights is independent of it.

### Concrete discriminating checks

| Test | Outcome |
| --- | --- |
| Physical six- and fifteen-spin graphs | Both auxiliary parities give product fractions $1$ and $5/9$. The coherent product example at $m=3$ reaches $2\sqrt6$, which exceeds the ground-product ceiling. |
| Cost model | At $m=32$, reaching $w=1/4$ costs about 1.383169456 bits. At $m=6$ and $w=8/9$, the pure minimum is about 1.607295 and the formation minimum about 1.603759 bits. |
| Nonuniform and finite spectra | Tilted sign counts are compared with direct enumeration. The small-spinor check tests all four pairs of chiralities and the diagonal subtraction in the rectangle estimate. |
| Distinct entanglement measures | The $m=5$ Rains example at $249/265$ tests a strict gap. A separate unequal-weight test gives a PPT improvement of $1/96$. |
| Direct Pauli pulse | The random-sign check includes all 65,536 four-word samples via permutation classes. Removing the transpose destroys the selected transition in the negative controls. |
| Array ground energy | The checker includes 202 small-array sectors, 142,920 integer recurrence cases and the aspect ratio $d=2,m=40$. At $d=2,m=4$ omitting the excitation penalty gives a lower competing sector. |
| Reused register | A direct ordered-basis calculation at $d=2,m=40$ gives an energy gain of 19.10528042. Small full trajectories are compared with a counting calculation. Larger instances use that calculation. |
| Disjoint cells | The tests include 29,524 words, two-cell commutator and partial transpose identities, 64 grid sectors and direct evolution with a drive touching different site types. |
| Plots | 95 CSV rows and 80 manuscript coordinates are checked. Node tests 4,221 targets and exercises the interactive figure’s controls and drawing code at two widths using a simulated document. Browser rendering was not independently inspected. |

A finite example can be outside the asymptotic theorem's guaranteed range. Its purpose in that case is to check identities, constants or failure modes. The scripted large-system formulas do not simulate all physical qubits.
