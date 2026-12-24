# What the checks establish

The results are preprint claims. Mathematical arguments, formal proofs and executable certificates have different scopes. Independent readings were performed by AI reviewers in fresh contexts using bounded project snapshots. These were internal checks. There is no independent human peer review or experimental replication to report.

## Proof review

| Result | Checks and consequences |
| --- | --- |
| Reduction and the two-thread upper bound | Reviewed the quantifiers, multiplicities, padding, single-swap identity, downward displacement, Jensen count and constants. A separate Lean proof uses an exact maximum and omitted-root products. Neither proof assumes generic roots. |
| Prescribed loads | An early far-cell estimate omitted the motion of a descendant center. The proof now subtracts that motion explicitly before summing the harmonic remainders. The separate formal proof works on the unit circle. |
| Sharp cases | Checked the two-type extremizers, load slack and limiting constant. The singleton equivalent retains the factor $1/2$ from the monic Chebyshev normalization. The construction giving $K_2(T_{2m}^2)=3+2\sqrt2$ has a matching lower bound. |
| Fixed number of types | Two fresh readings checked the coalescing complex locations, divided differences, propagation of derivative bounds, contradiction at probes and summation of the discrepancies. This is an existence bound with constants depending on the type count and width. |
| Optimization | Checked the reduction, approximation state counts, gap from algebraic integrality, and dependence on the number of distinct columns. An example from review showed why the search in the fixed-type growth proof could miss every optimizer. It is now an [exact regression](profiles/discrepancy.json). The count algorithm covers all loads. The general integer cone result is invoked as a published preprint theorem. |
| Measurement model | Reviewed the cyclic trace with subnormalized outputs, including discarded runs. The gate check includes both signal projection and selector success, and averages the two walk phases. The Appendix E benchmark reports its own depth. |
| Separation results | Rechecked the finite dual inequalities, interpolation functionals, the all-degree tail proofs, the two-thread mixture caveat and the growing-width comparison. For the finite mixed comparison a separate calculation used a three-term recurrence and interval rounding at $10^{-108}$. Its lower bounds exceeded 133.65 and 325.98. The paper uses weaker rounded bounds. |
| Entropy design | Checked the formal-series comparison, loss from compression, cutoff bias and raw amplitude. The six high-degree examples have their own finite checks. No claim depends on having the unpublished November 2026 inputs. |

See [the paper](paper/direct.pdf) for statements and proofs and [the sources](PRIOR.md) for attribution. The [formal scope](lean/README.md) lists the seven checked declarations. The Lean build uses the pinned Lean 4.19.0 and mathlib revisions. Their axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. No admissions or extra axioms are used. The paper’s sharper lower constant, the fixed-type upper bound, complexity results, numerical code and fully general comparisons are outside those formal statements.

## Reproduction evidence

Run the commands in the [software guide](software/README.md). The checkpoints contain proposed data and witnesses. Acceptance is determined by recomputing the tests on readback. Provide the external polynomial and thread count to bind a proof to the intended problem.

- A fresh generation of all 22 direct results, sampled witnesses, expansions, compiled responses, rational gates and both CSVs matched the checked-in files byte for byte. A separate regeneration of the exchange certificates and their CSV matched as well.
- [The main replay](software/replay.py) reconstructs the targets, verifies every selected optimizer, checks four optimization certificates per row, reconstructs the circuit responses and tests 66 ideal spectra. It replays the four families of comparisons on the same polynomial within each row. The solver can also prove a relative guarantee without proving an exact winner.
- [Continuous-domain verification](software/verify.py) uses exact polynomial identities, disjoint isolating disks and subdivision with local power coefficients. A finite grid alone cannot upper-bound the norm. The [signed verifier](software/basis_check.py) separately checks the primal identity and all feasible dual constraints at the stated cap. The comparisons over all degrees have independent analytic certificates.
- [Approximation replay](software/approx_examples.py) compares five two-pass approximations with checked optima and verifies the endpoint example at $129/128$. [Multiplicity replay](software/profile_batch.py) covers five examples including the 858-profile case. A reviewer independently recovered its two winning columns $(26,25,9)$ and $(28,24,8)$.
- [Entropy replay](software/entropy_batch.py) checks all six filtered responses, the error budgets and the CSV. The ratio in `unrounded_run_ratio` precedes the separate ceiling operations. A failed test for a particular unary expansion has no implication about a different expansion.
- The tests include altered coefficients, mismatched widths, missing branches, inadequate precision, near-coincident roots, ties, changes to a gate, invalid dual certificates, swapped method labels, and interrupted searches. The shared reader rejects JSON decimal tokens, duplicate keys and a top-level `null`. These checks address cases in which a changed input was rounded, an external input was silently omitted or a purported baseline could have been substituted.

## Finite verification with Z-Factor

The finite cubic comparison was also run through Z-Factor with the objective, proposed result and evidence files in [checks/cubic](checks/cubic/). The verifier reconstructed the rational expansion, checked the common support and radical prices, and checked 107 dual inequalities through peak degree five. An altered amplitude fails. The graph argument for the remaining degrees is a separate proof.

~~~sh
python3 -BO checks/cubic/replay.py
~~~

The replay requires only the Python standard library. It reconstructs the input directory using the same [finite check](software/amplification.py) and [cubic witness](results/amplify-6-2-0.lp.json) used by the benchmark. It verifies the recorded evidence digests and checks both the accepted and altered proposals in a child process. Use `--stage DIRECTORY` for a fresh copy of these inputs. This reproduces the finite claim. External theorems retain their own proof obligations.

## Resource interpretation

No device was run. An ideal controlled involution, a signal projection, independent state copies and the specified measurement convention are assumed. Compilation checks for the 22 small cases prove approximation of the desired polynomial in that model. The separate entropy designs use additional control registers. The copy estimates exclude building the block encoding. The weighted proxy bounds a second moment times mean charge. It is neither measured latency nor a lower bound on all possible estimation strategies.
