# Reproducing the qubit–qutrit proof

[Paper](../../paper/cover.pdf) · [LaTeX](../../paper/cover.tex) · [Standalone source archive](../../paper/arxiv/cover.tar.gz) · [Manifest](inputs.sha256) · [Lean 4 scope](../../lean/Cover.md) · [Prior results](../../PRIOR.md)

Theorems 1.1 and 1.2 apply to every density operator on $\mathbb C^2\otimes\mathbb C^3$ for two separate measurement settings. Within each party the two rank-one projective bases must be mutually unbiased. The paper proves the reductions to scalar and matrix inequalities. The archive checks the finite parts of those proofs using integers and outward rational enclosures.

The [replay tables](replay-tables/README.md) give one line for each of the 1,753 rectangles. The [comparison program](replay-tables/compare.py) checks every endpoint, digest and count, then repeats the coverage calculation. The [arithmetic driver](replay-tables/ledger.py) regenerates the records from the source archive.

## Run the checks

Use Python 3.10 or later and a C++20 compiler supporting signed 128-bit integers and `-ftrapv`. The default is `c++`. Set `CXX` to a compiler executable to override it. The programs use the Python and C++ standard libraries. No optimizer, third-party numerical package, network access or saved solver state is needed.

From `problems/cqc-2x3` in a checkout, run

```sh
python3 -IBu checks/cover/verify.py --lean-data --replay --jobs 3
```

The driver checks every archive member against its working copy and SHA-256 digest, compares the two generated Lean data files byte for byte, then runs the mathematics from a new extraction. Success requires exit code zero and the final message `All mathematical checks completed successfully.` One to eight interval workers are supported. Increasing this number does not change the proof tests. The Gram stage precedes the parallel interval stage. Use `--build` to add the PDF build or `--compare` to require identical PDF bytes on the same TeX installation.

For the standalone archive, unpack into an empty directory. From the directory containing `cover.tex`, run

```sh
(cd anc && python3 -IBu replay.py --jobs 3)
pdflatex -no-shell-escape -halt-on-error cover.tex
pdflatex -no-shell-escape -halt-on-error cover.tex
pdflatex -no-shell-escape -halt-on-error cover.tex
```

The archive has one LaTeX file and 125 ancillary files. All three figures are typeset in the source. The PDF build uses AMS classes, Latin Modern, TikZ, microtype and hyperref. The proof calculations and typesetting are separate. Rebuilding the PDF alone checks no mathematical inequality.

## What is certified

Let $G=(\ln 2)G_2$ be quantum mutual information minus the two measured mutual informations, in nats. Order the absolute qubit means as $0\le x\le z$. The conditional mean variances are $a^2$ and $b^2$, respectively. In the main proof a rectangle limits $x,z$ only. The scalar tests in Section 6 apply to the entire disk of possible conditional means. The matrix comparisons apply to all centered qutrit scores in the indicated spectral ranges.

| Argument in the paper | Check and evidence |
|---|---|
| Appendix A | [auxiliary.py](auxiliary.py) checks convexity estimates, including the subdivision into 1,381 squares of total area one. |
| Appendix B | [small_scalar.py](small_scalar.py) checks the scalar bounds. [small.py](small.py) verifies ten comparisons, each with 5,115 coefficient positions and four positive semidefinite matrices of rank 64. A zero pivot is allowed only with its entire remaining row zero. |
| Appendix C | [cap.py](cap.py) includes the six outer intervals. [endpoints.py](endpoints.py) checks the two endpoint identities, each with seven positive blocks. |
| Sections 4–7 | [grams.py](grams.py) expands all 77 main identities in Weyl coordinates, checks cancellation including the centering conditions, and proves positivity for 671 matrix blocks. All 232,507 grouped coefficient differences are zero. |
| Section 8 | [replay.py](replay.py) passes the same checked coefficients and bounds to [cover.cpp](cover.cpp). The 26 files in [tiles](tiles) provide the rectangle endpoints and rational parameters. [matrices.hpp](matrices.hpp) and [disk.hpp](disk.hpp) check the matrix and scalar implications. |
| Coverage | [domain.py](domain.py) uses 250 horizontal slabs. In 121 the rectangles reach the diagonal and in 129 the strict tangent condition applies beyond the chain. [vertical.py](vertical.py) checks in the other direction with 421 strips and 419 integral signs. |
| Quantitative bound | [margin.py](margin.py) verifies the 129 shifted supporting corners and $h\le1/5$ on the 280 rectangles of type T. The choices $10^{-8},10^{-9},10^{-10},10^{-11}$ occur 113, 8, 5 and 3 times. |

The interval implementation in [interval.hpp](interval.hpp) uses fixed-point endpoints in units of $2^{-43}$. Section 8.2 gives the product and inversion errors and the bounds before narrowing. Floating-point estimates can suggest a truncation length, split or tangent. Each accepted inequality uses a checked rational value and a remainder bound. Both children of a split must pass. No tolerance converts an unresolved interval into a success.

The complete reference run with Apple Clang 21 produced these counts. The number of subdivisions is a diagnostic. Other compilers may choose different subdivisions.

| Tests | Rectangles | Terminal boxes | Conditional intervals visited |
|---|---:|---:|---:|
| B, two bounded scores | 992 | 4,287 | 1,855,906 |
| U, one scaled score | 481 | 819 | 123,058 |
| T, one disk estimate | 280 | 494 | 61,596 |
| **Total** | **1,753** | **5,600** | **2,040,560** |

At positive means the three tests give $4G\ge10^{-8}(a^2+b^2)$, $4G\ge10^{-8}(a^2+x^2 b^2)$, and $2(1+h)G\ge10^{-6}(a^2+x^2b^2)$, respectively. The strict supporting corners give the remaining region by Proposition 3.1 and Lemma 8.2. The two limiting estimates are (46) and Theorem C.1. Section 1.3 and the end of Section 8.5 explain the boundary limits. Section 9 proves necessity and sufficiency of the equality cases at the original rank.

There is also a way to see strictness for two biased means without the quantitative refinement in Section 8.5. In a rectangle or either limiting region, a zero gap forces both variances to vanish. Each measured binary law is then independent of the matched qutrit outcome on positive columns. On the remaining region apply strict support in Proposition 3.1 to (7) in both orders for the same conclusion. Zero gap would thus imply zero quantum mutual information, hence a product. The proof on the axes is separate.

## Independent checks and controls

Run the supplementary checks from the research checkout with

```sh
python3 -IBu checks/cover/recheck/run.py
```

- [geometry.py](recheck/geometry.py) separates open cells, edges and vertices at all rectangle endpoints. It accounts for 338,984 feasible cells, of which 314,648 have a rectangle and 24,336 use the plane. It checks 5,421 references in the Lean chains, using all 1,753 distinct rectangles. An inward shift by one unit of $10^{-8}$ exposes a previously covered point.
- [audit.py](recheck/audit.py) and [compare.py](recheck/compare.py) reproduce all 516 candidate displacement tests and 280 upper estimates for the last family. The least certified $\eta m$ among selected displacements exceeds $2.2170\times10^{-14}$. [singular.py](recheck/singular.py) tests limiting configurations and rejects use of an unsupported tangent.
- [direct.py](recheck/direct.py), [center.py](recheck/center.py) and [matrices.py](recheck/matrices.py) make separate exact matrix substitutions in $\mathbb Q(\exp(2\pi i/3))$. They test all 77 main identities at a full-rank example, singular representatives, centering multipliers, all ten small comparisons and both endpoints. These are diagnostic evaluations. The polynomial identities for arbitrary inputs are checked by coefficient comparison above.
- [equality.py](recheck/equality.py) exponentiates rational entropy differences exactly. Cases include two singular states with identical Born tables and different gaps, a pure marginal and coherent records. [three.py](recheck/three.py) tests the final qutrit implication by exact linear elimination on 729 score pairs. Its two-dimensional Pauli control fails that implication as expected. The universal matrix argument is also [proved in Lean](../../lean/CQC/CoverAnticommutation.lean).
- [reconstruction.py](recheck/reconstruction.py) compares the off-diagonal block and tensor formulas in complex frames. It detects four incorrect skew coefficients and verifies eight record examples in both orientations, plus the case of a nonzero score supported only on the kernel.

For an additional interval replay use Clang with undefined-behavior traps. This second driver separately reads and encodes the certificate data in batches of at most six and uses the same C++ mathematics. Add `--sample` to check just one batch per family.

```sh
CXX=clang++ python3 -IBu checks/cover/recheck/instrument.py --jobs 2
```

The main replay includes [controls.py](controls.py). It rejects a one-unit coefficient error, a negative pivot, a missing interval, inadmissible weights, a truncated stream and trailing input. [identities.py](identities.py) exercises series identities at axes and repeated arguments. [examples.py](examples.py) verifies actual states at ranks one through six using exact amplitudes up to normalization, including the partial traces, unitaries, squared overlaps and probability tables. It omits zero masses exactly and encloses the entropy changes from a weight of $2^{-100}$ as described in Section 10.

Separate Codex reviews checked the analytic reductions, both orders of the matrix estimate, coefficient conventions, coverage and equality. Their tests informed these supplementary scripts. The argument in Section 9 treats the equality cases without assuming full rank. The proof is computer-assisted and has not been externally peer reviewed. The companion formalization identifies the precise hypotheses that remain outside Lean.

## Checking the figures

The [figure check](recheck/figures.py) reconstructs both probability tables, the 91 points on the gap curve and the values printed in the [guide](../../paper/reader.pdf). It checks the colored regions in all 250 slabs against the rectangle data. It also recovers the 13 adjoining intervals in Figure 3 directly from group T02. The plot coordinates are rounded for display. The sign in the worked example follows from the exact comparison $6912>6250$.

Run from the problem directory in the repository.

~~~sh
python3 -IB checks/cover/recheck/figures.py
~~~

## File identity

```text
4ea6da31ec4111851648ff85a7ea9c62d73b19fe5d16c39ff1758b0790875403  paper/cover.pdf
cbef39fdc2a744657f2a350b0c2016e3f284a10bdeaa6967d91f925099e8b33f  paper/cover.tex
e177a18bc7214b4d30e40fca73ab5c5b2758905772f7ace22f58ca3545bee4bf  paper/arxiv/cover.tar.gz
88f7405c999766c9b365189d5a4925111f2ddf453e166cfe3fb553d7b4f4c698  checks/cover/inputs.sha256
```
