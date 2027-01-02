# The cost of regrouping polynomial factors

[Paper](orders.pdf) · [LaTeX](orders.tex) · [Source archive](arxiv/orders.tar.gz) · [Finite Lean proofs](lean/README.md) · [Sparse-disk verifier](separation/README.md)

Choose a partition of the root occurrences of a degree-dq polynomial into d packets of size q. An observer can then join any p packets into one factor and take the rest as another. The cost is the product of their uniform norms on a real interval divided by the norm of the original polynomial.

Theorem 1.1 gives the leading logarithmic cost, in the worst case after optimal allocation, for 1 ≤ p ≤ d/2 as dq/p tends to infinity. One allocation works at every size. Its log upper bound has leading terms

    p(1 − p/d) log q + 2p log(d/p).

Theorem 1.2 gives a simultaneous estimate for any later grouping. If the sizes are p₀, p₁, … with p₀ largest, use r = d − p₀ and κ = (d² − Σ pⱼ²)/(2d). The estimate is (κ + εr) log q + 2r log(d/r) + Cε r for any ε > 0, with Cε independent of all degrees. It is asymptotically sharp when r/d tends to zero.

* Corollary 1.3 permits two test points selected after the initial assignment. The exact leading power as q grows is ⌊d²/4⌋/d.
* Section 2 solves a scaled Chebyshev family for every integer q ≥ 2 and every selection size. For sparse selections Section 2.3 improves the lower constant by calibrating the interval. The second-order loss is established for this family only.
* Sections 3–5 give the finite comparison, separation algorithm and proof for arbitrary widths. Section 6 treats prescribed rational shares at degrees beyond multiples of the period.
* Sections 7–11 prove the cycle estimate and its extension to a sampled list of roots. The analytic input is [The sharp degree exponent for balanced polynomial factors on an interval, revision 71a484ad](https://github.com/nazeeh111/open-physics/blob/71a484ad12f164005688b11e9f3ca9b0c0d71405/problems/parallel-qsp/paper/circles.tex).
* Section 12 gives the scope of the computations. The directory contains reproducible mathematical examples and certificate checks. The analytically sharp general construction uses compactness and has no implementation here.

Taking a new norm after multiplying each group is essential. The exponent for two tests alone does not determine the cost when every packet has its own maximizer. The direct measurement estimate assumes normalized products can be implemented. No general lower bound on circuit queries or trials follows.

## Reproduce the examples

Use Python 3.11 or 3.12 with its standard library. Run the following here, or from `anc` in the extracted archive.

```sh
python3 -BS software/example.py
python3 -BS software/schedule.py 3 2 1
python3 -BS software/schedule.py 3 2 1 --prefix 0 2 0
python3 -BS separation/verify.py separation/cases/mixed1024.json separation/certificates/mixed1024.json
python3 -BS software/replay.py
```

The replay recomputes all numerical results, solves every separation case again, checks the saved certificates and exercises negative controls. It stops on an error or any change in the saved output. Individual tests can be rerun separately and compared to the sibling text files. Lean runs separately.

### The degree-36 example

With 12 packets of size three and four scaled Chebyshev roots, separate these four roots and fill the remaining slots with the repeated root. This allocation is optimal simultaneously for all six selection sizes. The maximum at p = 4 is between 9246.085280 and 9246.085281. The script prints integer millionths rounded outward. In addition to the formula it checks the full interval by Bernstein subdivision and compares all marker placements up to packet permutation.

### Choosing a word

The schedule command takes the positive letter multiplicities in one period. The optional prefix gives the counts at a time equal to their sum, strictly below the period. Output labels start at zero. Divide each `scaled_delays` entry and the `scaled_sum` by the period. In the two examples the optimal sums of delays are 7/6 and 3/2. The deadline search is exact on the finite grid and can be expensive for long periods. It optimizes the coefficient in the word bound. It does not optimize polynomial roots.

### The allocation verifier

The [separation directory](separation/README.md) supplies an exact constructor for the preliminary division into lists, written independently of the norm calculations. Its JSON points give a real part and a **squared** imaginary part after conversion to [0, 1]. The mixed input has 1,024 occurrences. The verifier covers real disk centres and all dyadic scales. It certifies that each of the six absolute moment discrepancies is at most four on that example. The reference inventories and original digests are recorded in [sources.csv](separation/sources.csv).

## What each check covers

| File under `software` | Scope |
| --- | --- |
| `example.py`, `bernstein.py` | Marker isolation and direct interval bounds, with exact enumeration of small instances |
| `calibration.py` | Rational brackets for the sparse marker scale, including a failing smaller scale |
| `groups.py` | Sharp finite tables, independent group maximizers, mixed list widths and the largest-group comparison |
| `regroup.py` | Small disk allocations, spacings, ties, moment errors and an adverse collection of Chebyshev roots |
| `words.py`, `criteria.py`, `schedule.py` | Cyclic shifts, residue degrees, exact deadline solver and comparison with explicit enumeration |
| `rounding.py` | Moment-preserving and integral rounding moves |
| `ambient.py`, `chord.py` | Sparse-list counterexample, finite contrast tests and numerical constants for the comparison of two potentials |

The [Lean supplement](lean/README.md) uses Lean 4.19.0 with mathlib v4.19.0. From `lean` with a prepared mathlib, run `lake env python3 -BSO audit.py`. This rebuilds the finite comparison, checks all 116 declared dependency sets and requires rejection of a false value. It assumes the edge inequalities and the norm majorants. It does not formalize the analytic proof or the existence of the desired root allocation.

## Build the paper

In an extracted archive run `pdflatex -no-shell-escape -halt-on-error orders.tex` three times. The figures are native TeX graphics. The archive includes all supporting programs and certificates in `anc`.

With the full project files, `python3 -B build.py --match` checks the archive, compiles its contents in a clean directory and compares the PDF bytes. To regenerate after a deliberate source change use `python3 -B build.py --write` with the reviewed manifest in `members.txt`. This compares separate builds from the archive and from the TeX inputs alone before writing either output. The matched environment used Python 3.12 and TeX Live 2026. Different distributions can change the PDF bytes.
