# How much of seven-qubit space can two-site errors reach?

[Paper](spectrum.pdf) · [LaTeX](spectrum.tex) · [Source archive](arxiv/spectrum.tar.gz) · [Exact checks](checks/README.md) · [Lean coverage](../lean/README.md#pair-spectrum)

**At least 126 of the 128 dimensions.** Start with a hypothetical three-dimensional code correcting every one-qubit error. Include the code and its spin reversal. Apply the 189 two-site Pauli strings to both. All these vectors together must span either 126 or 128 dimensions.

This is a necessary condition. [Whether the code exists](https://qiqc-op.com/problem/op_4765bc6f2ac91d46/) remains open.

## How the measurement turns into a matrix

A weight-two Pauli acts on a pair of sites and as the identity elsewhere. Each of the 21 pairs gives nine choices of axes. Every encoded state has the same mean $r_E$ for a given choice. Write those measurements as one matrix

$$H=3I+\sum_{\operatorname{wt}(E)=2} r_E E.$$

Spin reversal conjugates a vector and applies Pauli $Y$ on each qubit. The [operator identity](spectrum.pdf#page=3) writes $H$ as a sum of positive matrices. Its range is exactly the span described above. The directions the span misses are the vectors in its kernel.

| If the span reaches | What the eigenvalues show |
| --- | --- |
| All 128 dimensions | The smallest eigenvalue is positive. The third exceeds $1/16$. |
| Exactly 126 dimensions | The first two eigenvalues vanish. All the others exceed $1/8$. |

[Figure 1](spectrum.pdf#page=2) shows the two bounds. Spin reversal pairs all the eigenvalues, even if some pairs have identical values.

## What would a missing vector look like?

Take a unit vector orthogonal to this span. It would be outside the code. Its own squared weight-two means must sum to more than **15.46**. It cannot split into a state on three sites times a state on the other four, for any choice of the triple. The factors can themselves be entangled.

The [edge diagram](spectrum.pdf#page=5) shows how the proof divides the 21 pairs.

| Pair locations | Pairs | Pauli strings | Contribution the product would require |
| --- | ---: | ---: | ---: |
| Both in the triple | 3 | 27 | $-1$ |
| Across the cut or within the other four | 18 | 162 | $-2$ |

A contribution is the sum of products of the code means and the proposed vector's means. To get $-2$, the product of the two sums of squares would have to be at least **4**. The [two bounds on the same quantity](spectrum.pdf#page=7) put it below **3.93**. The proof treats sites with pure one-qubit reductions separately.

A missing vector also cannot obey three parity checks on disjoint pairs or four independent commuting Pauli checks of any weights. This holds after a change of basis at each site. The [parity diagram](spectrum.pdf#page=9) and [binary support table](spectrum.pdf#page=12) explain the case split.

## Reproduction

From this directory, with Python 3.10 or later, the two independent calculations use the standard library.

~~~sh
python3 -IB checks/verify.py
python3 -IB audit/pauli.py
python3 -IB checks/controls.py --mutations
~~~

The [verification guide](checks/README.md) gives the integers to expect. The [certificate derivation](spectrum.pdf#page=14) explains the common average and why symmetry of the code is unnecessary. The [integer reduction](spectrum.pdf#page=17) explains how the three data files prove the inequalities.

To compile the extracted source archive with pdfLaTeX and run both calculations, use

~~~sh
python3 -IB checks/bundle.py --replay --audit
~~~

Add `--match` to require identical PDF bytes with the same TeX installation. To compile the archive manually, extract it to an empty directory, run `pdflatex spectrum.tex` three times and use the commands above from `anc` for the arithmetic.

## Why this does not settle the code question

A pure code would have all 210 tested means zero. Its matrix would be $3I$, with no missing directions at all. A solution with nonzero means might also reach every direction. A complete answer still requires an exact encoder or an obstruction covering both cases.
