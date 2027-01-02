# Balanced polynomial factors with a common root and ordered endpoint ratios

Nazeeh Abdul-Hadi, January 2027

The [paper](weighted.pdf) determines a sharp cost of splitting a degree-dq polynomial into d factors of degree q. The cost is the product of their separate uniform norms on [0,1], divided by the norm of the whole polynomial, minimized over all assignments of the roots. An affine change gives the same ratio on any real interval. All numbers here refer to amplitudes before squaring.

## What is exact

Suppose that at least dq−p root occurrences are at a common site z. After reflecting the interval if needed, assume |z| ≥ |1−z|. Every other root w must satisfy

$$
 |w|\,|1-z|\le |1-w|\,|z|.
$$

The ratio compares the distances to the two endpoints. The common root can be complex. Each conjugate occurrence can independently be replaced by its conjugate without changing any cost.

| Range | Result |
| --- | --- |
| d ≥ 2, q ≥ 7, 1 ≤ p ≤ ⌊d/2⌋ | The exact worst value is the largest of p scalar scores. |
| d ≥ 2, q ≥ 512, 1 ≤ p ≤ d | The same formula holds up to d exceptions. A separate theorem requires fewer copies of a real common root. |
| One arbitrary root with all remaining roots in [1/2,1] | The exact one-exception value holds at every d,q ≥ 2, without a multiplicity requirement. |
| q = 2, with ordered endpoint ratios | A sequence at d = 9j, p = 4j disproves the general formula. |
| No order on the endpoint ratios | A rational polynomial at d = 64, q = 512, p = 32 exceeds the ordered worst value by a factor greater than 1.925. |

In the first two rows the common site also varies in the optimization. Section 2 obtains the score for each candidate count r from a weighted alternation problem. At the threshold Bᵣ it is Bᵣ raised to q(d−r). The corresponding polynomial has a real common site and r distinct simple exceptional zeros. Putting them into separate factors is optimal on the extremizers and gives the stated upper guarantee throughout the indicated class. The paper does not claim this rule always minimizes the cost of a particular nonextremal input.

At d = 64, q = 512 and p = 32 the unique maximizing count is **30**. The supplied rational witness has an optimal cost exceeding **6.72166 × 10⁶⁴**. Its ratio to the best two-site example exceeds **539.706**. The integer verifier also encloses the roots and contact points of the actual optimizer.

## How this fits with previous results

The [two-site formula](https://github.com/nazeeh111/open-physics/blob/71a484ad12f164005688b11e9f3ca9b0c0d71405/problems/parallel-qsp/tradeoffs/twosites/twosites.pdf) optimizes two locations and their multiplicities. Here three real locations already give a strictly larger lower bound at every d ≥ 4 and q ≥ 2. The log ratio between the weighted family with p = ⌊d/2⌋ and the full optimum at two sites grows linearly in d at each fixed q ≥ 2.

With h_d = ⌊d²/4⌋/d and both d and q growing, the weighted family's log value is

$$
 h_d\log q+\frac d4\log(8e)+o(d).
$$

The earlier [weighted potential game](https://github.com/nazeeh111/open-physics/blob/71a484ad12f164005688b11e9f3ca9b0c0d71405/problems/parallel-qsp/tradeoffs/game/game.pdf) gives a stronger **unrestricted** lower base of 66.43 by using both ends. The present base 8e is about 21.75. The main result here is exact optimization in the stated class. The general unrestricted optimum remains open.

## Reading guide

* Sections 1–6 give the sharp formula, its weighted scalar reduction, equality, bounds with fewer repeated roots and the free half-interval result.
* Sections 7–8 construct an explicit Jacobi derivative example within a factor of three and give uniform estimates for large counts.
* Section 9 compares to the complete two-site optimum and gives the exponential rate with a bounded log remainder. Section 10 quantifies the effect of allowing only h distinct exceptional sites. The exact match to the oriented class in this section uses q ≥ 512.
* Section 11 describes the certified solver and enclosures. Sections 12–14 give the counterexamples and open ranges.
* Appendix A verifies the inequalities at the threshold seven. Appendix B treats a separate two-factor question in which one first assigns all packets and may later combine them. Its objective differs from the product of all d separate norms.

## Reproduce the results

Use Python 3.11 or later with the standard library. Run these commands at the source directory, or in `anc` after unpacking the archive.

```sh
python3 -BSO software/replay.py --match
python3 -BSO software/check.py software/records/d64q512.json --roots 30
python3 -BSO software/check.py software/records/d20q911.json --all --cap 9
```

The first command regenerates the search rows, compares all expected outputs, and reconstructs the three numerical figures. Omit `--match` to use the stored rows. The other commands display an extremizer enclosure and a run with an exception cap. The original source directory and the archive have the same software contents.

The [solver notes](software/README.md) explain how to start a new search, save and reuse checkpoints, read the rational witnesses, and check the separate Jacobi construction. The bundled search covers counts through ⌊d/2⌋, widths 2 through 128, local degree at least 512 and total degree at most 2⁴². These are implementation limits. A search without a verified separating bracket gives no certificate.

| Files in `software` | Purpose |
| --- | --- |
| `find.py`, `check.py`, `study.py`, `records/` | Propose and independently verify eight examples. All 104 count rows, 972 exceptional roots, 240 direct rational residual tests and 15 invalid-record controls are included. |
| `explicit.py`, `explicit_check.py`, `verify_factor.py` | Check the explicit construction and Jacobi identities. Across these eight examples the explicit lower bounds are within a factor of 1.463 of the best weighted scores. |
| `three_site_check.py`, `eight.py` | Check 17 small three-site witnesses and the exact eight-root example in Section 9. |
| `seven.py`, `wide.py`, `outlier.py` | Verify the small polynomial tests, the larger parameter range and 144 real and complex outlier examples. |
| `counter.py`, `two.py` | Verify the finite counterexample, compare all 32 competing upper endpoints and check the size-two obstruction. |
| `plot.py`, `scores.py`, `poisson.py` | Generate the endpoint windows, count comparison and illustrative Poisson densities. Figure 1 is a schematic drawn in TeX. |

The numerical verifier uses integer arithmetic and outward enclosures. Search proposals and illustrative plots can use approximations. The finite comparisons and test examples supplement the continuous proofs. No complete formal verification is claimed.

## Source and PDF

The distribution includes `weighted.tex`, the remaining TeX sources and native TikZ figures, `weighted.pdf`, [the arXiv source archive](arxiv/weighted.tar.gz), `build.py`, and the [explicit file list](members.txt). From this directory run

```sh
python3 -BSO build.py --match
```

The build checks the listed files and ancillary directories, reads the archive back, and runs three pdfLaTeX passes on clean sources without shell escape. It rejects warnings, missing or unused TeX inputs, missing glyphs and bad boxes. With `--match` it also requires the archive and PDF bytes to agree with the current environment. The release was built with pdfTeX 1.40.29 in TeX Live 2026. TeX, font and compression versions can affect byte identity.

To rebuild the release files use `python3 -BSO build.py --write`. This requires the build from the archive and a second build with only the TeX files to agree. The archive puts the manuscript sources at the top level and the software and notes under `anc/`. To compile that archive run `pdflatex -no-shell-escape -halt-on-error weighted.tex` three times from its root. The build helper, manifest and generated release files stay outside the archive.
