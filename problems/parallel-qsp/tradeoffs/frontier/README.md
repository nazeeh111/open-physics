# Many balanced factors of polynomials with complex roots

The project includes `frontier.pdf` and the arXiv source bundle `arxiv/frontier.tar.gz`. The proof concerns the minimum product of uniform norms when every factor receives either floor(n/k) or ceil(n/k) roots. It allows arbitrary complex roots, including repeated and conjugate locations.

For fixed k the upper exponent is Bₖ = [c(c−1)/4 + c(k−c)]/k with c = ceil(2(k−1)/3). When both the width k and local degree q increase, the upper coefficient of k log q is 1/3 and the known lower coefficient is 1/4. At k=2 the exponent 1/2 is already known. The unrestricted optimum above two factors and the sharp joint coefficient remain open.

## Reading guide

* Section 1 states the bounds and relates them to exact direct parallel quantum signal processing. It also works through a degree-six polynomial whose optimal squared norm ratio at width three is 729/64.
* Sections 2–8 establish the vector counting and the extra correction using real crossings between circles. Arbitrarily small fractional changes on each free list suffice to bound this discrepancy in the minimax comparison.
* Sections 9–11 estimate the logarithmic derivative, convert the common fractional coloring into integer assignments and derive a bound depending on endpoint clearance.
* Sections 12–17 reduce the combined endpoint cost. Either the class of roots preferring an endpoint acts as a common weight in the two testing laws, or a common band of order-one circles permits an integer change of counts.
* Section 18 shows how to use the log loss ℒ of the split into individual linear factors, computed before allocating any root. When 1+ℒ/k grows more slowly than every power of q, the sharp joint coefficient is 1/4. The same restriction at fixed k gives sharp power ⌊k²/4⌋/k.
* Section 19 proves one bound for all widths using the effective count Z, the sum of (1+|z|)⁻² over root occurrences on the scale of [−1,1]. For any ε>0 the upper bound is C(ε)ᵏ (1+Z/k)^(Bₖ + εk). In particular, if k and the allowed effective count per factor both grow, the same interval from one quarter to one third applies to the leading logarithmic coefficient. The [two-factor compression and small-count bounds](https://github.com/nazeeh111/open-physics/tree/b53ab2c03c421d3f387a01065983f393c4e80ebb/problems/parallel-qsp/tradeoffs/compression) give the comparison at small counts.
* Section 20 combines both estimates with the minimum distance of the zeros to either endpoint. Figure 5 shows the resulting upper bound.

The proof uses compactness. No efficient procedure or useful numerical constant for the upper bound follows from the proof. The measurement consequence uses a sufficient range estimate for the direct protocol with the specified factorization. There is no general lower bound on measurement or quantum query complexity.

## Inputs and attribution

The analytic inputs are the independently readable preprints at [revision 71a484ad](https://github.com/nazeeh111/open-physics/tree/71a484ad12f164005688b11e9f3ca9b0c0d71405/problems/parallel-qsp). The manuscript gives the statements and points of use, including the theorem numbers and the extra hypotheses needed in each application.

* [The sharp degree exponent for balanced polynomial factors on an interval](https://github.com/nazeeh111/open-physics/blob/71a484ad12f164005688b11e9f3ca9b0c0d71405/problems/parallel-qsp/paper/circles.pdf) supplies the two-factor result, the reference lemma, derivative sampling, weak integral estimates, contact classification, interval construction and feedback.
* [Many balanced factors of polynomials with real roots](https://github.com/nazeeh111/open-physics/blob/71a484ad12f164005688b11e9f3ca9b0c0d71405/problems/parallel-qsp/tradeoffs/manyreal/manyreal.pdf) gives the real-root result, simplex, endpoint envelopes and rounding of an endpoint shift.
* The lower example, arbitrary-degree cut lemma, local change of two units, singular integral estimates and quantum protocol are identified separately in the bibliography.

## Reproduce the checks

Use Python 3.11 or newer. These commands run from the project directory. For the unpacked source archive, change into `anc` first.

```sh
for test in six checks budgets figures pressure
do
    python3 -BSO "software/$test.py" | diff -u "software/$test.txt" - || exit 1
done
```

All scripts use only the standard library. They raise errors explicitly, including with optimization enabled. The recorded text uses the fixed pseudorandom seeds embedded in each program. None of these checks replaces an analytic proof.

| Program | Checks |
| --- | --- |
| `six.py` | Enumerates every balanced partition of six labeled roots at widths 1, 2, 3 and 6. Reconstructs the squared polynomial by exact convolution. Computes continuous squared norms by stationary points in the variable u. |
| `checks.py` | Tests the count induction, regional gap identity, rounding of endpoint transfers, and six compressed complex inventories with degrees up to 1,202 bits. |
| `budgets.py` | Exercises median adjustments with ties, the two envelope calculations up through width 300, the cancellation of interior lengths, and balanced color packets. |
| `figures.py` | Recomputes the 48 plotted coordinates in Figure 1 and both totals in Figure 3. Tests the lower example and the endpoint weight estimate on exact inputs. |
| `pressure.py` | Verifies signed partial link bounds, interpolation, the coupled sum for grouping, and example loss weights. |

The arithmetic checks use integers and rational numbers. Figure coordinates also use decimal logarithms for the horizontal axis.

Figures 2 and 4 are schematics. Figure 5 graphs the formula in its caption for clearance exponents 1, 1/2 and 0. There is no numerical integration or simulation in the proof.

## Formal coverage

The [Lean companion](lean/README.md) covers the finite optimization over endpoint profiles, including the exact one-end and two-end maxima, all one-end ties, and the clearance interpolation with finite weighted profiles. Its 89 theorems and 25 definitions have explicit dependency checks. The only accepted logical dependencies are the three standard Lean principles `propext`, `Classical.choice` and `Quot.sound`. The analytic comparison, integer allocation on polynomial roots and passage to limits are outside these checks. The local replay commands and pinned environment are in the companion.

## Rebuild the PDF

The release uses pdfTeX 1.40.29 from TeX Live 2026. A standard LaTeX installation with AMS classes, Latin Modern, mathtools, booktabs, geometry, microtype, TikZ and hyperref suffices. All illustrations are native vector drawings. The build never needs shell escape, downloaded fonts, external graphics or a bibliography tool.

```sh
python3 -BSO build.py --match
```

The script checks the explicit `members.txt`, reads back the source archive, compares each member to its source, and performs three LaTeX passes in a clean temporary directory. It rejects warning diagnostics, bad boxes, missing sources and unused TeX files. With `--match` it also requires the archive and PDF to match the deterministic build byte for byte. This may depend on the TeX, font and compression versions.

To create the release files from the local sources use `python3 -BSO build.py --write`. It requires the build from the archive and a separate build with only the listed TeX sources to agree. The archive contains the manuscript sources at its root and this note, programs and expected results under `anc`. After unpacking it, compile `frontier.tex` three times with `pdflatex -no-shell-escape -halt-on-error frontier.tex`. The build helper and release files stay outside the archive.

## Scope

The estimates are uniform over the complex root lists in each stated regime. The proof is written mathematics with finite computational checks. No complete formalization is claimed. The small degree-six example is exhaustive for its particular input. It is not a general root-partition solver.
