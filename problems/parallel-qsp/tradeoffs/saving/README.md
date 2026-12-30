# A power saving for balanced polynomial factors in parallel quantum signal processing

[Read the paper](saving.pdf) or [download its LaTeX source and finite checks](arxiv/saving.tar.gz).

Suppose a degree-$kq$ polynomial $P$ may be split into $k$ factors of degree $q$. A factor can be large where the full polynomial is small. The cost of a split is the product of the individual maxima of the absolute values on $[-1,1]$, divided by the maximum of the full product. All roots count with multiplicity.

## Main result

For some absolute constants $c>0$ and $C$, the largest possible **optimal** cost satisfies

$$
 (2q)^{\lfloor k^2/4\rfloor/k}
 \le W(k,q) \le (Cq^{1-c})^{k-1}.
$$

The lower bound is the earlier construction with two root locations. The upper bound saves a fixed power of $q$ for **arbitrary complex roots**. It is uniform in both $k$ and $q$. The earlier uniform bound was $[q(\log(4q))^{C_0}]^{k-1}$. Even at $k=2$ the sharp power, between $1/2$ and $1-c$, is open. The proof supplies no practical numerical value for the saving.

In the parallel signal processing formulation take $R=|P|^2/\|P\|^2$. Conversely, from a real polynomial nonnegative on the entire line, use one root of each conjugate pair and half of every real multiplicity to form $P$. The two descriptions give the same amplitude cost. A factorization with cost $K$ gives the rescaling $K^2$ in the ideal direct trace experiment. The usual sufficient number of bounded independent trials therefore contains $K^4$. A lower bound on $K$ alone does not give a lower bound on variance, sample complexity or the complexity of a general quantum algorithm.

## A small example

Take $t=(1+x)/2$, $b=6^{1/5}$ and $z=(1+b)t-b$. The degree-six product $tz^5$ has maximum magnitude one. To divide it between two cubic factors we must put $t$ into exactly one of them. Their norms are $1$ and $6^{3/5}$. The second maximum occurs at $x=-1$, where the first factor vanishes. Figure 1 plots all three curves.

## Reading the proof

| Sections | Question |
|---|---|
| 1 | What does the cost mean? How does the new exponent compare with earlier bounds? |
| 2–3 | When can a group of roots supply a change in its signed count? |
| 4 | How does a real change of loads within a group improve the energy comparison? |
| 5–6 | Why can the same local energy reduction cover the rounding error at a given root? |
| 7 | How does one adjustment near an endpoint finish the balanced split? |
| 8 | How do we permit fractions between one third and two thirds and recurse at arbitrary width? |
| 9 | How far apart can the prescribed degrees be? |
| 10 | How can the proof be implemented in polynomial bit complexity on indexed Gaussian rational roots? |
| 11 | What do the finite checks test, and what remains open? |

The [earlier papers](https://github.com/nazeeh111/open-physics/tree/5cd2c86106f1499ccd18ccb0d6453fef9986802a/problems/parallel-qsp/paper) are linked at a fixed revision in the bibliography. The geometric inputs include the semicircle estimates in [Stability, Section 5](https://github.com/nazeeh111/open-physics/blob/5cd2c86106f1499ccd18ccb0d6453fef9986802a/problems/parallel-qsp/paper/stability.tex#L952-L1212), the end estimates and short pairs in [Root allocation, Sections 4–5](https://github.com/nazeeh111/open-physics/blob/5cd2c86106f1499ccd18ccb0d6453fef9986802a/problems/parallel-qsp/paper/windows.tex#L601-L1165), and the three choices of local signed count in [Interval count, Section 4](https://github.com/nazeeh111/open-physics/blob/5cd2c86106f1499ccd18ccb0d6453fef9986802a/problems/parallel-qsp/paper/spread.tex#L1191-L1304). The angular-mesh theorem in [Sparse angular meshes](https://github.com/nazeeh111/open-physics/blob/5cd2c86106f1499ccd18ccb0d6453fef9986802a/problems/parallel-qsp/paper/mesh.tex#L117-L144) gives stronger bounds on suitable structured lists. Section 8 there treats a prescribed fraction with fixed denominator. The present unrestricted estimate does not require a mesh.

## Reproduce the finite checks

Use Python 3.12 and the standard library. Run from this directory in the checkout, or from `anc/` in the expanded source archive. Each program uses explicit checks that stay active in optimized mode.

~~~sh
python3 -BSO software/example.py
python3 -BSO software/curvature.py
python3 -BSO software/rounding.py
python3 -BSO software/ends.py
python3 -BSO software/preparation.py
python3 -BSO software/triples.py
python3 -BSO software/unequal.py
python3 -BSO software/coverage.py
python3 -BSO software/descent.py
python3 -BSO software/projection.py
~~~

* [Example](software/example.py) checks the two interior maxima and 8,128 general lower-bound comparisons by rational arithmetic. It also compares the rounded display coordinates of Figure 1 with their generating formulas. Pass `--write` to regenerate the drawing data.
* [Curvature](software/curvature.py) checks coefficients of the chord comparison with fractions. The sweep of 3,556 positions, tests on 180 pairs of probes for products with complex roots, and comparisons of two semicircle quadrature grids use floating point. They are diagnostics.
* [Rounding](software/rounding.py) exercises the elementary congruences, telescoping of three monomials, 21,888 gaps, and 512 two-patch moment corrections. [Ends](software/ends.py) checks 75,906 limiting end comparisons and 272,700 cumulative rounding comparisons. Its last numerical sum illustrates why vertical first moments can give a constant loss at one scale off the real line.
* [Preparation](software/preparation.py) checks exact null directions, prescribed counts, residues and binary-tree sizes. The reported sampled log changes are decimal diagnostics. [Triples](software/triples.py) exercises 168 target identities and the displacement and availability bounds for three copies per group. [Unequal degrees](software/unequal.py) tests the larger collections, including nonintegral reciprocal fractions and widths through 4,096.
* [Coverage](software/coverage.py) verifies 400 rational height brackets, a local population test, quadrature guards, and conditional-expectation coloring for overlapping requirements.
* [Descent](software/descent.py) uses the eight rational [centers](software/centers.json) of upper-half-plane root enclosures from the [two-slot complex example](https://github.com/nazeeh111/open-physics/blob/5cd2c86106f1499ccd18ccb0d6453fef9986802a/problems/parallel-qsp/tradeoffs/results/complex-2-4/exact.json). Each pair gives the real and imaginary numerators with common denominator two to the stated precision. Additional contacts are prescribed for the test. The 2,208 final exchanges over 42 starts use the rational surrogate matrix formed from rounded logarithms. The test does not transfer the result from the centers to the enclosed algebraic roots.
* [Projection](software/projection.py) uses a second set of nine load coordinates with a shared physical circle, unequal site weights and a rational perturbation of the matrix. It compares 1,008 projected exchanges with reoptimized discrete states using fractions.

The software checks ingredients of the argument. The exponential constants and very fine grids of the polynomial search make that algorithm unsuitable for the modest instances here. This package does not implement the whole search or contain a Lean formalization of the analytic proof.

## Typesetting

At the top level, run pdfLaTeX three times on `saving.tex` without shell escape. All figures use TikZ and included drawing data. In the checkout, `python3 -BSO build.py --write` rebuilds the archive and compares two clean compilations. Run `python3 -BSO build.py --match` with the same TeX distribution and fonts for byte-level verification.
