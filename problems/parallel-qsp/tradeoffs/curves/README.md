# Sharp balanced factorization for complex zeros at different heights

[Paper](curves.pdf) · [LaTeX and programs](arxiv/curves.tar.gz) · [Geometric test](software/band.py) · [Example](software/band.json)

Split the roots of a degree-$n$ polynomial between two factors whose degrees differ by at most one. We want to minimize the product of the two maxima on $[-1,1]$ divided by the maximum of the full product. All maxima use absolute values.

## When the square-root power is sharp

Write the roots as $a_i\pm i b_i$, using $b_i\ge0$ for the height. Suppose

$$
 b_i\le\kappa |a_i-a_j|+D b_j
$$

for every ordered pair, with fixed $0\le\kappa<1$ and $D\ge1$. For example, the heights can all be within a factor of three of one another. They can also lie between $g/2$ and $g$ at the corresponding projections, where $g$ is any nonnegative Lipschitz function of slope bound $1/2$.

The worst optimal cost over the whole class has power $1/2$. This means a lower example of order $\sqrt n$ and an upper estimate $n^{1/2+o(1)}$. It leaves room for a growing factor. The result is uniform in the choice of points and multiplicities at fixed $\kappa,D$. It gives no practical value for the starting degree.

Sections 10 and 11 of [How root heights affect balanced polynomial factors on an interval](https://github.com/nazeeh111/open-physics/blob/86a0f1f026dab8c5099d2afca223111478612ebb/problems/parallel-qsp/paper/lift.pdf) state the bound for projections in the interval and allow $D=n^{o(1)}$. The proof here takes $D$ fixed. It permits projections anywhere on the line, works simultaneously for all common lifts and gives sharp rates under budgets on distant roots.

There are other ways to meet the hypotheses of the argument.

- Two concentric confocal ellipses may bound the roots in angular height. Write each root as the cosine of a complex angle. For a scale $s\ge0$ that may vary with degree and a fixed $L\ge1$, require each absolute imaginary part of the angles, in radians, to lie in $[s,L(s+1/n)]$.
- One can remove a common quadratic contribution from the squared distances or make a quadratic change of the horizontal variable. A five-site counterexample shows why these reductions alone do not cover every list.
- Additional complex roots can contribute a smooth background field. The paper gives a local condition on the combined curvature, with examples covering dense projections, several horizontal lines and certain grids down to heights of order $1/n$.

The proof depends on the [real-root signing argument](https://github.com/nazeeh111/open-physics/tree/dd9ac5686bf2c7ac6b6587b24c5bfec07a1c3728/problems/parallel-qsp/tradeoffs/realroots). It uses different orders for choosing initial signs, correcting local errors and balancing the endpoints. It does not determine the unrestricted exponent for complex roots.

## Check a list

Use Python 3.12 and the standard library. Commands in this guide run in the checkout or from the extracted source archive's `anc/` directory.

~~~sh
python3 -BSO software/band.py software/band.json --D 2
python3 -BSO software/band.py software/band.json --D 1
python3 -BSO software/choice.py
~~~

Two roots in the example have real part zero and different heights. With $D=2$ the least possible slope is $1/2$. With $D=1$ the equal projections rule out every slope. The checker reads one of three lists.

| Input field | Entries |
|---|---|
| `sites` | Real part, signed imaginary part, positive integer count |
| `quadratics` | Real part, squared height, positive integer count |
| `roots` | Real part and signed imaginary part of each occurrence |

For sites or quadratics a pair means a real root and its count. Use integers or quoted rational numbers. The checker examines the geometry alone. It ignores other fields, including any slot or degree constraints. The output gives zero-based row indices. A failed comparison at one rules out the condition for that $D$. For a nonzero threshold the lower endpoint fails and the upper passes the weak pair inequality. If the upper endpoint is one, try more bisections with `--bits`. A threshold of exactly one can never certify a strict bound. Python's limit on decimal integer conversions also applies to output such as the total degree.

## Check the finite answer independently

The [enumerator](software/choice.py) verifies the supplied degree-eight example by rational Bernstein bounds for every squared norm on the entire interval. It compares 35 unordered partitions. The winning factor contains rows 1, 4, 5 and 8 with indices starting at one.

| First four roots chosen by | Amplitude cost rounded to six places |
|---|---:|
| Optimal assignment | 3.540612 |
| Second best | 4.555455 |
| Alternating in the given order | 21.068334 |
| Consecutive blocks | 879.203575 |

At statistical error $1/40$ and failure probability $1/20$ the certified optimal assignment gives 1,855,059 sufficient independent trials for the specified bounded cycle measurement. This is a range guarantee for an ideal experiment. It gives no minimum over measurement schemes.

To reproduce the second computation in a complete checkout, run the [factorizer](https://github.com/nazeeh111/open-physics/tree/dd9ac5686bf2c7ac6b6587b24c5bfec07a1c3728/problems/parallel-qsp/tradeoffs/factor) from the directory containing this README. Use a fresh path for the certificate.

~~~sh
python3 -BSO ../factor/factor.py solve software/band.json answer.json --exact
python3 -BSO ../factor/factor.py verify software/band.json answer.json --exact --probes
~~~

## If every factor sees the same change

Add $u(x)^2$ to each squared distance at $x$, with $0\le u(x)\le V$. Call $u$ a lift. For real roots this means evaluating each factor at $x+i u(x)$. For complex roots the definition uses the added squared distance. This extension can change the target and need not be a polynomial response.

Under the pairwise hypothesis one partition meets the upper power $1/2$ for every bounded lift, with no common ceiling. For any fixed partition into $k$ blocks, the largest cost at a finite ceiling is attained both by a continuous lift and by one concentrated on at most $k$ points. A Chebyshev construction shows that all $k$ points can be necessary for a fixed partition.

The eight-root example has the same unique best split against the worst lift at every ceiling. The first two rows reach the following limiting values.

| First factor | Worst cost to nine decimal places | Least ceiling reaching it |
|---|---:|---:|
| 1, 4, 5, 8 | 4.028788099 | 0.142710972 |
| 1, 3, 6, 8 | 5.419659962 | 0.198441671 |

All 35 splits have a common worst lift on this particular input. An individually chosen lift can change the ranking. Raising just $x=-5/6$ by $5/24$ makes the second row win at about $1.570462$, ahead of the first at $1.619696$.

The [interval checker](software/robust.py) certifies both ranks, the two thresholds and the common worst lift. It is specialized to this example. The [certificate](software/robust.json) includes intervals of width $10^{-24}$ for the costs. The proof covers all heights using the compact coordinate $v^2/(1+v^2)$. The chart connects sample points only.

~~~sh
python3 -BSO software/robust.py software/band.json
python3 -BSO software/test_robust.py
python3 -BSO software/heightplot.py
python3 -BSO software/test_higher.py
python3 -BSO software/tail.py
~~~

The [cutoff calculation](software/tail.py) also applies to other rational lists and prescribed blocks. It distinguishes the cases of cost one for every lift. Otherwise it finds a witness of strict loss and a finite ceiling beyond which the worst cost cannot increase.

## How far away are the roots?

A root of modulus $r$ contributes $\max(1,r-1)^{-\nu}$ to the budget. For example, at $r=1001$ the contribution is $1/1000$ at $\nu=1$, or $1/1000000$ at $\nu=2$. Fix the pairwise bounds, choose $1\le\nu\le2$ and impose budget at most $B$. For $n\ge B\to\infty$ put $H=n^{1-1/\nu}B^{1/\nu}$. The largest log cost of the best balanced partition against all lifts of height at most $V$ is asymptotic to

$
 \min\left\{H,\ \tfrac14\log(nH),\ \tfrac12\log(B+VH)\right\}.
$

For no lift this gives the sharp power $1/2$ of $B$. With $\nu=2$ and no ceiling the cost is $n^{3/8}B^{1/8}$ up to $n^{o(1)}$. These leading terms already occur for real roots. With every root of modulus at least 12 a separate estimate in the paper is accurate up to absolute factors and needs no pairwise test.

## Other checks

~~~sh
python3 -BSO software/test_band.py
python3 -BSO software/pcheck.py
python3 -BSO software/curvature.py
python3 -BSO software/liftcheck.py
python3 -BSO software/coordinate.py
python3 -BSO software/ellipse.py
~~~

The first program compares the two scans with a quadratic search and tests radical comparisons, repeated positions and malformed inputs. The second checks signed changes and explicit nonreal examples with many distinct heights. The third checks finite curvature inequalities, two-line lower examples and grid calculations. Its sampled comparisons do not certify uniform grid error. The analytic estimate does that separately. The last three programs check discrete versions of the level comparison, the matrix bounds in the obstruction and 133 Chebyshev witnesses.

The [Lean 4 supplement](lean/README.md) verifies the level formula, both attaining lifts for a finite ceiling and the two-root example. It does not verify the asymptotic results.

Compile `curves.tex` with pdfLaTeX three times with shell escape disabled. Figures are native TikZ. In the checkout, `python3 -BSO build.py --write` rebuilds the two distributions. Use `python3 -BSO build.py --match` to verify the bundle contents and the PDF bytes with the same TeX installation.
