# How much can one count inequality prove?

An allocation divides the roots of a polynomial between two factors. A *quota* separates the allocations into two classes by asking how many roots from a specified group go to the first factor. To give a lower bound on the cost of every allocation, test each class at a pair of points in $[-1,1]$. The pair may depend on the answer to that question.

Here $K_*$ is the minimum amplitude cost and $\Lambda$ is the strongest possible amplitude lower bound using one quota, with no further splitting. Always $1\le\Lambda\le K_*$. The [algorithm](bounds.md) covers **every group, quota and probe pair**, including different pairs in the two classes. An exact result $\Lambda=1$ proves that this proof method cannot establish a strict loss. The true minimum can be much larger.

![Two verified covers of the probe square. In the first, all single-quota lower bounds are at most one. In the second, the best amplitude lower bound lies near 1.41132.](squares.svg)

The black point is a lower witness for the full product. Near the diagonal, both probes can approach that same maximum. The orange cells use a logarithmic derivative argument to settle this situation exactly. Teal cells use a single feasible row in a group whose members remain the first entries in sorted order. Gray cells need only the individual site maxima. The pink point certifies a strict bound. In each plot the two coordinates range from $-1$ to $1$. The plot omits subpixel detail. [Exact tile coordinates](rect_geometry.py) are available for either example.

## Verify an example

Run the following commands in this folder with Python 3.12 and its standard library.

```sh
python3 -BSO rect_check.py cases/interior-flat.json cases/interior-flat.proof.json \
  --complete --decision impossible
python3 -BSO rect_check.py cases/interior-gap.json cases/interior-gap.proof.json \
  --complete --decision strict
```

The checker reads the saved covers and recomputes the inequalities on every part of the continuous domain. It does not run the search.

| Input | Roots | $\Lambda$ | $K_*$ | Terminal squares |
|---|---:|---:|---:|---:|
| [Three real sites](cases/three-site.json) | 96 | 1 | $(49/48)^{48}$ | 22 |
| [Mixed roots](cases/mixed-flat.json) | 6 | 1 | 1.242648 | 37 |
| [Odd degree](cases/odd-flat.json) | 7 | 1 | 1.149604 | 25 |
| [Interior maximum, left panel](cases/interior-flat.json) | 8 | 1 | 1.015066 | 190 |
| [Odd degree with a strict gap](cases/odd-gap.json) | 5 | 1.179034 | 2.036065 | 178 |
| [Interior maximum, right panel](cases/interior-gap.json) | 8 | 1.411321 | 1.505561 | 463 |
| [Notch](cases/notch.json) | 5 | 1.330476 | 1.699485 | 265 |
| [Window](cases/window.json) | 6 | 2.598076 | 2.598076 | 919 |
| [Shared endpoint](cases/cross.json) | 11 | 1 | 1 | 16 |
| [Heat filter](cases/heat-7-28.json) | 14 | 1.027002 | 1.027002 | 4 |

Values are rounded for readability. See [results.csv](cases/results.csv) for outward bounds. The last two columns of numerical bounds there enclose $K_*$ by independent Bernstein calculations over all feasible allocations. Equal displayed decimals alone do not prove equality. For example, the rectangle certificate for the window gives a narrow interval. The heat certificate has equal rational bounds on $\Lambda^2$.

The three-site input uses $m=48$, $n=96$, $r=1$ and $b=(49/48)^{96}$ in the three-site construction. Its three site counts are $1,93,2$. All real parts are rational, with the two outer sites beyond $1/\sqrt2$ in absolute value. The mixed examples are selected test cases, chosen to exhibit different outcomes. The notch, window, cross and heat inputs are exact copies of the earlier two-group benchmarks. None of these comparisons gives a lower bound on general quantum algorithms or on proofs with further branching.

## Generate a record or continue a partial search

Use an unused output path on a local filesystem supporting hard links. Use one writer per path.

```sh
out=$(mktemp -d)
python3 -BSO rect_search.py cases/odd-gap.json "$out/result.json" --bits 36 --steps 5
python3 -BSO rect_check.py cases/odd-gap.json "$out/result.json"
python3 -BSO rect_search.py cases/odd-gap.json "$out/result.json" --bits 36 --steps 5000 --resume
python3 -BSO rect_check.py cases/odd-gap.json "$out/result.json" --complete --decision strict
```

An input is an object like `{"k":2,"types":[[0,0,2],[1,"1/100",2],[-1,"1/100",1]]}`. Each entry gives a real part, **squared** imaginary height and positive multiplicity. Combine identical sites first. Use integers or quoted rational numbers. The total degree is between 2 and 1,000,000. This parsing limit does not guarantee practical completion. The first factor takes $\lfloor n/2\rfloor$ occurrences.

* The bit request is from 1 through 128, with default 14. Accuracy means that the rational upper bound for $\Lambda^2$ is at most $1+2^{-b}$ times the lower bound. The displayed bounds on $\Lambda$ are rounded outward using integer square roots.
* `strict` means the lower bound is strictly above one. `impossible` means the upper bound equals one. `unresolved` covers the remaining cases, including arbitrarily narrow intervals touching one. `complete` requires both accuracy and a decision.
* `--steps` counts additional refinements of intervals or squares, with default 2,000. One split replaces an interval by two children or a square by four. A square depth limit of $2b+80$ can also stop a run. Increasing the step count cannot remove that limit. A higher precision requires a new record. A run may remain undecided.
* A successful search writes an independently checked record, including partial results. The checker returns exit 4 when the proof is valid but a requested decision or completion flag fails. Existing results are rechecked before resumption. An update must preserve or tighten the prior normalized enclosure.

## Reproduce the evidence

```sh
python3 -BSO rect_study.py
python3 -BSO rect_audit.py
python3 -BSO rect_tests.py
python3 -BSO rect_geometry.py
```

* [The study](rect_study.py) verifies all ten records at 36 bits and recomputes [the exact-rational reference bounds](rect_reference.py) at 48 bits from polynomial coefficients. It removes the exchange of equal-degree factors in its allocation count. The `contenders` column counts allocations whose lower bounds have not exceeded the best upper bound.
* [The second audit](rect_audit.py) checks the published $\Lambda$ intervals on all seven examples of degree at most eight. It explicitly lists the labeled allocations and quota classes, checks coverage of every quota, and constructs a **fresh** cover of the probe square using Bernstein polynomials. It uses neither the sorted-prefix reduction nor the saved subdivisions. Each line gives the input name, number of labeled rows, number of odd groups, number of accepted squares, squares needing derivative tests and maximum depth.
* [The tests](rect_tests.py) compare the sorted formulas with direct minima, check compressed rank computations and samples on 180 rectangles, and exercise resume and damaged records. Sampling alone cannot establish any continuous upper bound.
* [The drawing program](rect_geometry.py) verifies the two illustrated covers and checks the generated SVG. Export all terminals, including the smallest, with the following commands.

```sh
out=$(mktemp -d)
python3 -BSO rect_geometry.py --case interior-flat --output "$out/flat.csv"
python3 -BSO rect_geometry.py --case interior-gap --output "$out/gap.csv"
python3 -BSO rect_study.py --make "$out/rebuilt"
cmp cases/results.csv "$out/rebuilt/results.csv"
```

Repeat `--make` on an interrupted run to recheck and reuse completed files. The full reference calculation is intentionally restricted to inputs of at most 128 occurrences and at most 200,000 unconstrained count vectors. Its cost can grow rapidly. The main checker stores integer counts, with rational products whose bit lengths can grow linearly in the total degree.
