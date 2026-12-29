# How many logarithmic moments control the cost of polynomial factorization?

A polynomial can have a small maximum even though its separate factors have large peaks. This paper asks how much a short list of coefficients tells us about the best split, and how costly it is to stay close to equal counts of each root.

## Try the example from the first page

Take two slots, each of degree 2,000,000,000,001. The input has two frequent roots and one exceptional root at 1. Exchanging just three pairs reduces the amplitude cost from about 171,657 to 433. A fourth exchange raises it above 576. These are amplitude costs. The multiplier for independent joint success at a common input is the square of that number.

Use Python 3.12 and its standard library. Run from this directory in a checkout, or from `anc/` after unpacking the source archive.

```sh
python3 -BSO software/moves.py
python3 -BSO software/charts.py
```

[The moves table](cases/moves.csv) records 15 budgets. The log norm of each factor is the supremum of affine functions of the number exchanged. This convexity turns two strict neighbor comparisons into a certificate of the global minimum. The checker brackets every possible interior peak by exact rational bisection and encloses logarithms by series with explicit remainders. The input decimal coordinates are exact rationals, given separately from the theoretical Chebyshev family.

## The result in words

For fixed $s\ge2$, with at most $s$ distinct complex root locations and a fixed number of slots, the first $2s-2$ rescaled cosine coefficients of the log modulus suffice for a polynomial bound, independently of degree. One fewer cannot give such a bound. If all roots are real, the shorter list gives an exponential bound and exponential growth in its size is necessary. For a single location the cost is always one.

The examples explaining the missing coefficient also give a budget curve. Begin with $m$ frequent roots near the zeros of a Chebyshev polynomial. Put aside $L$ positions per frequent root in each slot. Count deficits from those reserved multiplicities. For a budget of $D_0$ deficits, $t=D_0/(h_k\log L)$, where $h_k=\lfloor k^2/4\rfloor/k$. The continuous correction problem has a unique minimizer. The integer assignment need not be unique. Its curve $\Phi_m(t)$ has exactly $m-1$ decreasing linear pieces followed by a plateau at $1/m$. The numerical solver below checks these pieces on a finite range. The general proof uses a weighted Laplacian on a cycle.

## Computing the budget curve

At four frequent roots, the first two coefficients start moving together. The third enters near a budget of 0.672396 and the fourth near 0.985002. Reaching the minimum value of 1/4 takes a budget of about 1.412784.

Here $t$ is the allowed deficit count divided by $h_k\log L$ in the paper. The program computes $\Phi_m(t)$, which multiplies $h_k\log L$ in the log cost. The asymptotic estimate for the original polynomial also has an additive error of order $k$ for fixed $m$.

## Check one value

```sh
python3 -BSO software/profile_check.py 4 1/2 cases/m04.jsonl
python3 -BSO software/profile_check.py 4 all cases/m04.jsonl
```

The first command bounds $\Phi_4(1/2)$ between 0.577533733782596 and 0.577533733782597. The second checks the whole curve by interpolation. The reader imports neither the solver nor the program that classifies corners.

For another nonnegative rational budget choose a fresh output path. Fractions and finite decimals are accepted on the command line.

```sh
out=$(mktemp -d)
python3 -BSO software/profile_solve.py 6 7/5 "$out/point.json"
python3 -BSO software/profile_check.py 6 7/5 "$out/point.json"
```

## Read the certificates

Write $F_{ji}=\log|\cos(j\pi/m)-\cos((i-1/2)\pi/m)|$ and let $e_0$ be the first unit vector. The range of a vector is its maximum minus its minimum. The objective is the smallest possible range of $e_0+F\alpha$.

Each JSON line records the integer `m`, the budget `t` and three vectors. Apart from `m`, numbers are reduced fractions or integers written as strings.

* `alpha` has one entry per site in order $1,\ldots,m$. Its entries sum to zero with total absolute value at most $t$. Evaluating the range gives an upper bound.
* `p` and `n` are probability vectors on extrema $0,\ldots,m$. Put $q=p-n$. The difference between the two averages is bounded by the range. Since the positive and negative parts of $\alpha$ each have mass at most $t/2$, the line $q_0-(t/2)\operatorname{range}(F^\top q)$ is a lower bound for every budget. The alternating weights in the paper also give the floor $1/m$.

The reader uses rational arithmetic. It factors the cosine difference into sines, encloses their arguments with two arctangent series, bounds the sine Taylor remainder and sums a logarithm series after scaling by powers of two. It checks the resulting entrywise error against $\eta=10^{-24}$. When computing a range of products with a vector $v$, it adds $2\eta\sum_i|v_i|$ to account for errors at both ends of the range. A certificate must have a gap below $10^{-12}$ after outward decimal rounding.

## Reproduce all curves

```sh
python3 -BSO software/profile_study.py
out=$(mktemp -d)
python3 -BSO software/profile_study.py --make --root "$out/cases"
python3 -BSO software/profile_study.py --make --root "$out/cases"
(
  for file in cases/*.jsonl cases/corners.csv cases/study.csv
  do
    cmp "$file" "$out/$file" || exit 1
  done
)
```

The default run reads the saved data. Generation checks completed cases and fills missing files. An invalid saved certificate or conflicting table stops the run. The tests include 21 rejected alterations, a comparison with the two-root formula, and a separate numerical evaluation using square roots and decimal logarithms for six values of $m$.

* The [values table](cases/study.csv) contains 297 pairs $(m,t)$ with rational budgets, covering every integer $m$ from 2 through 12. Each curve uses quarter steps from zero to five and a nearby rational budget for every corner. Connect successive `upper` values by straight lines and extend the last value constantly. Convexity and monotonicity give an upper bound everywhere. The reader compares each chord with the larger of the two endpoint lower lines and $1/m$ at the endpoints and every line crossing. The uniform gap is at most $5\cdot10^{-15}$ on the supplied data.
* The [corners table](cases/corners.csv) encloses each of the 66 positive breakpoints, its value and the slope of the piece **ending** there. Row `r` ends the piece with exactly the first $r$ coefficients nonzero. The last row for each $m$ starts the constant part.

The corner count uses a separate argument. For every proposed piece, `profile_curve.py` solves one system for the right endpoint and another for a lower line. It verifies exact inverses of rational matrices and bounds how far the true solutions can move under the errors in $F$. The resulting strict signs and inequalities prove the claimed sequence of active indices for these eleven sizes. The solver interpolates consecutive endpoint proposals and rounds to feasible rational witnesses. At other sizes it can fail if a sign, order or precision check fails. The analytic argument in the paper covers every $m$. The finite implementation checks its own strict inequalities and precision limits.

## Formal and numerical scope

The routines in `profile_check.py` and `profile_curve.py` verify bounds for the continuous linear program. The finite polynomial follows the curve with the error term in the paper. The number of actual integer exchanges when the optimum changes can differ from the continuous prediction.

The [Lean development](lean/Frontier.lean) proves 25 statements, including auxiliary results. These cover finite dual bounds, the two-column linear program, integer counts and a rounding gap for its three-peak model. The analytic and asymptotic results are proved on paper. Further checks for the integer model enumerate 1,653 budgets on 51 small families using compressed count tables, compare 480 dual tests and check 336 prescribed profiles.

```sh
python3 -BSO software/integer_tests.py
lean -j 1 lean/Frontier.lean
```

The second command assumes Lean 4.19.0 with [mathlib c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) on the import path. The printed dependencies use only standard axioms.

For the PDF run `pdflatex -no-shell-escape -halt-on-error moments.tex` three times at the top of the source archive. The diagrams are vector drawings. Graphical samples illustrate the estimates. The arithmetic checks do not depend on reading values off the plots. In a checkout, `python3 -BSO build.py --match` also checks the saved archive and PDF with a matching TeX installation.
