# Changing the degree of a polynomial divisor with a limited choice of roots

**Can we add a degree while keeping the shape of a factor?** Add one root, or remove some roots and put back one more than we removed. All roots must come from a fixed list. The cost here compares two factors at every input. It is different from the product of their separate maxima.

## A calculation with seven sites

Use the roots $z_j=(2j+1)/14+i/28$ for $j=0,\ldots,6$ and compare degrees four and three. Let $U$ be the new factor and $V$ the old one. Measure variation by the largest value of $|U/V|^2$ divided by its smallest on $[0,1]$. This value is $\exp(2M)$ where $M$ is the range of $\log|U/V|$.

| Allowed new labels | Best change after common labels cancel | Squared range |
| ---: | --- | ---: |
| 1 | Add $z_3$ | 197 |
| 2 | Add $z_2,z_4$ and remove $z_3$ | 76.51397784… |
| 3 or 4 | The same change still attains the minimum | 76.51397784… |

The [second certificate](cases/line-2.proof.json) and its checker account for all 112 permitted choices. The heuristic alone gives 120.10835783… at budget two. This is why the code reports a global comparison only when the exhaustive check was requested.

## Reading the theorem

Take $N$ labels in the closed upper half of the unit disk. No disk of radius $v$ centered at any point of $[0,1]$ may contain more than $CNv$ labels. This **packing condition** limits how many roots can lie close to any input. The extra degree is $h$. The number $b$ is the maximum number of labels that can enter the new factor after cancellation.

When $C>2$ and $h=1$, the worst optimal log range is asymptotic to

$$
\max\{\log(N/b),\ 2\log\log N\}.
$$

A small budget limits the available exchanges. A large budget leaves a second obstruction from many different root scales. Near $b=N/(\log N)^2$ the two contributions are comparable. At $C=2$ the answer is
$\max\{\tfrac23\log(N/b),2\log\log N\}$ to leading order.
Then the crossover is near $N/(\log N)^3$. With one new root
and no removal the sharper value is
$\tfrac23\log N+\tfrac13\log 4+o(1)$. For $C<2$ the cost of
one extra root stays bounded.

These asymptotic comparisons hold for the worst input in the stated class. The paper also treats general degree differences. Its critical construction leaves a short gap in each of several grids. The gap forces a change in density which every signed selection must pay for. A complete grid can hide that change. Even at the critical constant two, the large-budget lower bound holds on a list of distinct rational complex sites with logarithmically many bits per coordinate.

In parallel quantum signal processing, this explains an error term in one step used to rebalance degrees. It does **not** prove a logarithmic correction to the optimum product of norms or a measurement lower bound.

## Reproduce

Compile `shifts.tex` three times with `pdflatex -no-shell-escape -halt-on-error shifts.tex`. The vector figures and references are in the supplied TeX. The software uses Python 3.12 and only the standard library. In an extracted archive run the following from `anc/`. In a project checkout run them from this directory.

```sh
python3 -BSO software/shift_study.py
python3 -BSO software/figures.py
out=$(mktemp -d)
python3 -BSO software/shift.py cases/line-2.json "$out/small.json" --search
python3 -BSO software/shift_check.py cases/line-2.json "$out/small.json" --require-search
python3 -BSO software/shift.py cases/large-24.json "$out/fast.json"
python3 -BSO software/shift_check.py cases/large-24.json "$out/fast.json"
```

The solver creates a new file. Give a fresh destination for a different problem. The following JSON is the exact input for the two-label example.

```json
{"sites":[["1/14","1/28"],["3/14","1/28"],["5/14","1/28"],["1/2","1/28"],["9/14","1/28"],["11/14","1/28"],["13/14","1/28"]],"h":1,"d":3,"b":2}
```

- Each site is a pair of rational coordinates, given as integers or quoted fractions. Repetitions are allowed. Real sites inside $[0,1]$ are excluded. Both divisors are chosen freely.
- The smaller degree is `d`, the larger one is `d+h`. The effective budget is $\min(b,d+h,N-d)$. The arrays `upper` and `lower` are zero-based lists of labels of monic factors. Form each by multiplying $x-z_i$ over its indices. Their equal labels cancel.
- `range_squared` brackets the squared dynamic range, with both endpoints encoded in units of $2^{-\text{bits}}$. The checker prints outward decimal intervals. `packing_squared` is the exact square of the smallest packing constant. No rescaling of a factor can change the range.
- `--search` considers every choice of signs for at most nine sites. The verifier checks all competitors, using samples only to obtain lower bounds. `separated` means the winning upper bound is no greater than each competing lower bound. It allows ties. Without `--search`, the program can certify a local proposal and its range, with no optimality claim. The implementation is a finite search and does not attempt to realize the asymptotic existence proof.
- The verifier and proposal code share `extrema.py`, which uses rational subdivision and signs of Bernstein coefficients of the derivative numerator. Unresolved intervals are enclosed by bounds on individual quadratic distances. Costs and the length of rational outputs can grow with the precision and number of sites. No hardware measurements enter the tests.

### Recreate the table in a fresh directory

```sh
out=$(mktemp -d)
python3 -BSOu software/shift_study.py --make --root "$out/cases"
python3 -BSOu software/shift_study.py --make --root "$out/cases"
diff -qr cases "$out/cases"
```

A second run checks completed files and resumes missing work. The [summary](cases/shifts.csv) covers 1,638 signed choices over nine small inputs and local proposals on lists of 24 and 48 sites. The negative tests change a label, the count of possibilities, a range and the packing constant.

### Formal coverage

Use Lean 4.19.0 with mathlib [c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) on the import path and run `lean -j 1 lean/Shift.lean`. A configured mathlib checkout can use `lake env lean` on the absolute path. The five statements prove the finite allocation equivalence, the padding construction and cancellation in any additive commutative group. They do not formalize the analytic bounds.
