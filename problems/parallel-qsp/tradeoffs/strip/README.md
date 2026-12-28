# Sharp factorization bounds for roots in a vertical strip

A degree-600 polynomial with 600 root entries can be easier to check than a degree-9 polynomial. Geometry and grouping both matter.

## Check an example

Take two roots at −19/35 and six at 1/5. Put two roots in each of four slots. Grouping equal roots together gives a squared cost above 129. Keeping the two negative roots apart gives **25.62890625**. No split does better.

For roots with real part between $-1/\sqrt2$ and $1/\sqrt2$, the magnitude of every partial product has its maximum at an endpoint of $[-1,1]$. Its squared norm is the larger of two rational products on rational input. The entire calculation needs no root finder or grid search.

The code uses Python 3.12 and only the standard library. In a source archive run the commands from `anc/`. In a project checkout start in this directory.

```sh
out=$(mktemp -d)
python3 -BSO software/strip_solve.py cases/sharp-4-2.json "$out/small.json" --search
python3 -BSO software/strip_check.py cases/sharp-4-2.json "$out/small.json" --require-search
python3 -BSO software/strip_solve.py cases/mixed-24-25.json "$out/large.json"
python3 -BSO software/strip_check.py cases/mixed-24-25.json "$out/large.json"
```

The second input has degree 600 and 24 slots. Distributing the sorted roots cyclically costs over 560,000 in squared units. Putting the largest weight in the lightest slot at each block gives one, the universal minimum. A solution is a list of groups of root indices. You can multiply the associated linear factors if you need expanded polynomials.

## Try another input

```json
{"k":2,"q":2,"roots":[["-1/2",0],["1/3","1/4"],["1/3","-1/4"],[0,0]]}
```

There must be exactly $kq$ indexed amplitude roots. Use one pair of rational coordinates per root, writing nonintegers as quoted fractions or finite decimals. Occurrences are distinct even at identical coordinates. Each entry contributes one factor $x-z$ to the monic amplitude. To obtain a response, square the modulus and divide by its maximum. A root with squared real part greater than one half is rejected. For a general coefficient input see the [full factorizer](https://github.com/nazeeh111/open-physics/tree/2139fb62197f954da4bed9826720cccbdc8298a4/problems/parallel-qsp/tradeoffs/software).

The certificate binds the input. The independent checker calculates both endpoint values of every factor from the supplied roots and checks the partition, exact squared cost, order rules and choice among candidates. The solver and reader share input parsing and formatting. A decimal interval is for display. The exact output is the fraction in `squared`. The output path must be fresh.

- `stride` distributes sorted roots cyclically. `mirror` reverses selected blocks. `reverse_load` assigns each block in the opposite order to the current sums. `block` takes consecutive roots.
- `--swaps 4` optionally tries four rounds of strictly improving exchanges. `exchange` certifies a resulting assignment. The verifier does not certify the path of the search or local optimality.
- `--search` minimizes over all partitions, ignoring slot permutations. It is limited to 15 labels because of the exponential search. The solver uses the first unused label as an anchor, and the checker independently uses the last. At larger sizes the program reports an upper bound unless the value is one or the degree cap is two. When $q=2$, the lightest-slot method is also optimal by the exchange proof in the paper.

The [comparison](cases/strip.csv) covers 15 inputs. The ten small searches account for 1,439,714 partitions before reuse of partial results. On the nine-root mixed example the swap search gives 1.15309 but the exact minimum is about 1.08269. The larger examples use exact rational comparisons. Bit lengths grow with the parameters. Python can reject very large decimal encodings at its configured conversion limit.

## What is sharp

Inside a vertical strip of half-width $c\le1/\sqrt2$ the paper gives the exact worst cost at every $k\ge2$ and $q\ge1$, including a parity effect. See Theorems 2.1 and 3.2. Put $r=\min(m,\lfloor k/2\rfloor)$. When at most $m=O(k)$ root occurrences may lie outside the strip of half-width $1/\sqrt2$, the sharp power of $q$ is $r(k-r)/k$. The same holds for a widening of order $1/q$. This includes polynomials with no repeated roots for the upper estimate. The algorithm above uses the exact endpoint theorem only. The other results concern existence. The sharp power for unrestricted inputs is open.

## Reproduce

```sh
python3 -BSO software/strip_study.py
python3 -BSO software/charts.py
python3 -BSO software/scalar_tests.py
out=$(mktemp -d)
python3 -BSOu software/strip_study.py --make --root "$out/cases"
python3 -BSOu software/strip_study.py --make --root "$out/cases"
diff -qr cases "$out/cases"
```

The second generation run rechecks completed cases and continues any missing ones. A conflicting saved input or invalid proof causes a failure. The six mutation tests change the input, partition, cost, count, choice and strip condition. The separate scalar tests enumerate two-gap vertices and signed lists, then probe the geometric inequality numerically. The plotted curves and numerical probes illustrate the proofs.

For the PDF run `pdflatex -no-shell-escape -halt-on-error strip.tex` three times at the top of the extracted archive. Figures and references are included. With Lean 4.19.0 and mathlib [c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) on the import path, run `lean -j 1 lean/Endpoint.lean` here. The seven results cover scalar inequalities, the outward squared gap and exchange arithmetic. The geometric, analytic and rounding arguments and the implementation are outside the formal development.
