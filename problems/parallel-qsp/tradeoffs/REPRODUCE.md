# Reproducing the polynomial factorization and measurement results

The top-level LaTeX source is `tradeoffs.tex`. From the root of an extracted source archive, run `pdflatex -no-shell-escape -halt-on-error tradeoffs.tex` three times. Figures and bibliography are in the supplied TeX files. The manuscript needs no code execution, plot regeneration or network access.

For the numerical evidence use Python 3.12. From the directory of this file run

~~~sh
python3 -BSOu software/verify.py --quick
python3 -BSOu software/verify.py --jobs 3
~~~

The second command includes the first. The checker uses the standard library. Keep the directory layout and TeX files when replaying the printed tables. The [factorizer guide](software/README.md) explains input data, arithmetic, solver options, regeneration, numerical regressions, resumption and the limits of the evidence.

- [Benchmark table](results/costs.csv) and [additional cases](extra/) compare representations of the same responses.
- [Local sampling](cells/study.csv) uses 16 patches to the product certificates. Run `python3 -BSOu software/cells_study.py` to replay them. The separate [larger study](cells/large/study.csv) is optional. Run `python3 -BSOu software/cells_study.py --large` for its three degree-32 cases.
- [Cyclic exchanges](cycles/study.csv) compare eight assignments. Run `python3 -BSOu software/cycle_study.py` for the exact six-root example and the continuous bounds for the tested neighborhoods.
- [Gaussian cap comparison](counts/peak/study.csv) checks the same fixed polynomial at four caps. Add `python3 -BSOu software/peak_study.py --large` for the two largest examples. The separate [quartic program](counts/budget.json) attains the optimal total in the specified sufficient budget rule.
- [Cubic transition](counts/threshold.json) gives the upper and lower test weights. Run `python3 -BSO software/kernel_game.py` to verify the two bounds on the threshold constant. The grid order in this certificate concerns the limiting optimization.
- [Raised error allowances](counts/precision/study.csv) test 24 Gaussian designs including 12 unique cubic optimum certificates. Run `python3 -BSOu software/precision_study.py` to replay them without the proposal engines.
- [Cubic widths](counts/width/study.csv) give the smallest widths at a 1% margin for eight fixed projections. [Cubic designs](counts/flat/study.csv) attain the minimum multiplier on a different task which permits redesign. Run `python3 -BSOu software/width_study.py` and `python3 -BSOu software/flat_study.py` for the proofs, and see [the guide](software/README.md) to export and check a new design from the catalog.

- [Two-bin optima](counts/trees/study.csv) include three proofs for each of seven responses. [Gaussian filters](counts/gaussian.csv) compare root allocations and a Taylor design. The [degree-127 experiment](counts/large.csv) is optional. Run `python3 -BSOu software/gaussian_study.py --large` for its coefficient, norm, optimality and gate checks.
- [Angular assignment](angular/) includes two analytic optima, eight rational examples with marked sites and 53 comparisons on the benchmark responses.
- [Quadratic matching](matching/), [higher degree](covers/) and [relative error](relative/) include the inputs and the witnesses used for the comparisons.
- [Planning](planning/), [a pointer example](pointer/) and [statistics](statistics/) describe ideal measurements and simulated trials. A sufficient budget can overestimate the shots required. No hardware measurements are reported.
- [Local formal proofs](lean/README.md) give their dependencies and scope. [The bridge](bridge/README.md) additionally needs a pinned external library. The certificate readers are independent of the theorem prover.

The [project](https://github.com/nazeeh111/open-physics/tree/main/problems/parallel-qsp/tradeoffs) also contains the archive builder, statement audit, formal scope and verification notes.
