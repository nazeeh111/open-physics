# Certified root allocation for parallel quantum signal processing

Given a list of root locations, counts and degree limits, how little can you lose by normalizing each factor separately? The [paper](prices.pdf) gives two algorithms. The supplied software implements the one that uses rational linear programming and lattice reduction. It also checks the answer without rerunning either optimizer.

The cost $K$ is the product of the factor norms divided by the norm of the whole polynomial on $[-1,1]$. A smaller $K$ gives a smaller range bound on the number of trials of a particular direct trace estimator. The software works with root data known exactly. It does not recover roots from coefficients or generate a quantum circuit.

## Check an example

Use CPython 3.12 and its standard library. Run from this directory, or from `anc/` in the unpacked source archive. The short commands use Python's `-B` to skip cache writes, `-S` to avoid site packages and `-O` to exercise checks with assertions disabled.

~~~sh
python3 -BSO software/price_check.py cases/window-input.json cases/window.json --exact --bits 48
python3 -BSO software/resources.py cases/window-input.json cases/window.json --exact --eta 1/40 --delta 1/20
~~~

The input represents $Q(x)=x^{60}(1-x^2)^2$. A verified optimum has two rows of counts $(16,0,0)$ and two of $(14,1,1)$, in site order $0,-1,1$. These give two copies of $x^{16}$ and two of $x^{14}(x^2-1)$. The cost is about $4.276$. The degree is 16 per slot and the ideal controlled walk depth is at most 32 per trial. With absolute error $1/40$ and failure probability $1/20$, the default rounded plan certifies 3,946,229 independent trials. Each trial uses four input states in addition to any required for oracle access. This is a sufficient budget. It does not estimate the minimum number of copies for general measurements.

## Generate and resume a proof

Choose a new output path for the first command. No input file is rewritten.

~~~sh
python3 -BSO software/price_solve.py cases/window-input.json window-new.json --steps 1 --every 1
python3 -BSO software/price_solve.py cases/window-input.json window-new.json --resume --steps -1
python3 -BSO software/price_check.py cases/window-input.json window-new.json --exact --bits 48
~~~

Use one writer per proof file. A search saves to a temporary file, checks the candidate, verifies the prior destination and installs the file atomically on a local filesystem supporting hard links and rename. It rechecks the saved bytes. The changes are designed for ordinary exceptions and interruptions. They do not implement file locking, transactions across files or a power-loss guarantee. If the input or proof is edited externally, use a separate output path.

* `--steps` limits node steps of this invocation, including repeated visits to one node. The default is 500 and −1 removes the limit. One step may run many rational operations. `--every` sets the checkpoint interval in steps and defaults to 20. A normal stop also saves.
* `--resume` permits reading a previous checkpoint and continuing it after verification. Keep the same problem, order of sites, precision and mode. A zero-step resume leaves a verified checkpoint in place. If the argument names no existing file, the solver starts afresh.
* The default strict search uses a zero allowance in its exclusion tests. It often proves the minimizing choice. `--interval` permits a small allowance and gives the guaranteed search bound of Theorem 1.1(2) in the paper's arithmetic model. Either mode may finish without identifying the exact winner. For instance, to use interval mode at degree $10^{12}$ run

~~~sh
python3 -BSO software/price_solve.py cases/real-input.json real-new.json --interval --steps -1
python3 -BSO software/price_check.py cases/real-input.json real-new.json --complete --bits 48
~~~

## What the flags establish

The solver always prints a report for a normal stop, including a partial stop. A zero exit status from the solver alone does not imply a global minimum. Add `--json` to any of the three commands to print only the machine-readable report.

| Reader request | Guarantee on success |
| --- | --- |
| No flags | A verified feasible allocation. The cost interval is valid even if branches remain. The global lower bound can still be just $K\ge1$. |
| `--complete` | All branches have been settled. The minimum and the selected natural log cost lie in an interval of width at most $2^{-p}$ at the stored bit count $p$. |
| `--exact` | All of the preceding checks and a proof that the chosen allocation attains the minimum. The cost may still be an interval. Ties are allowed. |
| `--bits p` | Reject an input proof with fewer than $p$ requested bits. Use together with `--complete` or `--exact` to enforce the desired conclusion. |

All numerical bounds in `price_check.py` concern **unsquared amplitudes**. In `log_K` and `log_norms` divide the integer endpoints by two to the stated `denominator_power`. The latter object lists the local norms and the full norm in logarithms. The single number `bits` is the requested accuracy, independent of that internal scale. The verifier recomputes the ordered rows, actual degrees, logarithms, comparisons, status and counts of tree nodes from the input and the certificate.

For a near tie, run these commands individually. The first two succeed. The third must refuse exact certification. The last verifies the higher-precision result.

~~~sh
python3 -BSO software/price_solve.py cases/near-input.json near-new.json --bits 48
python3 -BSO software/price_check.py cases/near-input.json near-new.json --complete --bits 48
python3 -BSO software/price_check.py cases/near-input.json near-new.json --exact
python3 -BSO software/price_check.py cases/near-input.json cases/offset.json --exact --bits 96
~~~

For $a=10^{-25}$ these roots are $-a,a,a$. The degree-one factor can use either sign. The 48-bit choice has cost $(1+a)/(1-a)>1$, whereas at 96 bits the selected factors share a maximizing endpoint and attain cost one.

## Input format

Examples include [window-input.json](cases/window-input.json), [near-input.json](cases/near-input.json) and [real-input.json](cases/real-input.json). A nonreal site can be specified by a rational squared height even if its imaginary part is irrational.

~~~json
{"k": 2, "q": 4, "quadratics": [[0,2],[-1,"1/7",1],[1,"1/7",1],["3/4",4]]}
~~~

* Use 2 to 256 slots `k` and any positive integer cap `q`. Each row has degree at most $q$. The optional ordered list `degrees` of $k$ nonnegative integers fixes the degree of each row, including empty rows. Their sum must match the total multiplicity.
* Use exactly one of `sites` and `quadratics`. In `sites`, `[a,b,m]` denotes $m$ copies of $a+ib$. The imaginary coordinate may be negative. In `quadratics`, `[a,h,m]` gives squared distance $(x-a)^2+h$ with $h\ge0$. In either list, `[a,m]` denotes a real root. Counts are positive integers and the list is nonempty. Combine duplicate squared distances first, including conjugates.
* Use JSON integers for the counts, degrees and cap. Use integers or quoted fractions and decimals for the coordinates. Decimal strings denote exact rationals. Binary floating-point values, repeated JSON keys and non-finite numbers are rejected. The code limits a coordinate string to 16,384 characters and an explicit decimal exponent to at most four digits and absolute value 4,096.
* Each row of the output has the original column order. A count $u_i$ gives the monic term $(x-z_i)^{u_i}$ at the corresponding site. Their product across the rows has exactly the supplied multiplicities. A conjugate representative is equivalent for norms and squared responses on the real line. To obtain the normalized response, divide the squared modulus of the full product by its own squared interval norm.

## Precision, resources and limits

The software accepts 8 through 4,096 bits of requested log accuracy, default 48. The solver has no small fixed upper bound on the total multiplicity. The representation stores $s(k-1)$ explicit counts for $s$ sites and $k$ slots. Dimension, cut size and available memory matter. An instance can be slow even when its polynomial degree is small. The theorems count operations with unrestricted binary integers at fixed dimension.

The three primary command-line programs use a finite decimal conversion limit of 16,384 digits unless you explicitly set one. Intermediate certificate integers can require more digits than the input. For trusted data, choose a larger finite limit consistently for writing, reading and reporting, for example `python3 -BSO -X int_max_str_digits=32768 software/price_check.py INPUT PROOF`. Embedded proof inputs bind to the supplied problem with its exact keys, values and list order. An equivalent but differently written fraction represents a different request.

`resources.py` uses the same verifier. Supplying only `--embedded PROOF` computes a budget for the embedded input without checking a separate file. It reports two sufficient independent trial counts for $\operatorname{Tr}(\rho^kR(\rho))$.

* `exact_norm_runs` assumes exact local norm divisors and exact compensation $K^2$.
* `compiled` specifies finite safe divisors, the signed success score and a proved bias bound. Scores on joint failure are zero. The name refers to numerical choices for ideal blocks. It does not denote gate synthesis. `runs` is null if the rounding bias consumes the remaining error allowance. Increase `--digits` or recompute the norm bounds at more bits.

Use `--eta` for the absolute error, `--delta` for the failure probability, `--tail` for an independently justified deterministic error in the final mean, and `--digits` for significant decimal digits. Defaults are 1/40, 1/20, zero and 18. Enter risk and error parameters as ordinary decimal strings, integers or fractions, without exponent notation. Large counts such as `123e+456` specify integers by their leading digits and the number of trailing zeros.

## Reading a saved certificate

A file with schema `price-cuts-4` stores the input, precision, allowance mode, a candidate, rational tuples and a tree. The reader is [price_check.py](software/price_check.py) and its only project dependency is [peak.py](software/peak.py). It imports neither the search nor its optimization routines.

* `chosen` is a row-major array of the first $k-1$ rows. Subtract their column sums from the inventory to recover the last row. For interchangeable slots the reader orders one least frequent site increasingly, breaking a tie in the site choice by taking the last such input column. This preserves an optimizer.
* `cuts` is a list of tuples with one rational argument per row, even for an empty row. Every argument is encoded as a reduced numerator and positive denominator. Arguments lie in the interval and avoid every real site, so the coefficients they supply are finite for every possible count.
* `tree` splits the integer search space. Branch conditions constrain which points can reach a node. The global price inequalities are required of sufficiently cheap points, not assumed of all points.

| Node form | Reader action |
| --- | --- |
| `["cut",a,t,left,right]` | Split the integer form $a\cdot x$ at $t$ and $t+1$. |
| `["fix",a,t,left,middle,right]` | Split below, at and above $t$. Keep the equation $a\cdot x=t$ in the middle branch. |
| `["no",terms]` | Each term is an inequality index and a positive integer multiplier. Nonnegative indices refer to the domain and path inequalities in the reader's order. Index $-1-j$ refers to test tuple $j$, with indices starting at zero. Check the weighted contradiction, allowing the stated margin in interval mode only. |
| `["one",u]` | Verify feasibility and prove that the active equations isolate $u$. |
| `["line",u,v]` | Verify a feasible center $u$ and a primitive direction $v$ spanning the nullspace of the active equations. Use the immediate neighbors allowed by the original domain to bound the line. |
| `["unit"]` | Require a global proof of cost one. This includes cases with proportional rows and common endpoint maxima. |
| `["pending"]` or `["pending",i]` | Keep a branch open and optionally record the number of preliminary trials spent there. |

For exact unit checks the reader also allows reflected pairs with real parts $a,-a$ and equal squared height $h$ when $1+2(h-a^2)\ge0$. Their combined squared modulus is convex in $t^2$ and reaches its maximum at both endpoints. A common endpoint for all leftovers is then enough. This resolves the 96-bit near tie above. The unit tests include the equality case and examples just on either side.

## Reproduce the tables

The following commands do not need network access or an external optimizer. The large and matched replays can take more time than the small examples.

~~~sh
python3 -BSO software/large.py
python3 -BSO software/compare.py
python3 -BSO software/study.py
python3 -BSO software/price_tests.py --extended
python3 -BSO software/crosscheck.py
~~~

[large.csv](cases/large.csv) records all 16 checked large and prescribed-degree examples, including both resource bounds. `large.py` regenerates the rational inputs in memory, verifies exact minimizing choices and checks the derived rows of the table byte for byte. To see the small positive excess above one in the mixed example, run

~~~sh
python3 -BSO software/resources.py --embedded cases/mixed-12-free.json --digits 35 --exact
~~~

To regenerate the proofs in a separate directory, use

~~~sh
python3 -BSO software/large.py --make large-new --steps 1
python3 -BSO software/large.py --make large-new --resume --steps -1
python3 -BSO software/large.py --cases large-new
~~~

The first command returns status 2 if any case remains incomplete. The second continues from the saved files. For one example use `--case window` or another name from the first column of the CSV.

[matched.csv](cases/matched.csv) compares the price certificates to the [prior count-box solver](https://github.com/nazeeh111/open-physics/tree/0276acdff3cd4df78dfd7c8dbcfb6e634ae40877/problems/parallel-qsp/software) on the 13 inputs in its [published table](https://github.com/nazeeh111/open-physics/tree/0276acdff3cd4df78dfd7c8dbcfb6e634ae40877/problems/parallel-qsp/countcuts) and four additional inputs, all with the same two prescribed degrees in the paired runs. [The paired proofs](cases/matched.json) replay through `boxes_check.py`, a standalone subset of that reader, and `price_check.py`. They agree on the choice up to slot order in every case.

For the optional original-reader comparison, set `SOURCE` to the pinned checkout's `problems/parallel-qsp/software` directory. Its sibling `countcuts` directory must contain the matching controls. The regeneration command keeps each verified pair separately so that rerunning it can reuse previously completed cases.

~~~sh
python3 -BSO software/compare.py --source "$SOURCE"
python3 -BSO software/compare.py --source "$SOURCE" --make pairs-new
python3 -BSO software/compare.py --cases pairs-new
~~~

Both comparisons use a 48-bit width test, applied to $\log K$ for the price method and $\log_2(K^2)$ for the box method. `compare.py` bounds $\log(2)$ by an exact 100-term series and its tail to convert to common units. It checks overlap, agreement after rounding to twelve decimal places, proof sizes and SHA-256 hashes. Probe coefficients and separate endpoint checks are excluded from the recorded number of distinct norm rows. A proof with fewer tree instructions can still use more distinct norm rows or more bytes. These comparisons do not measure wall time.

The 53-input extended suite checks both modes by independent enumeration, including substituted choices and all retained point tests. `crosscheck.py` separately compares 24 inputs in both modes against a dynamic program over integer count tables. The 96 squared-cost enclosures all contained the independent bounds. Exact choices were certified by the main checker in 45 of these 48 reports. The dynamic program proved optimality on all 48.

## Additional tests

~~~sh
python3 -BSO software/peak_tests.py
python3 -BSO software/lp_tests.py
python3 -BSO software/lattice_tests.py --trials 40 --project
python3 -BSO software/depth_tests.py
python3 -BSO software/resume_tests.py
python3 -BSO software/resource_tests.py
python3 -BSO software/small_tests.py
~~~

The lattice tests exercise the reduced coordinate construction on rational bodies, including polytopes of lower dimension and the relaxations of actual large instances. The depth tests check finite examples of compression against halfspace counts. The general counting-based method is a theorem, outside the provided optimizer.

## Inside the small independent checker

Only `exhaust.py` is needed for this check. Its `audit(problem, rows, bits=52)` accepts the `sites` form including prescribed degrees and returns rational inclusive bounds on $K^2$ and its minimum. For example, from this directory run

~~~sh
python3 -BSO - <<'PY'
import sys
sys.path.insert(0, "software")
from exhaust import audit

problem = {"k": 4, "q": 2, "sites": [["-19/35", 2], ["1/5", 6]]}
rows = [[2, 0], [0, 2], [0, 2], [0, 2]]
report = audit(problem, rows)
print(report["chosen"], report["minimum"], report["better"])
PY
~~~

This choice costs $531441/4096$ in squared units, compared to $6561/256$ if the two negative roots are separated. The function can also return an unresolved tie. A true `exact` certifies optimality. A nonempty `better` supplies a strictly cheaper table.

The enumeration represents remaining counts by a mixed-radix integer. Choose the least row code using the first still occupied column and remove all copies of that row at once. The next code must be larger while this column remains occupied. When the column empties, start the rule again. Each multiset of nonempty rows has a unique path. Unused slots are empty. When $c$ slots are eligible for a given row, choosing labels for $h$ copies contributes $\binom ch$. Under prescriptions only slots of the correct degree are eligible. Storing results for identical remaining states allows the code to count complete tables and to take the minima of lower and upper products separately.

The squared moduli are expanded after substituting $x=2t-1$ and clearing a positive scale for each site. These scales cancel in the ratio. On a cell the Bernstein controls bound the entire polynomial from above by their maximum. Values at endpoints and midpoints give lower bounds. Subdivision at the midpoint uses exact integer arithmetic.

### Termination and limits of the independent check

For a degree-$d$ polynomial $B$ in $t$ with $0\le B\le M$ on $[0,1]$, interpolation at $j/d$ gives

$$
\frac{| B^{(j)}(a)|}{j!}\le M\binom dj\frac{2^d d^d}{d!}
\qquad (0\le a\le1).
$$

The reciprocal Lagrange denominators sum to the last factor. The coefficient of $u^j$ in each Lagrange numerator evaluated at $a+u$ is bounded by $\binom dj$. The Bernstein controls of $u^j$ lie in $[0,1]$, so each control of $B(a+h u)$ differs from $B(a)$ by at most $M16^d h$ for $0\le h\le1$. The inequality follows by summing over $j\ge1$ and using $d!\ge (d/3)^d$. Thus a cell of length $2^{-w-4d-2}$ with the largest remaining upper bound requires no further split for relative precision $2^{-w}$. The checker uses extra bits for product and ratio errors and checks the requested final relative width before returning.

The independent checker accepts 2 to 32 slots, 1 to 24 root copies and 8 through 256 bits. It has explicit limits on states, transitions and coordinate sizes. A workload limit supplies no evidence of infeasibility. See `exhaust.py` for the precise thresholds and the supplementary tests for equality of algebraic maxima.

## Lean coverage

With Lean 4.19.0 and [Mathlib at c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) on the search path run

~~~sh
lean -j 1 lean/Prices.lean
~~~

All 183 printed dependency lists were checked. Only the standard axioms of propositional extensionality, classical choice and quotient soundness occur. The proofs include the following results.

| Part of the argument | Declarations in namespace `Prices` |
| --- | --- |
| Margins and symmetry | `table_capacity`, `prescribed_exists`, `sort_slots`, `reduce_table` |
| Integer cuts and contradictions | `flat_valid`, `table_probe`, `sample_excluded`, `discounted_refutation` |
| Splits and line evidence | `tree_sound`, `line_coverage`, `table_convex`, `whole_line` |
| Products and exact ties | `table_identity`, `table_unit_iff`, `signature_tie`, `local_exact` |
| Error budget and conclusion | `table_guard`, `table_optimal`, `table_report`, `table_bits` |

These are mathematical implications under their hypotheses. The numerical enclosure and witness hypotheses, equations describing the current branch and tie evidence must be valid. The file does not certify the Python source, the complete arithmetic of the norm oracle, the search complexity or the trace experiment.

## Typesetting

Run pdfLaTeX three times on `prices.tex` in the source directory. The three illustrations use TikZ. In a checkout with the matching TeX installation, verify the source archive and PDF by running `python3 -BSO build.py --match`.
