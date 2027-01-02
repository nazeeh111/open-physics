# Exact regrouping of polynomial factors

Put a fixed list of roots into equal packets. Later, a user may combine whole packets into groups and normalize each group separately on an interval. The **squared cost** is the product of the squared group norms divided by the squared norm of the whole polynomial. All prices returned here use that convention.

For example, three zeros at 0 and five at 5/6 make four packets of size two. On [0,1], the worst squared cost of a two-against-two split falls from about 4722.37 to 1.72 by spreading the three zeros at 0 across different packets. The second assignment is optimal for both possible split sizes.

The main text is [regroup.tex](regroup.tex). The release includes [the PDF](regroup.pdf), [the source bundle](arxiv/regroup.tar.gz), code in [software](software/) and exact inputs and certificates in [cases](cases/). In the unpacked source bundle, run the software commands below from `anc/` and the LaTeX command from the root of the extraction. The build utility, PDF and release archive are repository files only.

## Which tool to use

| Situation | Method | Guarantee |
|---|---|---|
| At most two sites | `twosite.py` | An optimal assignment and a worst grouping for arbitrary lists of group sizes at real rational sites. Also bounds the worst possible price over all two-site inputs. |
| Repeated or reflected roots | `plan.py` | A safe reassignment for all grouping rules. Optimal for two sites and for the detected common-peak case. |
| Roots in the critical strip | `strip_partition.py` | One greedy assignment meeting all sharp worst-case bounds. Its price is exact for every specified grouping family. |
| Two points fixed before assignment | `pair_partition.py` | A simultaneous construction for all split sizes, exact numerator and interval denominator. The guarantee only tests the specified points. |
| Any given assignment | `solve.py` and `verify.py` | Continuous upper and lower certificates for the largest squared cost at every binary split size. |

For two rational real sites, the solver gives an exact rational squared price and a maximizing grouping. With nonreal sites specified by rational real parts and rational squared imaginary heights, the general checker encloses continuous binary prices on a given assignment. The mathematical reduction to cubic critical points in Section 2 does not require a real-site restriction. The software uses enclosures for the general complex case.

The tests run with standard Python 3.12, including optimized mode. No packages are needed. The root list is an input. There is no numerical root extraction. Applications with uncertain roots require their own enclosures.

## Certify every binary split

Run the stored example.

```sh
python3 -BOS software/verify.py cases/spread.json cases/spread.proof.json \
  --inventory cases/cluster.json --relative 1/10000
```

The two output rows enclose the worst squared costs for one and two packets on the smaller side. The inventory option checks that regrouping preserves the degree, the interval and the multiset of quadratic factors. The relative parameter limits upper divided by lower to at most 1 plus that parameter.

To produce and check a new assignment, choose unused output names.

```sh
python3 -BOS software/plan.py cases/cluster.json proposed.json
python3 -BOS software/solve.py proposed.json proposed.proof.json --relative 1/10000
python3 -BOS software/verify.py proposed.json proposed.proof.json \
  --inventory cases/cluster.json --relative 1/10000
```

The JSON grammar uses two rational strings for the interval endpoints and at least two nonempty packets of equal length. Each entry `["a","h"]` represents the squared distance `(x-a)^2+h`, with **squared** imaginary height `h >= 0`. Integers and fractions with positive denominators are accepted. For example, roots 1/3 and 2+i/2 can be stored as follows.

```json
{"interval":["-1","1"],"packets":[[["1/3","0"]],[["2","1/4"]]]}
```

The planner balances two sites exactly. With more sites it tries to keep whole reflected pairs together at a shared peak, then tries integral averaging on up to 64 sites. Otherwise it returns the input. Averaging can stop short of optimality. The solver uses rational Bernstein coefficients, shared cell corners and ratio sorting. Its checker converts powers independently and uses integer dynamic programming. The two programs share the input grammar, with no cross-import between algorithms. The certificate includes a digest of the input, point witnesses and two binary trees in preorder. A period denotes a leaf and an asterisk denotes a bisection. Alternating axes and visiting the lower half first specify every cell.

The solver defaults to 30,000 visited tree nodes across the two covers. Increase `--limit` for harder problems. At its node budget or depth limit of 180 the solver stops without producing a certificate. Large integer inputs also face the host's memory and Python integer-string conversion limits. The asymptotic cell bound in the paper is for a fixed polynomial and uncapped refinement.

## Exact assignments for two real sites

A shape gives the positive numbers of packets in the later groups. In the following example, `(1,3)` and `(2,2)` allow every binary split. Supply a nonempty collection. Each shape must have at least two positive parts summing to the number of packets. The labels in the result index the returned balanced assignment starting at zero.

```sh
PYTHONPATH=software python3 -BOS - <<'PY'
from packet_io import read
from twosite import optimum, envelope
from fractions import Fraction
data = read("cases/cluster.json")
price, assignment, groups = optimum(data, [(1, 3), (2, 2)])
print(price, groups)
print(assignment)
lo, hi, counts = envelope(4, 2, [(1, 3), (2, 2)], Fraction(1, 10000))
print("Possible worst minority counts across all two-site inputs", counts)
PY
```

The first price is the exact rational `68719476736/7119140625` for the supplied sites. The last line concerns the separate maximum over possible site locations and counts. Its answer is `(2,)`. The envelope brackets also apply to complex sites. They use integer bisection, and their operands can become large. For fixed complex sites, use the balancing rule in `plan.py` and the binary checker for continuous enclosures.

## Strip and prescribed-point routines

Both interfaces use integer triples `(a,b,c)` with `c>0` for the root `(a+i*b)/c`. Every occurrence has its own zero-based index. This interface uses the imaginary coordinate itself. The JSON interface above stores its square.

```sh
PYTHONPATH=software python3 -BOS - <<'PY'
import strip_partition as strip
import pair_partition as pair
roots = [(-1,0,3)]*2 + [(0,0,1)]*3 + [(3,0,5)]
packets = strip.assign_strip(roots, 2)
print("Strip grouping and witness", strip.regroup_certificate(roots, packets, [(1,1)]))
print("Alternative grouping", strip.squared_binary(roots, [[0,1,5], [2,3,4]]))
tests = [(0,0,1), (1,0,1), (1,0,10**15), (1,0,2)]
packets = pair.assign(tests, 2)
print("Prescribed tests", pair.certificate(tests, packets, refinement=2))
PY
```

The first domain is [-1,1] and requires `2*a*a <= c*c`. The two strip prices are 4 and 1. This example distinguishes optimal worst-case guarantees from pointwise optimality when packets contain three or more roots. The exact strip routine returns the squared price, the selected shape index and the groups of packet labels. The strip routine also allows a one-group shape `(d,)` with squared cost 1. The alternative procedure `strip_trials.py` is retained as a test baseline.

The second domain is [0,1] with the two **endpoints** as prescribed tests. The final interval is [0,0] because a packet vanishes at both tests. The continuous group norms are still positive. For two roots per packet the procedure pairs opposite original ratios, including zeros and infinities. For larger packets it can use an outward perturbation during construction. Final scores always use original roots. `improve` optionally searches for exchanges that improve at least one selection size without worsening any other. For a general pair of distinct rational test points, rescale their segment to [0,1]. If the original interval is larger, using only that segment for the denominator gives an upper bound.

## Reproduction and scope

```sh
python3 -BOS software/replay.py --match --timings
```

This runs the following suites, compares stdout with the records in `cases/*.txt` and verifies the generated figures. The optional timings describe the current run. Omit `--match` to read the stored general certificates without regenerating them. Pass `--only pair` or another suite name to resume one stage. Each stage is independent.

| Suite | What is checked |
|---|---|
| general | Six continuous certificates, Gaussian error and trial arithmetic, 105 labeled pairings, 2,009 zero and tie cases, count mixing and 14 rejected corruptions or overclaims |
| profile | 12,339 two-site multiplicity profiles and 128 grouping shapes |
| twosite | 1,089 inputs with group shapes by labeled enumeration, 232 envelope refinements and malformed inputs |
| greedy | Vertex bounds, row orders, equality supports, admissible shapes, returned group witnesses and a strict pointwise gap |
| trials | Comparison arithmetic for the earlier procedure using trial assignments, exact witnesses and rational inputs |
| pair | Clipping, exceptional roots, 99 small exhaustive comparisons and larger examples up to 256 roots |

`charts.py` checks that the two generated TeX files reproduce the saved certificates. For the logarithmic plot, integer powers verify the displayed precision after the locations are proposed numerically. These computations cross-check the proofs. There is no claim of formalization in a proof assistant.

The windowed purity example reuses the [fixed filter and its error calculation](https://github.com/nazeeh111/open-physics/blob/b53ab2c03c421d3f387a01065983f393c4e80ebb/problems/parallel-qsp/tradeoffs/factor/POLISH.md). The comparison here regroups 32 packets into two factors. Its trial numbers are sufficient budgets for independent bounded scores at the indicated precision. They do not establish minimum sample counts, hardware performance or optimal approximation degree.

## Build the paper

The source-only build needs pdfLaTeX with AMS-LaTeX, Latin Modern, TikZ, mathtools, microtype, geometry, booktabs and hyperref. In the directory containing `regroup.tex`, run the following command three times.

```sh
pdflatex -no-shell-escape -halt-on-error regroup.tex
```

In the repository, `python3 -BOS build.py --match` checks the named archive members, rebuilds from the archive in a fresh directory, checks the final log and compares the PDF with the existing one. A byte comparison depends on matching the TeX and font versions. The release uses pdfTeX 1.40.29. The maintainer option `--write` creates the archive and PDF after a second build from the TeX files alone agrees. The archive uses an explicit list in `members.txt`.
