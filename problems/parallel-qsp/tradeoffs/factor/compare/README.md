# When a good split can be proved optimal

Two balanced factors of a degree-2,046 amplitude leave $\binom{2046}{1023}/2$ possible allocations of distinct roots. Can we prove that a promising allocation is best without enumerating them?

On all **16 heat filters** and all **four other inputs** in the [two-group study](../../../lift/README.md), the [portable factorizer](../POLISH.md) chose the exact same counts as the established minimizing allocation, up to exchanging the two factors. On the heat family the two-group solver supplied the stronger proof and took less CPU time in each comparison. Other inputs show ways to combine the methods.

* [A single quota](criterion.md) sometimes suffices. In a vertical strip we can decide whether **any** such cut, with **any** two probe pairs, can improve the universal bound $K\ge1$. Every successful test gives an exact allocation. Six examples here use a better cut than the default division by sign.
* [An initial allocation](#passing-an-allocation-to-a-branching-search) can help even when more cuts are needed. With eight bisections on a mixed example, adding the portable result reduced the upper bound from 1.606 to 1.536 and raised the lower bound from 1.091 to 1.497. A separate proof establishes the actual optimum.
* [A parity example](criterion.md#a-successful-family-and-a-limitation) has minimum $9/8$ yet no single quota can certify even $K>1$. A tiny displacement in [another example](../examples/near.json) reveals an actual miss by the heuristic.

[All 34 comparison rows](results.csv) · [Branching comparison](branches.csv) · [Recorded CPU times](cpu.csv) · [Reproduction](#reproduction)

## Try the proof transfer

Run from `tradeoffs/factor/compare` in a full `parallel-qsp` checkout with Python 3.12. The replay and both solvers use only the standard library. Start with a 15-root example. The exporter supplies the same ordered input in the two native formats.

```sh
out=$(mktemp -d)
python3 -BSO export.py odd-7 "$out/example"
e="$out/example"
python3 -BSO ../factor.py verify "$e/inventory.json" "$e/polish.json" \
  --native --backend polish --bits 32 --eta 1/100
python3 -BSO ../../../software/lift_check.py "$e/sites.json" "$e/lift.json"
python3 -BSO cut.py "$e/sites.json" "$e/new.json" --incumbent "$e/polish.json"
python3 -BSO ../../../software/lift_check.py "$e/sites.json" "$e/new.json" --exact
cmp "$e/new.json" "$e/adapted.json"
```

Here `polish` finds an allocation of cost about **1.092532**. Its own proof establishes feasibility and improvement over cyclic. The initial two-group solver obtains an interval from 1 to about 1.152112. The new quota proves the portable allocation optimal with no further bisections. The independent reader checks the returned cover and norms again.

The [cut command](cut.py) also works without `--incumbent`. Its input is the two-group `{"k":2,"types":[[a,h,count],...]}` format. Specify rational numbers as integers or quoted fractions and give **squared** heights $h$. The compact `E` endpoint records in the existing reader require $|a|\le1/2$. This export limit is narrower than the mathematical theorem, which holds through $|a|\le1/\sqrt2$. The output deliberately leaves the separate height test unknown. If no quota improves the bound one, the command exits without producing a proof. An optimal allocation may still exist at one or above it.

## What the comparison measures

For the amplitude $P=P_1 P_2$, the normalized cost is $K=\|P_1\|_\infty\|P_2\|_\infty/\|P\|_\infty$ on $[-1,1]$. Both solvers use the same exact quadratic factors, in the same order, and first and second degrees $\lfloor n/2\rfloor$ and $\lceil n/2\rceil$ up to exchange. No prescribed site radii, inserted roots or coefficient approximations enter the comparison.

The **portable** solver proposes assignment changes by sample profiles and checks them by continuous log bounds. It guarantees strict improvement over the cyclic baseline for any changed table. It can also certify certain exact optima such as cost one. The **lift** solver minimizes fixed-probe products on classes of allocations and verifies upper bounds on complete interval covers. It can prove a winning choice or give a partial interval. The [earlier comparison](../../../software/lift_compare.py) addresses price cuts, count search and half-product enumeration separately.

Both solvers receive a bit parameter of 32 except the repeated run at 96 on the near tie. For `polish` this sets a log-cost accuracy. For `lift` it sets the relative tolerance of a squared norm and an endpoint calculation can be exact. Equal bit parameters do not imply equal interval widths. The lift method uses the published number of bisections for the 20 earlier examples, including nine for `window` and five for `notch`. Elsewhere the main comparison records the initial lift state. Additional runs are labeled separately. These selected examples do not estimate a population success rate.

In [results.csv](results.csv) the two $K$ intervals enclose the **chosen costs**. A row marked `exact` proves a minimizing assignment in that method's own record. A zero in that column can accompany a true optimum. The `comparison` column gives `same` for identical counts up to exchanging the slots, `tie` for a separately proved tie, and the lower-cost method when the costs differ. The additional checks are described below. Two runs at different precisions share the same near-tie input.

### Heat filters

For these 16 filters the exact rows agree even before using the new candidate selector. The archived lift result already proves optimality with two class bounds. The portable records alone certify feasible splits on these examples. The [heat calculation](../../../software/lift_bench.py) is replayed to check the exact formulas and the approximation parameters.

| Roots | Drift | Shared $K$ rounded | Sufficient trials | Portable solve CPU s | Lift solve CPU s |
|---:|---:|---:|---:|---:|---:|
| 14 | 1 | 1.280499 | 198,361 | 0.0151 | 0.00230 |
| 14 | 28 | 1.027002 | 82,078 | 0.0134 | 0.00171 |
| 254 | 1 | 1.280282 | 198,226 | 0.318 | 0.0405 |
| 254 | 28 | 1.022339 | 80,597 | 0.325 | 0.0391 |
| 2,046 | 1 | 1.280281 | 198,226 | 4.923 | 0.538 |
| 2,046 | 28 | 1.022325 | 80,593 | 5.760 | 0.555 |

For direct observation the two `rule` columns use the same conservative convention $\lceil 73780 U^2\rceil$ with a certified upper bound $U$ for $K^2$. It suffices for independent ideal readouts of magnitude at most $K^2$, sampling error 0.01 and failure probability 0.05. The number 73,780 rounds $2\log(40)/0.01^2$ up **before** multiplying by $K^4$. Other reports may round later. Rounding of a norm interval alone can cost a trial. All approximation bias is additional.

The largest drift-28 example estimates a polynomial proxy for $\operatorname{Tr}(\rho^2\exp[-\tau(I-\rho^2)])$ with $\tau$ about 1970.8513 and [uniform error](../../../lift/heat/heat.csv) at most 0.0001491430. The existing positive mixture uses 73,780 sufficient trials at the same maximum per-thread degree. Optimizing the direct split alone does not optimize the readout. No trial number here is a computational lower bound.

### Passing an allocation to a branching search

Take the [four-site example](../examples/slack.json), keep its 12 roots, and change the cap from seven to **six** so the balanced feasible sets coincide. Both runs start from the same lift state. One first calls `try_row` with a separately checked portable table. This updates the best feasible value if possible and adds its probes to the candidate pool. Both then get eight binary splits. It is possible for the lower bound to improve because the probe pool changes.

| Run | Bisections | Feasible leaves | Minimum $K$ enclosed, outward | Sufficient trials from upper bound |
|---|---:|---:|---:|---:|
| Initial | 0 | 2 | [1, 1.823750] | 816,206 |
| Original search | 8 | 10 | [1.091890, 1.605990] | 490,806 |
| With portable row | 8 | 7 | [1.497651, 1.535290] | 409,922 |

The two eight-step records remain partial. The [separate profile proof](records/balanced-6.profile.json) certifies the portable assignment as an exact minimizer among the 40 possible first rows. The two rows are $(1,3,1,1)$ and $(2,1,2,1)$ in input order. This comparison fixes the number of bisections. It includes extra work for the initial portable solve and supplies no general runtime guarantee.

### Additional checks and limits

* The [earlier profile solver](../../../software/profiles_check.py) verifies the portable counts on `repeated` and `discrepancy`. On `repeated` the lift starting row costs about 1.034983, compared with 1.002562 for the profile optimum. On `discrepancy` the two methods select the same rows.
* On the [Gaussian purity window](../purity/README.md) the solvers select different partitions. The checker confirms that both keep every reflection pair together. Thus they have the same common peak at $1/4$ and optimal cost one. Only the portable record proves this directly. The lift estimate encloses one, and its upward rounding adds one sufficient trial. This table uses a fixed sampling margin. The [trace-specific analysis](../purity/README.md) treats approximation and centering separately.
* In the near tie the optimum is one. At 32 bits the portable record retains a cyclic row with $K=(1+10^{-20})/(1-10^{-20})$. This is a genuine miss, confirmed by rational endpoint arithmetic. At 96 bits it selects the exact row, although its own record still proves only feasibility.
* The examples named `skew` and `odd` use the explicit four-site family in the [proof](criterion.md). Their six adapted covers require no bisections. Each proves the same assignment as the portable result. In the even cases the [largest odd gap](oddgap.py) selects the cut using the proposed row's two exact maxima. In the odd cases [crossing.py](crossing.py) searches the path of subset exchanges. On the two `lattice` cases the true cost is $9/8$ by parity. No strict single-quota certificate exists.

### Timing

[CPU readings](cpu.csv) are process nanoseconds from one in-memory run of each solver on CPython 3.12.16, arm64. The solve columns exclude the subsequent separately timed proof replay, disk publication and interpreter startup. For branching cases intermediate checks are in the lift solve time. The lift run includes its separate height analysis. No processor isolation or statistical timing claim is made. The difference can reverse with input geometry. On the 256-root Gaussian, the lift solve used 49.32 CPU seconds versus 0.111 for the portable solve. On the 2,046-root heat cases the lift solves were faster.

## Reproduction

Run the following commands from this directory.

```sh
python3 -BSO audit_lifts.py
python3 -BSO tests.py
```

[The audit](audit_lifts.py) reconstructs inputs from the [public cases](shared.py), checks the two saved records with separate readers and compares the regenerated tables byte for byte. It does not execute either search. The 20 archived lift records are read directly from their original directories. The other lift proofs and all portable proofs are bundled in [records](records). The additional profile checks use a separate interpreter.

[The tests](tests.py) compare the quota decision against 378,112 group and quota pairs across 2,041 small prescribed-degree problems. They try labeled subsets, including cuts that split equal coordinates. They check 66 strict certificates, the lattice obstruction, the 22 heat and constructed allocation transfers and damaged evidence. They supplement the mathematical proof.

To regenerate every proposal, supply a new output directory. Use one writer on a local filesystem supporting hard links. Repeat the build command to resume between cases. Generation rechecks completed records and compares the regenerated lift proofs against the original 20 records. The Gaussian case can be slow.

```sh
out=$(mktemp -d)
python3 -BSO build.py "$out/runs"
python3 -BSO audit_lifts.py --root "$out/runs"
python3 -BSO tests.py --root "$out/runs"
```

For a short generation test use `python3 -BSO build.py "$out/short" odd-7 heat-7-28 balanced-6`. A short run does not supply the full audit table. The `.time.json` files are observations and may differ. The stored benchmark runs used the same generator, in separate processes for the Gaussian and the three odd-degree examples.

The supplementary profile proof can be regenerated with the earlier generator in its numerical environment. Verification uses only the standard library.

```sh
python3 -BO ../../../software/profiles.py records/balanced-6.types.json \
  "$out/profile.json" --threads 2 --gap 24
python3 -BSO ../../../software/profiles_check.py records/balanced-6.types.json \
  "$out/profile.json" --threads 2 --gap 24 --winner
cmp "$out/profile.json" records/balanced-6.profile.json
```
