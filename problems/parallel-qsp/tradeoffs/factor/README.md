# Factor a parallel QSP response

[**factor.py**](factor.py) takes a target polynomial or a list of roots, chooses a solver, and checks the returned proof before saving it. The report separates the cost of the chosen factors, what is proved about the best possible choice, and a sufficient trial budget for a specified estimator.

Run the following commands from this directory in a complete [tradeoffs checkout](../README.md). Python 3.12 with the standard library suffices for the first examples and for all verification. Use an empty output directory for new work.

## A first example

```sh
out=$(mktemp -d)
python3 -BSO factor.py inspect examples/window.json
python3 -BSO factor.py solve examples/window.json "$out/window.json" --exact
python3 -BSO factor.py verify examples/window.json "$out/window.json" --exact --probes
```

The [input](examples/window.json) has five root locations and 64 roots in total. Four slots of degree 16 must each keep every count within 1/2 of its mean. The 56 zeros at the origin force 14 per slot. Each slot then takes two distinct nonzero roots. Only six row types are possible.

| Times | −1 | −1/4 | 0 | 1/4 | 1 | Monic factor, up to sign |
|---:|---:|---:|---:|---:|---:|---|
| 2 | 0 | 1 | 14 | 1 | 0 | $x^{14}(x^2-1/16)$ |
| 2 | 1 | 0 | 14 | 0 | 1 | $x^{14}(x^2-1)$ |

The [price certificate](cases/five.json) proves this choice minimizes the product of the four norms. The amplitude cost is about **4.31414**. The [cyclic sweep](cases/sweep.json) is feasible under the same constraints and costs about **10,312.97**. Try `--backend cyclic` on a fresh output path to see the difference.

For larger root inventories, [polish](POLISH.md) tries to improve the cyclic sweep and certifies any gain over the whole interval. It is an optional route. On a [1,024-site input](polish/mixed1024.json) this changes the amplitude cost from about 98.62 to an exact optimum of one.

```sh
python3 -BSO factor.py solve polish/mixed1024.json "$out/mixed.json" --backend polish --exact
python3 -BSO factor.py verify polish/mixed1024.json "$out/mixed.json" --exact
```

## Four ways to give the input

All inputs have positive integer `k` and `q`, the number of slots and the amplitude degree cap. Root inputs require at least two slots. Use JSON integers for counts. Quote nonintegral numbers, for example `"3/7"` or `"-0.25"`. Avoid unquoted decimal numbers. Supply exactly one representation.

| Key | Meaning of an entry | Example |
|---|---|---|
| `sites` | `[real, count]` or `[real, imaginary, count]` | [Three sites](../rates/cases/pair.json) |
| `quadratics` | `[real, count]` or `[real, squared_height, count]`. The latter contributes $((x-a)^2+h)^m$ to the squared polynomial. | [Irrational height and spare capacity](examples/slack.json) |
| `roots` | `[real, imaginary]` for each individual occurrence | [Indexed roots](../strip/cases/sharp-4-2.json) |
| `coefficients` | Entries of the **response** in ascending order. The optional `basis` is `power` or `chebyshev`. | [Chebyshev coefficients](../results/edge-2-4/input.json) |

For root data the command forms a monic amplitude $P$ of degree $n$ between 1 and $kq$. The target is $R=|P|^2/\|P\|_\infty^2$ on the real line. Equal and conjugate sites contribute the same squared distance. Combine them before specifying a radius for a list of sites. The pooled inventory in the JSON report lists real parts, **squared** heights and counts in order of first appearance.

Two optional restrictions apply to root inputs. Use `radius` to bound each absolute count difference from its mean, or `degrees` to prescribe the degree of every slot, including any empty slots. Use only one of these options at a time.

For coefficient data the target keeps the supplied scale. The exact product route requires a nonzero globally nonnegative response of degree at most $2kq$. A rejected proposal alone cannot prove infeasibility. A positive `error` allows explicit approximation methods described below.

## What the exit status means

Use `--json` for full reports. `inspect` displays the proposed route without allocating roots. A successful preview is not a proof of feasibility.

| Exit | For solve or verify | Meaning |
|---:|---|---|
| 0 | Request met | Without flags a feasible split is enough. `--search` requires a global check, possibly an interval. `--exact` requires an optimal assignment. |
| 2 | Error | Invalid data, unreadable proof, unavailable method or a solver limit. Earlier validated checkpoints can still be used. |
| 3 | Pending | A validated search state is available. Continue with `solve --resume`. |
| 4 | Weaker guarantee | A checked result is available but fails the requested search or exactness level. |

In the JSON, `optimal` certifies the choice of factors. The real norm can still need an interval. `bounded` encloses the optimum or bounds the cost ratio while leaving the exact choice unresolved. `feasible` certifies the allocation and its cost. An unfinished price search can give a feasible incumbent. A paused triangle search only supplies a starting triangle.

```sh
python3 -BSO factor.py solve examples/quota.json "$out/job.json" --steps 0
# The expected exit status above is 3.
python3 -BSO factor.py solve examples/quota.json "$out/job.json" --resume
python3 -BSO factor.py verify examples/quota.json "$out/job.json" --exact
```

Each `--steps` limit counts complete strip phases for triangle, price iterations for prices or whole proposal passes for polish. Without a limit, triangle runs to completion, prices uses a budget of 500 iterations per invocation and polish makes at most two passes in total. Other methods can recheck completed records with `--resume` but save no intermediate search state.

On resume, use the same input and output paths and a single writer. The reader first checks the old evidence. It keeps the saved solver settings and budget parameters unless you start a new output. You may change the per-invocation step limit. Verification can require a stronger certificate or recompute a different trial budget while leaving the file untouched. The input comparison ignores object-key ordering but checks array order and the spelling of rational strings.

A `pqsp-factor-3` file contains the input, request, selected backend and its certificate. The reader recomputes what is justified by the evidence. Treat the file as inspectable mathematical data. It does not authenticate who chose the input, settings or measurement assumptions. Supply your own `--exact`, `--eta`, `--delta` and `--tail` when those requirements matter.

## Choosing a method

The automatic policy takes one route. Override with `--backend NAME`. A request for stronger checks may change the automatic choice. The command reports if the selected method cannot meet that request.

| Name | Useful when | What is checked |
|---|---|---|
| [triangle](../triangles/README.md) | At most three sites, counting unused capacity as one. Optional radius. | Up to six row norms and the full norm. Uses the supporting triangle or a boundary certificate. |
| [rows](ROWS.md) | Few possible row types. Handles large binary counts and a radius. | A small LP produces prices and optional parity cuts. A separate reader checks every legal row. Raise `--row-limit` above its default 80 to admit larger lists. |
| [cyclic](ROWS.md) | A fast comparison for any number of slots with a feasible radius. | Regenerates the count sweep and checks its cost. Can prove optimality in simple cases. |
| [polish](POLISH.md) | Up to 256 slots, many real or complex sites, repeated counts, optional radius and spare capacity. | Reconstructs cyclic and verifies the selected count table. Every change strictly improves the continuous cost. Can certify an exact optimum in special cases. |
| [prices](../prices/README.md) | Up to 256 slots, spare capacity, complex sites or prescribed degrees. | Verifies a tree of integer decisions and price cuts. `--interval` permits relaxed cuts and can speed up difficult ties. The dimension can make this expensive. |
| [strip](../strip/README.md) | All real parts have square at most $1/2$ and all slots are full. | Exact endpoint products. Global search through 15 occurrences, or a direct optimum at cap one or two. |
| [clusters](../clusters/README.md) | Full slots at real sites with most roots at two locations. | The complete search accepts up to 16 slots and 100,000 labeled distributions of the remaining sites before degree checks. |
| [three](../rates/README.md) | Compare the older three-site assignments on full slots. | A global table check is available at $k\le12$ and $kq\le100$. |
| [matching](../software/pairing.py) | Quadratic cap, with singles or pairs. | A price for each enclosed root gives a bound on the squared cost ratio. |
| [direct](../software/README.md) | Coefficients or an explicit expansion of a root product. | Checks algebraic root enclosures, bins and compiled factors. Global enumeration through 14 amplitude roots. |
| [carrier, mesh](../software/README.md) | Coefficients with a positive approximation allowance. | Checks the changed response, uniform bias, factors and compiled residual. Allocation claims concern that response. |
| [plan](../software/plan.py) | Coefficients for a comparison of two estimators. | Checks both walk programs. Allocation claims concern the direct arm even if another arm wins on trial count. |

For the first five methods `--bits t` requests an absolute log cost tolerance $2^{-t}$, with $8\le t\le4096$ and default 48. The rows method can give a wider global gap and the cyclic and polish methods generally certify only feasible costs. On verification `--bits` sets a minimum saved precision. Use a new file to solve at higher precision. `--probes` adds rational lower witnesses, including the full polynomial. A probe may approximate a stationary point or represent a cell left unresolved by subdivision. The norm upper bound covers the entire interval.

```sh
python3 -BSO factor.py verify examples/near.json cases/tiny-48.json --exact
# Expected exit 4. The cost interval contains both contenders.
python3 -BSO factor.py verify examples/near.json cases/tiny-96.json --exact
```

In [this near tie](examples/near.json) the outer roots are $\pm d$ with $d=10^{-20}$. Pairing each with zero gives $K=(1+d)/(1-d)>1$. Pairing the two zeros together gives $K=1$. At 48 bits the first choice earns only an interval, correctly leaving exact optimality unresolved. At 96 bits the second choice receives a unit certificate.

For large root inventories start with `inspect`. The automatic choice favors compressed methods. Explicit `direct` and `matching` on roots build a coefficient vector of degree $2n$ and can be prohibitive. The strip method materializes indexed roots. Treat the inputs and proofs as trusted for resource size. The CLI normally uses a 16,384-digit integer conversion limit unless Python's limit was set externally.

## From a split to an estimator

Write $P_j$ for the monic factors and $K=\prod_j\|P_j\|_\infty/\|P\|_\infty$. The JSON reports $K$, $K^2$ and $K^4$. For counts the `rows` entry gives the number of copies of each factor and the multiplicities in that row. Form a factor by taking the product of its linear terms. Dividing any one monic factor by the full norm realizes the normalized response exactly. The `log_K` bounds are integer numerators divided by two raised to `denominator_power`.

For root splits with exact norms the direct cycle has signed payoff bounded by $K^2$. In this model each independent trial uses $k$ copies of the unknown density matrix to estimate $\operatorname{Tr}(\rho^k R(\rho))$. For error $\eta$, failure probability $\delta$ and a separately justified bias reserve $b$, one sufficient range-based budget is

$$
 \left\lceil\frac{2K^4\log(2/\delta)}{(\eta-b)^2}\right\rceil
$$

trials when $b<\eta$. The program rounds upward and reports the resulting sufficient count. The defaults for `--eta`, `--delta` and `--tail` are 1/40, 1/20 and 0.

The count methods also report `finite_divisors`. Divide each factor by its upward rounded norm bound and use the returned `score` for the signed multiplier. If these divisors give true gain $G=\prod_j D_j^2/\|P\|_\infty^2$ and the score is $a\le G$, the implemented response is $aR/G$. Its extra bias is at most $1-a/G$. The check bounds $G$ from above even for repeated rows. It then substitutes $a^2$ for $K^4$ in the range budget and subtracts the bias allowance from the available error. A null trial count means the allowance exhausted the margin. A count like `123e+456` is the exact integer 123 followed by 456 zeros.

The walk-call upper bound multiplies the number of trials by $k$ and the per-trial parallel query depth. These are sufficient guarantees for ideal readouts. Actual circuits, sampling errors beyond the stated assumptions and computational lower bounds require separate analyses. The [original parallel QSP paper](https://arxiv.org/abs/2409.19043) introduces the factorization model. The [readout analysis](../paper/readout.tex) explains why second moments can improve the range budget.

### Coefficient generation and walk comparison

Install the optional [NumPy dependency](../software/requirements.txt) in your preferred Python 3.12 environment for these generators. Leave off `-S` during generation.

```sh
src=../results/edge-2-4/input.json
python3 -BO factor.py solve "$src" "$out/changed.json" --backend carrier --search
python3 -BO factor.py solve "$src" "$out/walk.json" --backend plan --search
python3 -BSO factor.py verify "$src" "$out/walk.json" --eta 3/100 --delta 1/100 --tail 1/100
```

The direct product proof stores the chosen bins under `certificate.bins[choice]` and the dyadic factors under `certificate.compiled.factors`. Use the compiled multiplier with these factors. Its checked residual and any change of response both eat into the sampling margin. For a root product expanded to coefficients, the program also divides the multiplier by an upper bound on the raw product norm and includes the normalization error.

Writing $\alpha$ for one quarter of the input error, the carrier is $R+\alpha(2+T_{2kq})$. The mesh variant admits an additional nonzero perturbation with sum of absolute Chebyshev coefficients at most $\alpha/2$. The checker verifies the actual change over the whole interval. A permitted approximation budget does not trigger either change automatically.

The plan compares a product estimator with scores on all outcomes. At cap two and response degree above 28 it uses a matching certificate for the direct arm. `budget.reports` lists trial counts using second-moment bounds, with separate range estimates. The command selects the cheapest sufficient trial count among the verified candidates. The [reference menu](../planning/budgets.csv) for the example above gives 302,535 product trials and 11,852 all-outcome trials at the default settings.

### Entropy with a spectral promise

The [entropy study](../paper/experiments.tex) uses a trace with $k=3$ and assumes every nonzero eigenvalue is at least $1/3$. To estimate the entropy in natural units subtract the estimated trace from $\frac12\sum_{j=1}^{25}1/j$. Reserve $(8/9)^{26}(9/52)$ for truncation. The following replays the stored programs without NumPy.

```sh
python3 -BSO ../software/menus.py --export entropy-3-8 --output "$out/entropy.json"
tail_bound=$(python3 -BSO -c 'from fractions import Fraction as F; print(F(8,9)**26 * F(9,52))')
python3 -BSO factor.py verify ../results/entropy-3-8/input.json "$out/entropy.json" \
  --native --backend plan --tail "$tail_bound"
```

Under this assumption the [saved budgets](../planning/budgets.csv) give 4,035,158 product trials and 4,034,303 all-outcome trials. A small improvement here need not recur on other spectra or target polynomials.

## Reproduce the evidence

```sh
python3 -BSO tests.py
python3 -BSO polish_tests.py
python3 -BSO polish_study.py
python3 -BSO comparison.py
python3 -BSO row_study.py
python3 -BSO replay.py
python3 -BO tests.py --generate
```

* [tests.py](tests.py) checks valid, interrupted, damaged and re-priced requests. The last invocation also generates the numerical proposals.
* [The polish study](POLISH.md#reproduction) checks ten root inventories and compares the optional route with 8,400 exact small partitions over 60 further inputs.
* [comparison.py](comparison.py) rechecks [19 benchmark rows](cases/comparison.csv) from the saved evidence. Use `--make NEW_DIR` for a fresh run of the local searches and `--make NEW_DIR --resume` to continue. The six records from earlier studies remain read-only.
* [row_study.py](row_study.py) independently enumerates 5,125,032 labeled allocations across 512 small inputs. It uses exact rational endpoint costs, checks 1,024 returned allocations and verifies finite divisors and sufficient budgets.
* [replay.py](replay.py) reads 98 allocation certificates from the sibling studies and checks all 21 walk budgets across seven menus. This can take substantially longer than the first examples.

### What the benchmarks show

| Input and constraint | Checked result | Evidence |
|---|---|---|
| Four slots, 16 roots each, endpoint roots forced apart | $K\approx28{,}393.6782$ | [Separate slots](cases/apart.json) |
| Same polynomial, free endpoint pairing | $K\approx4.275968$ | [Paired slots](cases/paired.json) |
| Three root locations, six slots at cap two | $K^2\approx944.740034$ by a triangle and by 12 count tables | [Triangle](cases/pair.json) and [enumeration](../rates/cases/pair.proof.json) |
| 300 million real roots | $K\approx18.02444$ | [Cluster certificate](../clusters/cases/endpoint.proof.json) |
| Five locations and $k=q=10^{128}$ | Six legal row types suffice for an exact allocation certificate | [Compressed proof](cases/wide.json) |

In the small row study the price solver selected an exact minimizer in all 512 cases. Its own evidence certified the exact choice on 488, with intervals on the other 24. The cyclic baseline achieved the same minimum on 419 inputs. The comparison covers a deliberately bounded test distribution with real parts between $-3/5$ and $3/5$. The [vertical strip lemma](../strip/scalar.tex) gives a continuous endpoint formula there. The program uses that formula to compare rational costs independently of the peak oracle and the LP. The [row method](ROWS.md) explains the certificate, the special integral relaxation and the limits of this evidence.
