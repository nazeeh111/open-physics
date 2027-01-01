# Where is the best probe pair?

The [reference calculation](quota_exact.py) bounds the best lower certificate obtainable from **one count quota, one pair of probes per class, and no further questions**. It handles equal degrees and degrees differing by one. It uses rational arithmetic, real root isolation and the sorted formula in the article. The [rectangle implementation](../fast/README.md) gives a separate way to check the same quantity.

Start with [five roots](switch-case.json) whose best pair is inside the square. At that pair two rows exchange their order. Solving for stationary points of the rows separately would miss the answer.

```sh
python3 -BSO quota_exact.py switch-case.json --bits 52
python3 -BSO quota_exact.py switch-case.json --check records/switch-case.json
```

These commands use only the standard library. The examples were checked with Python 3.12. The [finite search argument](proof.md) explains why the algorithm covers the full continuum.

## A maximum on a switching curve

Number the sites from zero in input order. Each site has one occurrence. The real parts and squared imaginary parts are

| Site | Real part | Squared height |
|---:|---:|---:|
| 0 | −1 | 0 |
| 1 | 1 | 0 |
| 2 | −7/8 | 1/256 |
| 3 | −1/16 | 1/256 |
| 4 | 7/8 | 5/128 |

Take the first factor to have degree two. The group consists of sites 0, 2 and 3. Rows containing at most one group member use the first probe pair. The remaining rows use the reversed pair. The [algebraic record](records/switch-case.json) isolates a single maximizing ordered pair for this canonical first class. It lies near

$$
 (x,y)=(-0.2990390585965442,\ 0.5267386296833645)
 \quad\text{on}\quad y=-\frac{13+120x}{120+256x}.
$$

On this curve the rows selecting sites 1 and 2, or sites 1 and 3, have the same price. The derivative numerator has degree ten. Removing two factors that give zero prices leaves a stationary equation of degree eight. [The tests](tests.py) independently expand the two products after substitution and verify a unique critical point in the reported bracket. They also certify that no other switch crosses that bracket.

The best quota bound lies in **[1.0576854432787563, 1.0576854432787565]**. The actual minimum over allocations lies in **[1.3118125867581102, 1.3118125867581103]** by separate exact Bernstein bounds. This example exhibits both an interior switch and a gap between the best quota proof and the best allocation. It was selected by a small exploratory search. The exact checks use the saved rational input.

## Input and output

The input is a JSON object with exactly two keys. Set `k` to 2. Each entry of `types` is `[real part, squared imaginary part, multiplicity]`. Use integers or quoted rationals for coordinates. Combine coincident sites and use positive integer counts totaling at least two.

```json
{"k":2,"types":[[-1,0,1],[1,0,1],["-7/8","1/256",1],["-1/16","1/256",1],["7/8","5/128",1]]}
```

For total degree $n$, the chosen row has $\lfloor n/2\rfloor$ entries. The other factor takes its complement. Write $Q_i(t)=(t-a_i)^2+h_i$ and $H=\max_{[-1,1]}\prod_i Q_i(t)$, with occurrences repeated. The checker reports intervals for the price divided by $H$ as `lambda_squared` and for its nonnegative square root as `lambda`. The latter is the amplitude quantity $\Lambda$ in the article. `--bits b` requests absolute width at most $2^{-b}$ on both scales, with default $b=40$.

| Status | Meaning |
|---|---|
| `strict` | A rational witness certifies a bound above one. |
| `unit` | The best quota bound equals one. The allocation minimum may be larger. |
| `enclosed` | The interval touches one and has positive width. The requested precision has been met, but strictness is undecided. |

`full_squared_norm` encloses $H$. The full product at `full_lower_at` supplies the rational lower test used internally before outward display rounding. In a strict record the rational `witness` certifies the lower end of the displayed squared cost interval. `group` gives zero-based site numbers. `quota` is the maximum permitted count in the first class. The second class uses the opposite order of the two probes. The probes can coincide with real zeros of individual factors. The code prices products directly, so such witnesses remain meaningful.

The `contenders` in a strict record cover every maximizer of the canonical first-pair objective. Each coordinate enclosure has width at most $2^{-b}$. Every entry describes at most one candidate. A sole survivor proves uniqueness of that ordered pair. Multiple entries can describe the same point or include spurious candidates. A row in a candidate describes its generating equation. To find an actual certifying group use the witness. Its rational point may differ slightly from the algebraic maximizer.

## Reproduce the evidence

```sh
python3 -BSO tests.py
python3 -BSO study.py
```

The first command runs exact arithmetic, multiplicity, zero-distance, repeated-switch and finite-grid checks. It also compares the default search with `--all-arcs`, which disables the strip shortcut and includes unnecessary stationary tests on smoothly continuing rows. The second command expects the companion `fast` folder beside this directory. Supply `--fast PATH` to locate it elsewhere. It recomputes every answer in [the comparison table](records/results.csv) at 52 bits and checks the rectangle proofs against the unrounded rational intervals. `--make NEW_DIRECTORY` writes freshly generated reports to a new directory.

The first ten comparisons use the [existing rectangle cases](../fast/cases/results.csv). The last one uses [a new rectangle proof](switch-case.proof.json) at 14 bits. The study also checks that proof independently with the all-labeled Bernstein audit, prices every feasible count row against every reported strict witness, and compares the full norm with independent Bernstein bounds for degrees through 14.

The [new rectangle](switch-case.proof.json) can be regenerated separately with a fresh output path.

```sh
python3 -BSO ../fast/rect_search.py switch-case.json new.proof.json --bits 14 --steps 6000
python3 -BSO ../fast/rect_check.py switch-case.json new.proof.json --complete
```

This is an exact enclosure method for small reference problems. It uses no spatial grid for the continuous upper bound. The command `--check` performs full deterministic recomputation. For a second proof method use the rectangle files. Runtime can grow rapidly with the number of distinct sites. Integer products can have bit length proportional to the total degree even if there are few sites. Very large counts can exceed the interpreter's integer-to-decimal conversion limit. For example, the squared norm for 7,143 copies of the root at 1 needs 4,301 digits, beyond the default limit on Python 3.12. A failed command supplies no certificate. Increasing precision can settle a close strict case, but an exact equality need not be recognized by interval comparison.
