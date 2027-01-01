# Testing the reduction from integer partition

These two examples check the arithmetic behind the hardness theorem for **unequal prescribed degrees**. Each polynomial has 20,480,064 root occurrences and only 66 distinct quadratic factors. Its first degree is 129. The files store multiplicities, so no array of twenty million roots is needed.

A successful single quota proves a lower bound strictly above one by dividing the allocations into two classes and testing each class at a pair of probes. The theorem gives a construction for which this is possible exactly when the input integers can be split into equal sums. The examples use both rational squared heights and a second version with rational imaginary parts.

## Replay

Use Python 3.12 and its standard library in this directory.

```sh
python3 -BSO part_check.py cases/yes.json cases/yes.record.json --subset cases/subset.json
python3 -BSO part_check.py cases/no.json cases/no.record.json
python3 -BSO part_tests.py
python3 -BSO part_tests.py --generate
```

The [checker](part_check.py) reads the integers and the record, reconstructs the normalized polynomials and checks the tuning for both versions. The optional subset file gives a list of zero-based indices into the original integers. With it, the checker separately minimizes the two class prices at the indicated probes using the sorted ratios of the quadratic values, once before rounding the heights and once afterwards.

The [test program](part_tests.py) independently computes attainable integer sums on the two small inputs. It checks 18 damaged records and 120 dyadic power enclosures. With `--generate` it also reconstructs both records and checks four additional inputs. The checker itself imports no generator.

## Two outcomes

Write $Z$ for the maximum of the unperturbed one-variable function in the hardness construction. It must satisfy $1+\epsilon/10\le Z\le1+\epsilon/6$. The following bounds use exact fractions throughout.

| Input | $1/\epsilon$ | $10^4(Z-1)/\epsilon$ | Outcome for the best quota |
|---|---:|---:|---|
| [Integers 1 through 32](cases/yes.json) | 236,584,960,000 | [1317, 1318] | $\Lambda^2>1+\epsilon/30$ |
| [A residue obstruction](cases/no.json) | 4,347,725,414,400 | [1308, 1309] | $\Lambda=1$ |

For the first list, the [supplied subset](cases/subset.json) takes the eight smallest and eight largest entries. Their sum is 264, half the total. The checker bounds all four class minima below by $1+1317\epsilon/10000$ after normalizing the full product to have maximum one.

For the second list, the first thirty entries are multiples of four and the last two are 129 and 135. The required half-sum is 1,062, which is two modulo four. The only attainable residues are zero, one and three. The theorem therefore excludes every strict quota on both versions of this input. This conclusion uses the analytic proof of the reduction. The arithmetic checks alone do not search the continuum of probes.

## Inspect the construction

The [positive](cases/yes.record.json) and [negative](cases/no.record.json) records use the same format.

* `m` and `n` are the first degree and total amplitude degree. The second degree is $n-m$.
* The ordered entries of `quadratics` are $[a,h,c]$. Each represents $c$ copies of $(x-a)^2+h$, with $h$ a squared height. The first two sites are the reflected factors and the remaining sites are the factors indexed by the perturbed integer weights.
* For the rational-height version, replace $h$ in entry $i$ by the **square** of `heights[i]`. The underlying root then has exactly the real part $a$ and the stated dyadic imaginary part. The checker verifies upward rounding to within $\epsilon/(10^4 n)$, together with the symmetry and decay of the two repeated factors.
* `delta` is the common tuning parameter. `interval` is a rational bracket for the positive stationary point of the unperturbed function $J_0$. Signs of its logarithmic derivative check the bracket. To bound $Z$, the checker uses the monotone directions of $M$, $B$ and $N$ on this interval. The large power of $M$ is evaluated by repeated squaring with downward and upward dyadic rounding.
* The witness probes for the positive example are $(1,s)$ and $(-1,-s)$, where $s$ is the left endpoint of `interval`. The group contains all copies of the first repeated site and the complement of the padded subset among the remaining sites after the two repeated sites. Its cap is $2p$, with $p=32$ here.

## Generate a fresh instance

Supply a nonempty JSON list of positive integers. Short lists are padded to length 32 and then extended by an equal number of zeros. The [generator](part_build.py) needs no solution of the integer problem.

```sh
out=$(mktemp -d)
python3 -BSO part_build.py cases/yes.json "$out/new.json"
python3 -BSO part_check.py cases/yes.json "$out/new.json" --subset cases/subset.json
cmp cases/yes.record.json "$out/new.json"
```

The large multiplicities arise from the reduction's explicit constants. They are a way to test the estimates on compact input. The examples establish neither hardness of the underlying unrestricted allocation nor any lower bound for quantum computation.
