# Proving a minimum with two endpoint values

A root of a complex amplitude contributes the quadratic
$$Q_i(x)=(x-a_i)^2+h_i,$$
where the height input $h_i$ is the **square** of the imaginary part. If

$$1+a_i^2+h_i \ge 4a_i^2+2|a_i|$$

holds at every site, every subproduct reaches its maximum at $-1$ or $1$. The two factors can peak at different ends. The inequality follows from the weighted harmonic mean of the two endpoint values. The [Lean proof](../lean/PQSP/Ratio.lean) establishes the continuous maximum, the allocation recurrence and its optimality test.

For other root lists the [general optimizer](../software/README.md) and [affine upper bounds](../lift/) remain available.

## The result on four heat filters

The target is $\operatorname{tr}(\rho^2\exp(-m(I-\rho^2)))$. The two amplitude degrees are $m$, the response degree is $4m$, and the absolute trace bias is at most $m/[7(m-1)^2]$. The [inputs and exact bounds](study/summary.csv) and [comparisons](compare/comparison.csv) use the same four rational inventories.

| $m$ | Unordered splits | Optimal cost $K_2$ to 7 decimals | Trial rule after alternating | After 8 count cuts | After polishing | Optimal direct | Positive mixture |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | 1,716 | 1.0408326 | 226,261 | 86,589 | 86,590 | 86,589 | 73,780 |
| 15 | 77,558,760 | 1.0408309 | 164,271 | 119,265 | 86,590 | 86,589 | 73,780 |
| 31 | $2.327\times10^{17}$ | 1.0408238 | 311,643 | 119,265 | 86,589 | 86,586 | 73,780 |
| 63 | $3.017\times10^{36}$ | 1.0407950 | 226,262 | 86,589 | 86,588 | 86,577 | 73,780 |

The [score verifier](../software/ratio_check.py) proves the optimal **direct** cost on the entire interval for all four. In the last case, a [736-byte proof](study/pair-63.proof.json) uses 442 final score groups. The reader recomputes 1,446,596 transitions and at most 11,720 groups in a layer. Certificate size excludes the input.

The two comparison methods are the [count search](../lift/) with eight additional binary cuts and [polishing](../tradeoffs/factor/POLISH.md) with both stages completed. Neither run proves a minimum. The first row shows how different costs can give the same integer trial count. The [join solver](../joins/) independently certifies a winner from polynomial coefficients for $m=7$ and $15$ with two cuts in each case. The larger two inputs exceed its default degree limit. These operation counts and file lengths do not compare elapsed time. The join proof also handles the extraction of roots.

### What the trial counts mean

We use the same rule on all rows. For independent ideal outcomes of magnitude at most $A$, $\lceil73780A^2\rceil$ trials suffice for sampling error 0.01 at confidence at least 95 percent. Add approximation bias separately. A direct choice has $A=K^2$, so the optimal row for $m=63$ uses 173,154 ideal state copies for the specified two-copy readout. Mixed parity is allowed subject to implementing the normalized amplitudes.

The normalized response has positive even coefficients that sum to one. A probability mixture of the corresponding even monomials at the same degree cap gives $A=1$. That representation wins on all four heat filters. For an example in which direct factorization wins by a large margin, see the [frequency-4096 comparison](../tones/) with its specified serial cap and signed dictionary. These are sufficient ideal bounds. No device measurements, hardware timing or variance lower bounds enter the comparison.

## How the certificate works

For a root occurrence take the endpoint ratio $r_i=Q_i(1)/Q_i(-1)$ and give it any integer score. One possibility is the nearest integer to $\log r_i/\log b$. Scores are hints. The acceptance test uses rational arithmetic only.

Group partial assignments by the number of occurrences chosen and their total score. In each group keep an interval from the smallest attainable product of ratios to the largest. Inclusion multiplies these endpoints by a positive ratio. Exclusion leaves them unchanged. Merging two groups means taking the smaller low endpoint and the larger high endpoint.

At final size $\lfloor n/2\rfloor$, put $A=\prod_i r_i$. Every group $[l,u]$ has squared cost at least

$$\max\big(1,\ l/\max(1,A),\ \min(1,A)/u\big).$$

A feasible row gives an upper bound by setting $l=u$ to its actual product. Equality with the smallest group lower bound proves optimality, including ties. The constructor sorts within each group of equal scores and propagates extremal witnesses. The separate reader processes one occurrence at a time, in reverse order with a common integer denominator. For the largest case, [coefficient multiplication](../software/ratio_coeff.py) checks all 253 coefficients of the product of the two squared factors as well.

When a group spans the target interval without an attainable optimum there, the certificate can remain inconclusive. A later pass can refine the scores. The number of attainable sums, arithmetic lengths and memory use can grow quickly. The supported amplitude degree range is 2 through 4,096. Use trusted local files and a state limit appropriate to available memory.

## Reproduce

From this directory, using Python 3.12 with the standard library, run

~~~sh
python3 -BSO ../software/ratio_check.py study/pair-63.json study/pair-63.proof.json --exact
python3 -BSO ../software/ratio_bench.py study
python3 -BSO ../software/ratio_coeff.py study
python3 -BO check.py --local
python3 -BSO ../software/ratio_compare.py .. study compare
(cd ../software && python3 -BSO -m unittest test_ratio -v)
~~~

The machine-readable bounds are squared costs, each written as a pair of hexadecimal integers giving numerator and denominator. The CSV displays outward decimal brackets for the unsquared cost. In the input each row is an array of projection, squared height and multiplicity. To construct the first factor take the indicated number of copies of each root $a_i+\mathrm i\sqrt{h_i}$, and give its complement to the other factor. Divide one factor by the square root of the whole squared norm to normalize the response.

To regenerate inputs and proofs in a new directory, run

~~~sh
out=$(mktemp -d)
python3 -BSO ../software/ratio_bench.py "$out/study" --build
python3 -BSO ../software/ratio_compare.py .. "$out/study" "$out/compare" --build
~~~

For an individual split, a completed pass creates an atomic checkpoint. Use a single writer per destination. Exit 3 from the constructor indicates a feasible row with an open gap. The reader with `--exact` returns 4 for a valid incomplete proof. Reruns with `--resume` first verify the saved proof against the original input, preserve the stronger bounds and stop immediately if it already proves optimality. For example

~~~sh
out=$(mktemp -d)
python3 -BSO ../software/ratio_split.py study/pair-7.json "$out/proof.json" --base 100 || test "$?" -eq 3
python3 -BSO ../software/ratio_split.py study/pair-7.json "$out/proof.json" --base 13/12 --resume
python3 -BSO ../software/ratio_check.py study/pair-7.json "$out/proof.json" --exact
~~~

The optional `--scores` argument takes a JSON file with one integer per input type. Different choices can certify the same split or only a bracket. A score can be negative or zero. Running out of the state budget is an error and leaves the last completed checkpoint intact.

## A second optimality check

[The second reader](check.py) uses only the special structure of the four heat inputs. For a reciprocal pair the first factor takes one of the two roots, both, or neither. Write the signed exponent of that choice as $w_i$, $-w_i$ or zero. The number of singletons is odd because $m$ is odd. Conversely, any odd signed sum can be realized by assigning half the remaining pairs twice and omitting the rest. Replacing the row by its complement allows a positive signed sum.

The product of all small positive perturbations is less than $13/12$. Thus at every positive exponent the product of the selected ratios exceeds one. The second reader minimizes the residual rational multiplier at each signed exponent with a three-choice recurrence and no score intervals. It checks the selected rows and the four sufficient counts against those minima. This calculation assumes the endpoint inequality and the stated observation rule. The accompanying objective, project file and answer allow the same calculation to be recorded and replayed by Z-Factor.
