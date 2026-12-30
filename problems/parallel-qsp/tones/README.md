# When can two direct filters beat every allowed mixture?

Consider a density matrix $\rho$ with eigenvalues $x_i$. The desired number is

$$
\operatorname{tr}\!\left(\rho^2\cos^4(\omega\rho)\right)
=\sum_i x_i^2\cos^4(\omega x_i).
$$

A single polynomial filter $F$ on each of two copies gives the response $F^4$. The filters peak together at zero, so their direct cost is one. The polynomial is accurate on the **entire interval** $[-1,1]$. The comparison below even allows the competing mixture to have a larger bias.

[Paper and threshold theorem](../paper/waves.pdf) · [Eleven certified comparisons](certified.csv) · [Largest case](tone-4096.json) · [Gaussian example where a mixture wins](../combs/)

## At frequency 4096

The constructed polynomial $F$ has degree $b=4300$. Both filters together give a globally nonnegative polynomial of degree 17,200. Its uniform error and the resulting absolute trace bias are each at most $1/524288$. A competing mixture may err by $0.001$ in the trace, even if accuracy is required only on states of dimension three.

| Method | Bounds on the sufficient trial rule | Bounds on weighted cost |
|---|---:|---:|
| Two identical direct filters | 73,780 | 4,301 |
| Any mixture with serial degree at most 4,300 | ≥ 28,881,610 | ≥ 462,700.76 |
| Any mixture with serial degree at most 8,600 | ≥ 2,972,116 | ≥ 95,109.30 |
| One explicit expansion using a cosine identity | ≤ 778,799,086 | ≤ 30,645,359.59 |

Every mixture may use a free constant, real polynomials of norm at most one on $[-1,1]$, and products of squares of arbitrary Chebyshev polynomials. A serial term $f$ has mean $\operatorname{tr}(\rho f(\rho))$. A parallel product $U$ has mean $\operatorname{tr}(\rho^2 U(\rho))$. Coefficients may have either sign and cancel. The lower bounds put **no degree limit on the products**. They do require the stated serial cap. The free constant costs zero.

For coefficients $\lambda_j$ the outcome bound is $A=\sum_j|\lambda_j|$. The rule prescribes $\lceil73780A^2\rceil$ independent ideal trials for sampling error 0.01 at confidence at least 95%. Add bias separately. Failures contribute zero in a postselected term. The second comparison uses $W=(\sum_j|\lambda_j|\sqrt{1+d_j})^2$. It multiplies a second-moment bound by mean charge with probabilities chosen for this objective. The parallel charge is the least maximum bin sum when the orders are allocated to two threads. For a serial term of degree $l$ the two rows charge $l$ and $\lceil l/2\rceil$, respectively.

The counts concern this sampling rule alone. No lower bound is asserted for other estimators, unrestricted serial QSP or quantum algorithms in general. No hardware was run. Neither price includes gate synthesis, noise, state preparation or clock time.

## How to read and reproduce the data

- `standard` and `relaxed` give **lower** bounds for all the mixtures just described. Different test weights are used at the two caps. A bound below the direct value is inconclusive. At frequency 64 neither test establishes a trial advantage.
- `fold` and `appendix` give **upper** bounds from two explicit exact expansions of $F^4$. The second uses the recurrence in [Martyn et al., Appendix E](https://arxiv.org/abs/2409.19043). The verifier checks every coefficient and the packing of the letters. These upper and lower bounds need not coincide.
- `N` counts points on the transform grid. The positive quadrant prices a linear functional. The grid is never used to infer uniform accuracy. The coefficient test on $C''+\omega^2 C$, with $F=(1-2^{-22}x^2)C$, proves that separately.

From this directory, with Python 3.12 and the standard library,

~~~sh
python3 -BO ../software/tone_check.py tone-128.json 128
python3 -BOu ../software/tone_batch.py .
python3 -BO replay.py
out=$(mktemp -d)
python3 -BO ../software/tone.py 128 "$out/proof.json"
python3 -BO ../software/tone_check.py "$out/proof.json" 128
python3 -BOu ../software/tone_batch.py "$out/tones" --build
~~~

The [producer](../software/tone.py) uses a backward recurrence and floating-point proposals for the test weights. In a record, `even` contains the coefficients of $T_0,T_2,\ldots,T_{b-2}$ in units of $2^{-96}$. Each contrast in `duals` gives signed weights in units of $2^{-32}$. The [reader](../software/tone_check.py) reconstructs the filter and inequalities by integer arithmetic with an [enclosed Fourier transform](../software/circle_check.py). Existing cases are rechecked on restart. A new frequency can fail to give a useful contrast or exceed the grid limit.

The independent [second reader](check.py) uses only a real cosine transform and half-angle square roots. It rechecks the residual and both lower certificates at 4096. [Replay](replay.py) also compares small transforms with direct sums and tests rejection of altered inputs. The objective, answer and project file provide the same check for Z-Factor. Both readers use the analytic three-eigenvalue and cyclic-band arguments in the paper. Selected lemmas are [formalized in Lean](../lean/PQSP/Wave.lean).
