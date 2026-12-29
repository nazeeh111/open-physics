# Gaussian weighting with oscillating spectral bands

A filter can favor direct factorization against every signed expansion in squared Chebyshev products, yet favor a mixture once low-degree serial polynomials are available. This example separates those two conclusions.

[Paper](../paper/mesh.pdf) · [21 trial comparisons](certified.csv) · [Depth, weighting and scaled tolerance](resources.csv) · [An oscillatory family where the advantage survives](../tones/)

## What is measured

For a density matrix $\rho$ the mean is $\operatorname{tr}(\rho^2 R(\rho))$. At a real eigenvalue $x$ set

$$
V(x)=1-x^2/2,\qquad R(x)=V(x)^{2p}\frac{1+4T_m(x)^2}{5}.
$$

Here $T_m(\cos\theta)=\cos(m\theta)$, $m$ is a positive multiple of four, $p\ge32$ is even and $4m\le p$. The desired Gaussian response replaces $V^{2p}$ by $\exp(-p x^2)$. The last two columns of the first table bound the uniform and trace errors of that replacement. Approximation bias is additional to sampling error.

At $m=64$, $p=256$, the degree is 1,152 and the two threads each have degree cap 288. Every row below estimates the **same polynomial mean**.

| Method | Sufficient trial prescription |
|---|---:|
| Two factors sharing a maximum at zero | 73,780 |
| Divide the oscillating roots equally by the half-angle identity | 8,182,269 |
| Descending Appendix E recurrence, collecting equal terms | 78,610,681 |
| Best signed sum of products of squared Chebyshev polynomials | 295,120 |
| Best mixture of these products and bounded serial polynomials | 52 |

The [certificate](comb-64-256.json) uses the two-factor formula $F=V^{p/2-m/4}(2T_m+i)/\sqrt{5}$ and $G=V^{p/2+m/4}$. They both have norm one and satisfy $R=|FG|^2$ on the line, so their cost is minimal. For the second split, $c^2=(1-i/2)/2$. Take $V^{p/2}(T_{m/2}\pm c)$ and multiply their product by $4/\sqrt5$. Its larger outcome bound comes from maxima at different points.

## Reading the numbers

- **Trials** use $\lceil73780A^2\rceil$ with independent ideal outcomes of magnitude at most $A$, sampling error 0.01 and confidence at least 95%. This sufficient Hoeffding prescription counts failures, which contribute zero in a postselected term. A lower bound is on the prescription only. At $(64,1024)$ the trace is below 0.01 even after including the approximation bound. A constant zero answer already meets that tolerance. The prescription for an unbiased mixed estimate is four.
- **Scaled trials** use $\lceil11805pA^2\rceil$ with sampling error $1/(40\sqrt p)$ and the same confidence. This tracks the decreasing spectral signal. Matching lower and upper counts for the 21 mixed cases at both tolerances establish the minimum integer prescription. The minimum amplitude itself can still lie in an interval.
- **Depth** charges the larger bin sum for a word and the polynomial degree for a serial term. Mean queries sum the walk queries used on both threads, with sampling proportional to absolute coefficients. A parallel word uses two supplied copies and a serial term one. The mixed schedule groups all its serial coefficients into one normalized polynomial.
- **Weighted cost** is $W=(\sum_i|\lambda_i|\sqrt{1+d_i})^2$, where $d_i$ is the depth and the unit adds a per-trial charge. The columns named `schedule_W_*` enclose the cost of the **specified expansions**. For this calculation each odd serial Chebyshev term in the mixture is sampled separately. A lower endpoint bounds that particular expansion only. The best possible weighted cost can be smaller. All rows exclude noise, state preparation, phase and gate synthesis, ancillary overhead and hardware timing.

A signed word is a product of letters $T_j^2$ packable in two bins of size at most $b=p+m/2$. Its signed coefficient sum in absolute value is the outcome bound. The signed optimum $2-4^{-p}$ is certified by the functional $2f(0)-f(1)$, even for words of unrestricted degree. The original benchmark is [Martyn et al., Appendix E](https://arxiv.org/pdf/2409.19043). Its recurrence is checked separately from the optimized representation.

The mixed identity is for $xR(x)$. Its parallel terms are $x$ times words. Its serial part is an odd polynomial of degree at most $b$ divided by a certified upper bound on its norm. A serial observation uses the mean $\operatorname{tr}(\rho q(\rho))$. The minimum amplitude lies above $S=\max_{[-1,1]}|xR(x)|$. A stronger lower test applies to the upper half of the single-letter frequency range and is valid even for unrestricted parallel words. In the general theorem the excess over $S$ is asymptotic to twice the tail mass specified in the paper.

## Verify or generate

From this directory, with Python 3.12 and the standard library,

~~~sh
python3 -BO ../software/comb_check.py comb-64-256.json 64 256
python3 -BOu ../software/comb_batch.py .
out=$(mktemp -d)
python3 -BO ../software/comb.py 8 32 "$out/proof.json" --emit "$out/terms.json"
python3 -BO ../software/comb_check.py "$out/proof.json" 8 32 --terms "$out/terms.json"
python3 -BOu ../software/comb_batch.py "$out/combs" --build
~~~

[The producer](../software/comb.py) proposes maxima, computes the oscillating coefficients from a differentiated generating function and folds the frequencies. [The reader](../software/comb_check.py) reconstructs the response by a symmetric walk, eliminates largest frequencies and multiplies out the schedules. [Integer interval arithmetic](../software/comb_bound.py) bounds both maxima on every real input in the interval using a second-derivative remainder. The [tightening step](../software/comb_dual.py) checks a serial upper bound by subdivision and evaluates a rational lower functional. The producer tries it for $p\le160$ if either trial bracket is open. For other inputs it may return an interval. Existing per-case proofs are checked on restart.

Each compact record stores the two parameters, exponents of $V$, dyadic witnesses and ceilings, and schedule fingerprints. An optional `tight` pair specifies the additional dual point and serial norm ceiling. The full `--emit` file gives each word and integer coefficient numerator, with one denominator for the file. In `serial`, a singleton denotes the odd order of $T_j$ itself. Divide that polynomial by `serial_bound` and use the same bound as its sampling weight. Empty parallel words mean one. Large integers may use the tagged hexadecimal format of the project reader.
