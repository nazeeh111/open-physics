# An exact split among 973 trillion choices

How close can the product of the two peak magnitudes get to one? For the [degree-108 Gaussian filter](gauss-54.json) the best split has **squared** cost between $1+4.296906255217\cdot10^{-25}$ and $1+4.296906255218\cdot10^{-25}$. Ordinary double precision rounds both numbers to one. The [27,541-byte proof](gauss-54.proof.json) identifies a minimizing split.

[All 11 results](certified.csv) · [Method and proof, Sections 7–9](../paper/windows.pdf) · [Independent reader](../software/reflection_check.py) · [General solver](../software/README.md)

## Why the search is smaller

The target is the Taylor polynomial $R_D(x)=\sum_{j=0}^D(-4x^2)^j/j!$, with $D=14,18,\ldots,54$. Its degree is $2D$. Each input is positive on the whole real line and has maximum one at zero on $[-1,1]$. Its error relative to $\exp(-4x^2)$ is at most $4^{D+1}/(D+1)!$ in absolute value. This also bounds the error after multiplying by $\rho^2$ and tracing for any density matrix $\rho$.

Each conjugate root pair contributes one root to a factor. Reflection pairs up those choices. If the two upper roots in a reflected pair go to the same factor, their contribution is unchanged when we exchange the sample points $-t$ and $t$. If they split, the change has one of two signs. We can therefore screen **three** possibilities per pair before deciding which factor receives each unsplit pair.

The program takes a verified feasible split. Any competitor that beats it must pass both sample tests. After taking logs, the tests restrict a signed sum to a narrow interval. The checker expands that interval to allow for every rounding error. It enumerates all survivors and compares the completed assignments with the proposed winner. It uses integer inequalities for the roots, the sample values and bounds over the whole interval.

| What was counted at $D=54$ | Number |
| --- | ---: |
| Partitions up to swapping the factors | 973,469,712,824,056 |
| Entries in the two lists of partial sums, combined | 6,377,292 |
| Surviving patterns up to reflection | 1 |
| Final representatives, including the winner | 126 |

These counts measure different operations. For the degree-44 case the [earlier half-product search](../joins/refined.csv) used eighteen sample pairs. A single reflected pair here leaves three representatives. Neither comparison measures elapsed speed.

## How to reproduce it

From `problems/parallel-qsp/software` run a small example first.

~~~sh
python3 -BO reflection_check.py ../reflection/gauss-22.json ../reflection/gauss-22.proof.json --exact
python3 -BOu reflection_batch.py ../reflection --case 22
~~~

The first command prints exact rational endpoints for the excess over one. Omitting `--exact` gives outward-rounded decimals. The second rebuilds the input and resource calculations. To solve the same instance in a new directory and resume after the feasible split, run

~~~sh
mkdir -p example
python3 -BO reflection.py ../reflection/gauss-22.json example/gauss.json --pause
python3 -BO reflection.py ../reflection/gauss-22.json example/gauss.json --resume
python3 -BO reflection_check.py ../reflection/gauss-22.json example/gauss.json
~~~

To replay every certificate and compare the full CSV, run `python3 -BOu reflection_batch.py ../reflection`. To generate all inputs and proofs in a fresh directory run `python3 -BOu reflection_batch.py example/gaussian --build`. Repeating the build checks completed cases and resumes checked candidates. A candidate proves feasibility only. Work inside the screen repeats after interruption.

The method requires an even rational polynomial of degree $4m$, a maximum at zero, and simple roots in quartets off both axes. It works best with a strict peak and a very good first split. The search is exponential. Many survivors, insufficient precision or an unresolved tie can prevent certification. The defaults use 200 bits for root centers, 132 bits for the integer scale and a limit of 100,000 survivors. The last row uses `--precision 144`. The separate checker can reject a proof if its own `--limit` is too low. No conclusion about optimality follows from failure.

## Reading a winning split

A center `[u,v]` represents the unique first-quadrant root in the disk of radius $8/B$ around $(u+iv)/B$, where $B=2^{\mathrm{bits}}$. For real evaluations the two upper representatives are $a+ib$ and $-a+ib$, with $a,b>0$. Read `best` in order.

| Entry | First factor | Second factor |
| ---: | --- | --- |
| 1 | $a+ib$ | $-a+ib$ |
| −1 | $-a+ib$ | $a+ib$ |
| 2 | both | neither |
| −2 | neither | both |

Multiply the linear factors $x-z$ for each column and put the square root of the input leading coefficient on one factor. This recovers the original response exactly via the squared magnitudes. Decimal centers alone would give an approximation. The checker permits ties and proves that no other split has smaller cost.

## Which measurement strategy wins?

At $D=54$ the direct split gives **73,781** ideal trials. The best signed expansion using only parallel products of squared Chebyshev polynomials gives **289,740**, even if higher orders and cancellation are allowed. A mixture allowing an odd serial contraction at depth 54 gives **3,393**. The mixed construction uses a different measurement with a smaller outcome bound.

All three numbers use the same conservative rule $\lceil73780 A^2\rceil$ for independent trials bounded by $A$, random error 0.01 and failure probability at most 0.05. For direct factorization $A=K_2^2$. The direct schedule charges 147,562 copies and 7,968,348 queries, excluding state preparation and block encoding. The weighted proxy also favors the alternatives. Direct costs more than 55, one parallel expansion costs less than 7.673 and one mixed schedule less than 2.484. The certificate bounds approximation bias separately. No circuit timing, noise model or hardware test is included.
