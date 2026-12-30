# Two-term positive mixtures

Each row supplies two degree-\(k\) complex polynomials \(p_1,p_2\).
Write \(Q=|p_1|^2+|p_2|^2\) on the real line. The certificate proves
\(\|Q-T_k^2\|_{[-1,1]}\le\delta\) and brackets the cost ratio

\[
 \frac{K(p_1)^2+K(p_2)^2}{(1-2\delta)K(T_k)^2+\delta},\qquad
 K(p)=|\operatorname{lc}p|\prod_{p(z)=0}\max(|1-z|,|1+z|).
\]

The denominator is the cost of the elementary Chebyshev term and
constant. A ratio below one certifies an improvement. The optimum
may be lower. These comparisons concern factor normalization.
They alone do not measure the sample complexity of an algorithm.

## Reproduce the checks

Use Python 3.10 or newer with its standard library. From this directory run

~~~sh
python3 -BSO verify.py
python3 -BSO check.py
python3 -BSO generate.py --check
python3 -BSO display.py
~~~

The first command checks every row of **mixtures.json** with integer
arithmetic and prints comma-separated ratio intervals. The second
checks these against **ratios.csv**, evaluates 16 products directly
as Gaussian linear factors, and tests six invalid inputs. The third
regenerates the proposal file, verifies all rows, and checks for
identical data. To obtain the proposals on standard output, omit
**--check**. The fourth command prints the optional TikZ figure from
**ratios.csv**. Run the comparison check before using the figure.

The 128 cases cover degrees 4 through 32 and 48, 63, 64 at each of
the four error tolerances 0.01, 0.05, 0.25, 0.40. For example,
degree 6 at error 0.40 gives a cost ratio strictly between 0.4865497
and 0.4865498. The paper rounds the upper endpoints up to five
decimal places. Its plot uses \(100(1-\text{upper endpoint})\)
as a lower bound on percentage saved.

## Read an exact pair

A row has the form **[k, d, rho, first, second]**. The error tolerance
is \(d/100\). Let \(g=2^{3k+80}\), \(k=2m+s\), \(s\in\{0,1\}\).
The entries **first** and **second** each list \(m+1\) integers
\([a,r_1,\ldots,r_m]\) encoding the polynomial

\[
 p(x)=\frac ag\left(x-i\frac{\rho}{g}\right)^s
        \prod_{j=1}^m\left(x^2-\frac{r_j|r_j|}{g^2}\right).
\]

Positive entries give paired real roots. Negative entries give
paired imaginary roots. Zero gives a double root at the origin.
Both the response and squared cost have denominator \(g^{2(k+1)}\)
before cancellation. The cost numerator is

\[
 a^2(g^2+\rho^2)^s
 \prod_{r_j\ge0}(g+r_j)^4\prod_{r_j<0}(g^2+r_j^2)^2.
\]

## What the verifier proves

1. It expands both squared moduli in \(t=x^2\). Put
   \(\delta'=\delta-2^{-40}\). The comparison polynomial is
   \([1+(1-2\delta')T_k(2t-1)]/2=(1-2\delta')T_k(x)^2+\delta'\).
   The absolute coefficients of the residual sum to less than
   \(2^{-48}\). Since \(|t|\le1\), the uniform error is at most
   \(\delta'+2^{-48}<\delta\).
2. It finds \(m\) disjoint sign changes of \(T_k\) in \((0,1)\)
   by exact integer recurrence and bisection. Parity supplies the
   other roots. Bounding every positive root \(\xi_j\) to width
   \(2^{-48}\) bounds \(K(T_k)^2=2^{2k-2}\prod_j(1+\xi_j)^4\).
3. It uses integer cross-products to prove strict cost improvement
   and rounds both ratio endpoints outwards to seven decimal places.
   It rejects missing, malformed or reordered cases.

**generate.py** implements the rotated complex factor in the paper
with \(P(0)>0\). It uses high-precision decimal arithmetic for the
angles, polynomial products and real root brackets. The positive
Chebyshev roots appear in descending order through cosine angles,
equivalently in the reverse order of the paper's sine angles.
These calculations propose dyadic data. Every acceptance decision
in **verify.py** is independent of their numerical accuracy.
