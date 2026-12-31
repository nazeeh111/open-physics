# Sharp constants for balanced polynomial factors at finitely many root locations

How many distinct root locations are needed to make the best equal-degree factorization expensive? Take a complex polynomial of even degree $n$, split its roots into two lists of length $n/2$, and minimize the product of the two uniform norms on $[-1,1]$ divided by the uniform norm of the original polynomial. A site is one distinct root location. It may carry any number of copies.

The table gives the limiting worst minimum divided by $\sqrt n$. The positions and counts may change with $n$.

| Site bound | Leading coefficient | Example |
|---|---|---|
| Two | $2.67997070\ldots$ | One exceptional root near the left end |
| Three | $2.67997070\ldots$ | Three separated real sites with counts $1,n-3,2$ |
| Four | $3.68343057\ldots$ | Two simple left roots, one simple right root and $n-3$ central copies |

The [paper](leading.pdf) also characterizes every sequence that attains the four-site coefficient asymptotically. The exact upper bound at four sites includes a computer-assisted inequality. The proof uses only the mathematical arguments in the paper and the stated finite arithmetic checks.

## The exact four-site answer at large degrees

Theorem 11.1 determines the value at every sufficiently large even degree using a real cubic with four equal weighted maxima. After moving the repeated site to zero and fixing the left end at −1, all exact extremizers use that same cubic. They differ by the position of the right endpoint in a specific interval. No numerical threshold in the degree is asserted.

If $J=0.21691547\ldots$ is the minimum weighted norm of a monic quadratic with weight $e^{-t}$ on the positive half-line and $L=\log(2n/J)$, then

$$
\log W_4(n)=\frac12\log\frac{8n}{eJ}+\frac{3L}{4n}+O(L^2/n^2).
$$

Corollary 12.1 gives the complete second-order term. In particular, the coefficient eventually approaches its limit from above. The four-site family supplies the same improved lower sequence for unrestricted inputs.

The contact computation proposes nearby dyadic polynomials. At degree 1024, the exact optimized quotient divided by $\sqrt{1024}$ for the supplied rounded input lies in $[3.7082828,3.7082829)$. A separate rational four-site example at degree 106 gives $[3.8727015,3.8727016)$. These are certified minima for those inputs.

## What the site bound controls

Theorem 1.2 identifies the leading constant at every fixed site bound. The optimization uses two weighted polynomials on the half-line, one for each end of the original interval. For any positive coefficient threshold and any fixed site bound, the exceptional populations and their scaled coordinates are bounded. The proof establishes existence of those bounds. It gives no practical numerical cutoff at larger site counts.

The [strip theorem](https://github.com/nazeeh111/open-physics/blob/4dffc80e3e1a662aa23eb9654b9461c4d0820fcf/problems/parallel-qsp/paper/packets.pdf) limits the total number of root occurrences outside a vertical strip and allows arbitrarily many distinct sites within it. Here the site bound applies everywhere, and even a site outside the strip can carry a growing number of copies. The limiting weighted formulas use the same two-end comparison. For five exceptional occurrences, the strip study gives a stronger exclusion without a support restriction.

The unrestricted sharp power remains open. These statements concern a single exact product in parallel quantum signal processing. They do not impose a lower bound on other measurement methods.

## A million-degree example

The finite example in Section 13 has degree 1,048,576. After exchanging factors if needed, the 536,969,220 possible count allocations leave one optimum. The left and right root-count differences between factors are 7 and 6 in the orientation of Table 4. Its normalized cost lies in $[0.0207719,0.0207720)$. The best with differences 1 and 0 costs more than ten times as much. Four real test locations and integer inequalities exclude all competing allocations.

## Reproduce the checks

Use Python 3.12 with the standard library. Run the following commands from this directory in a checkout, or from the extracted archive's `anc/` directory. Optimized mode leaves all acceptance checks active.

~~~sh
python3 -BSO software/arithmetic.py
python3 -BSO software/cover.py
python3 -BSO software/examples.py
python3 -BSO software/contacts.py
python3 -BSO software/transfer.py
python3 -BSO software/plots.py
~~~

- `arithmetic.py` uses rational exponential bounds to check the constants, movements of maximizing points and interpolation estimates in the finite weighted comparisons. Polynomial interpolation verifies the identities used in the series expansion.
- `cover.py` verifies the remaining one-end inequality with three distinct complex values. It treats 945 ordered count triples for odd lengths 5 through 23. For all lengths at least 25 it checks 576 closed triangles of normalized counts for each of four parity patterns. The program uses integer lower and upper bounds for logarithms. A box with no proof of exclusion raises an error.
- `examples.py` checks all 32 allocations up to exchange across the twelve real inputs in Table 2 by bisection with exact derivative signs and integer products.
- `contacts.py` proposes six nearby rational examples and checks the exact minima in Table 3, plus the degree-106 example. The printed series residuals are numerical diagnostics.
- `transfer.py` evaluates all 40 allocations in Figure 3 and proves global optimality for Table 4 using all ordered pairs of the four probes. It uses directed integer bounds for logarithms.
- `plots.py` regenerates the data for the curves and bars in memory. It checks that the TeX paths match, including the decimal illustration of the limiting curves.

For the cover, −1 means all three counts are odd. The labels 0, 1 and 2 identify the unique odd count in real-part order. Finite rows show the threshold, count triples, position boxes and maximum depth. Tail rows also show the mesh denominator and number of triangles.

~~~text
finite -1 25 285 14637 17
tail -1 25 24 576 34508 45
finite 0 25 220 1522 11
tail 0 25 24 576 2424 7
finite 1 25 220 1952 12
tail 1 25 24 576 3514 10
finite 2 25 220 2550 12
tail 2 25 24 576 4696 13
~~~

## Typesetting

The [source bundle](arxiv/leading.tar.gz) contains the TeX sources at top level. Run pdfLaTeX three times on `leading.tex` there, with shell escape disabled. In the checkout the build script verifies the archive, its member list and the resulting PDF.

~~~sh
python3 -BSO build.py --match
~~~

Rebuilding with `--write` requires a TeX source build and a clean build from the new bundle to agree before replacing the PDF and archive. Exact byte matching also depends on the TeX distribution and fonts.
