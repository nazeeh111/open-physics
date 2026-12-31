# Many balanced factors of polynomials with real roots

[Read the paper](manyreal.pdf) · [Download LaTeX, examples and checks](arxiv/manyreal.tar.gz)

Split the roots of a degree-$n$ polynomial into $k$ groups whose sizes differ by at most one. Multiply the uniform norms of the resulting factors on $[-1,1]$ and divide by the norm of the original polynomial. Let $K_k$ be the smallest possible ratio over these assignments. The factors can peak at different points, which is where a loss can enter.

All roots in this study are real. They can be repeated, arbitrarily close together, inside the interval or outside it. Write $W_{\mathbb R}(n,k)$ for the worst value of $K_k$ and $q=\lfloor n/k\rfloor$ for the local degree.

## The main result

When $k$ and $q$ both grow at any relative rate, Theorem 1.1 gives

$$
 \frac14-o(1) \le \frac{\log W_{\mathbb R}(n,k)}{k\log q}
 \le \frac13+o(1).
$$

The same bounds hold when the number of factors tends to infinity first at fixed $q$, followed by $q\to\infty$. The lower example uses two real root locations. The sharp coefficient in this range remains open.

At fixed $k$ put $c=\lceil2(k-1)/3\rceil$. The upper power of $n$ is $[c(c-1)/4+c(k-c)]/k$. The lower power is $\lfloor k^2/4\rfloor/k$. The bounds allow a factor of $n^{o(1)}$, which can grow more slowly than every fixed positive power of $n$.

| Number of factors | Lower power | Upper power |
|---:|---:|---:|
| 2 | $1/2$ | $1/2$ |
| 3 | $2/3$ | $5/6$ |
| 4 | $1$ | $9/8$ |
| 5 | $6/5$ | $3/2$ |
| 6 | $3/2$ | $11/6$ |
| 8 | $2$ | $5/2$ |

## How to read the argument

- Sections 2–5 improve a local estimate from [the two-factor proof for real roots](https://github.com/nazeeh111/open-physics/blob/dd9ac5686bf2c7ac6b6587b24c5bfec07a1c3728/problems/parallel-qsp/tradeoffs/realroots/realroots.pdf). A probe is a point just above the interval where the whole polynomial reaches a specified height. The argument orders roots around isolated groups of low probes and matches two averages near the edge of a dense region.
- Sections 6–8 assemble the contribution from each endpoint. Repeated halving explains the effect for powers of two. The direct construction then uses matchings for any fixed number of colors. Its upper coefficient approaches $3/8$ and it works simultaneously on a family of compact sets projecting onto the interval.
- Sections 9–11 use the actual real maximizers. Changes of the allocation shift the separate log values at the two ends relative to each other. This yields the upper coefficient $1/3$ on the interval.
- Section 12 handles growing widths and the order of the two limits. Section 13 gives examples and exact finite checks.

In the example of degree 23 with five factors, the degrees are 5, 5, 5, 4 and 4. There are 20,028,399 assignments of the location counts with those labeled sizes. The smallest ratio rounds to **2.132026**. The article explains how to certify it by grouping assignments with the same remaining counts.

## Reproduce

Use Python 3.12 and its standard library in this directory, or inside `anc/` in the extracted source archive.

~~~sh
python3 -BSO software/profiles.py
python3 -BSO software/probes.py
python3 -BSO software/norms.py
~~~

The [profile checker](software/profiles.py) checks the [power table and three-color matching](cases/powers.json), binary choices and integer corrections. The [probe checker](software/probes.py) tests the two lifts, the local example and the sign of the log adjustment at unequal heights. The [norm checker](software/norms.py) uses integer Bernstein subdivision and dynamic programming to reproduce the [three finite examples and their allocations](cases/norms.json). Both table generators have a `--write` option for regenerating the JSON and TeX in a working copy. The proof of the asymptotic estimates is analytic.

In a checkout use `python3 -BSO build.py --write` to create the archive and PDF after two clean builds agree. Run `python3 -BSO build.py --match` to compare the stored PDF on the same TeX installation. From the extracted archive root run pdfLaTeX on `manyreal.tex` three times without shell escape. All figures are native TikZ.
