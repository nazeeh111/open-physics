# Sharp powers for balanced factors with roots in exterior sectors

[Paper](exterior.pdf) · [LaTeX, examples and checks](arxiv/exterior.tar.gz)

For a complex polynomial of degree $n$, divide its roots among $k$ factors whose degrees differ by at most one. Write $K_k$ for the smallest possible value of $\prod_j\|P_j\|/\|P\|$ with all norms on $[-1,1]$. How much can the separate maximizing points cost?

Put $q=\lfloor n/k\rfloor$ and $h_k=\lfloor k^2/4\rfloor/k$. Theorem 1.1 gives the following worst case at endpoint clearance at least $d$, where $0\le d\le1$ and $1/0=+\infty$.

$$
\sup_P \log K_k(P)
= h_k\log\min(q,1/d)
+O\!\left(k\log(10+\log(2q)+1/R+1/\delta)\right).
$$

The supremum allows any number of roots, including repetitions, in the following regions.

* At distance at least $R$ from the interval a root can be anywhere.
* Within distance $R$ a root must lie in one of the outward sectors at $e=\pm1$. This means $a=e\operatorname{Re} z-1\ge0$ and $|\operatorname{Im} z|\le(1-\delta)a$. The endpoints themselves are allowed at zero clearance.

Here $0<R\le1/10$ and $0<\delta\le1$. See Figure 1 for the geometry. In particular these hypotheses exclude a real root in the open interval. The sharp power for unrestricted complex roots remains open.

## Reading the coefficient

At fixed $R,\delta$ and zero clearance the worst log cost is $h_k\log q+O(k\log\log q)$ as $q$ grows. At widths two, three and four, the powers are $1/2$, $2/3$ and $1$. Whenever both $k$ and $q$ tend to infinity, the coefficient of $\log q$ per factor tends to $1/4$. There is no condition on their relative rates. Corollary 9.1 gives the same coefficient when the width tends to infinity first. With clearance $d=q^{-\alpha}$ for fixed $\alpha\ge0$, the limiting coefficient is $\min(\alpha,1)/4$.

For a concrete unequal split take the two sites of Section 8 with $n=21$, $k=4$ and $d=0$. The group sizes are $6,5,5,5$. The two endpoint roots go singly into the first two groups. Their norms are one with the normalization used there. The other groups have ten ordinary roots in total and give the exact optimum $(19/8)^{20/19}$.

The proof uses dyadic moment rounding from *Sharp two-factor powers for polynomials with sparse roots near an interval*. It compares the probabilities of separate maximizing tests near the two ends. If all high values are very close to the ends, concavity bounds the cost of the remaining tests as illustrated in Figure 2.

## Reproduce

Use Python 3.12 with its standard library in this directory, or in `anc/` after extracting the source archive.

~~~sh
python3 -BSO software/invariants.py
python3 -BSO software/norms.py
~~~

The [finite checks](software/invariants.py) use rational enclosures for the logarithms and check the width reduction, the signed count formulas, both chord estimates and sample instances of the two-site optimum. The [norm checker](software/norms.py) certifies every printed value in Table 1 by integer Bernstein subdivision and dynamic programming. The [data](cases/norms.json) include a feasible allocation for the upper bound in each row. Use `python3 -BSO software/norms.py --write` in a working copy to regenerate the data and table. The asymptotic estimates are analytic.

In a checkout run `python3 -BSO build.py --write` to create the archive and PDF after two clean compilations agree. Run `python3 -BSO build.py --match` to compare the stored PDF on the same TeX installation. From the extracted archive root run pdfLaTeX three times on `exterior.tex` without shell escape. Both figures are native TikZ.
