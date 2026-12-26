# Prior work and status of the direct-cost question

**Literature check through 26 December 2026.** The target is one scalar polynomial, one product, all real inputs in the identity, and the uniform norm on the full interval $[-1,1]$. Given a globally nonnegative real polynomial $R$ of degree $2D$ and norm one, choose $k$ complex factors of degrees at most $\lceil D/k\rceil$ to minimize $\prod_j\|F_j\|_\infty$ subject to $R=\prod_j|F_j|^2$. In particular, unused capacity and constant factors are legal. The [preprint](paper/direct.pdf) gives an affirmative polynomial bound at fixed width. The [second paper](paper/endpoints.pdf) improves the upper exponent and lower constant. The strict improvement below exponent one for arbitrary real zeros uses additional angular arguments. It permits nonreal roots in two specified ranges of angular height. The sharp power for unrestricted two-thread inputs remains open here.

## Which cost was open?

[Martyn, Rossi, Cheng, Liu and Chuang, Quantum 9, 1834 (2025)](https://doi.org/10.22331/q-2025-08-27-1834) introduced the problem. In the [paper](https://arxiv.org/pdf/2409.19043), Lemma 3.1 and Theorem 3.2 give the root grouping and the corresponding trace estimation algorithm. Equations (27)–(32) connect factor norms with the measurement overhead. The conclusion in Section 6 asks for bounds on generic factorizations.

Their Theorems 4.2–4.3 and Appendices D–E already give polynomial measurement guarantees at fixed thread count by using sums of tractable terms. Finding a signed expansion amounts to choosing **many** products and their coefficients. In the direct question one must control **one** exact product after seeing all the roots. A bound for signed expansions does not supply a partition for that product.

Footnote 3 on page 9 of [the original paper](https://arxiv.org/pdf/2409.19043#page=9) also points out that interleaving works for suitably dense real-root families. Proposition 5.1 gives a direct proof of a cyclic bound without spacing assumptions for arbitrary real roots. The general exchange and harmonic-moment proofs also allow nonreal roots.

Our comparisons include a coefficient-checked implementation of the descending Appendix E recurrence, a separate cap-respecting recurrence, and linear optimization over all products of squared Chebyshev polynomials that fit the indicated degree budget, allowing cancellations. We also optimize a cost weighted by the square root of the per-run charge, using the rule in [Cugini, Atif and Subaşı, Theorem 1](https://arxiv.org/abs/2603.13495). This is a specified comparison class. A dictionary enlarged to include all optimal direct products can simply select a direct product. The bounds on the signed class impose no lower bound on all quantum algorithms.

## November 2026 numerical report

[Kanta Muramatsu, Ryoma Senda and Akinori Kawachi](https://ken.ieice.org/ken/paper/20261105y2a6/eng/) presented a poster at [QIT55](https://www.ieice.org/es/qit/qit55/index.html) on 5 November. We checked the [Japanese abstract](https://ken.ieice.org/ken/paper/20261105y2a6/) and the English version. They describe a high-degree component of an approximation to $-x\log x$. For each thread count in their comparison, the best sampled factorization gave a smaller measurement proxy than applying a previous decomposition to the same component.

The public meeting pages inspected did not provide a usable full-text download, coefficient list, precise split, sample count or seed, individual costs, or code. We did not find an independent public dataset or a general proof from that report. Neither exact optimality nor a worst-case growth rate follows from the sampled comparison. Unpublished material may contain further details.

The [four entropy rows in our optimization suite](results/costs.csv) are **independent tests**. The [input generator](software/cases.py) specifies two polynomial families at $D=12,24$ and $k=2,3$. Every method within one row uses exactly the same polynomial and offset. Each row checks 1,024 seeded shuffles, a certified optimum over all direct allocations, and the signed comparisons. The best sampled amplitude beats Appendix E on all four. The optimized signed amplitude also loses there, even allowing arbitrary peak degree in the same word class, by the two-point dual bound. Charging for depth changes the conclusion. The optimized signed weighted estimate at twice the factor degree cap beats even a lower bound on the direct weighted estimate. These results cannot identify the original poster instances. The trace bias bound assumes all nonzero eigenvalues are at least $1/3$.

## Classical inequalities

| Source | Statement and use |
| --- | --- |
| Kneser (1934), as stated in [Pritsker and Ruscheweyh, Section 1, (1.2)–(1.3)](https://arxiv.org/pdf/1307.5455) | Bounds the ratio of the product of two given factor norms to the product polynomial norm at prescribed degrees. For equal degrees, separating the two signs of the zeros of $T_{2m}$ gives the exponential extreme. On the same root set the **minimum** at two threads is $3+2\sqrt2$. |
| [P. B. Borwein (1994)](https://doi.org/10.4153/CJM-1994-038-8), also [Pritsker and Ruscheweyh, (1.4)](https://math.okstate.edu/people/igor/ipp1.pdf) | The sharp multifactor upper bound holds for every prescribed collection. It gives the exact worst minimum in the singleton regime $k\ge D$. In writing the asymptotic equivalent we use the finite product itself. The prefactor $1/2$ comes from $2^{D-1}$ and midpoint summation. The exponential base is $3.209912\ldots$. |
| [Pritsker, Norms of products and factors polynomials](https://arxiv.org/abs/math/0101164) | Potential-theoretic extensions to compact sets and single monic factors. The universal quantifier over factors is essential. |
| [Farkas, Nagy and Révész](https://arxiv.org/abs/2112.10169) | The weighted Bojanov–Chebyshev problem varies the locations of zeros with prescribed multiplicities. Here the input fixes those locations, and the optimizer allocates them. |
| [Sommariva and Vianello](https://doi.org/10.1016/j.camwa.2008.11.011) | Vandermonde volumes are used in approximate Fekete selection. Here an exchange changes two volumes at once and controls a ratio at two independent evaluation points. |
| [Ng, Barketau, Cheng and Kovalyov](https://doi.org/10.1016/j.ejor.2010.05.034) | Related product partition and scheduling hardness. The present reduction imposes a narrow ratio range, exact loads and total product one, then realizes them by positive quadratics. |

## Optimization and measurement models

- The parity compression of column counts uses the integer-cone argument of [Eisenbrand and Shmonin](https://doi.org/10.1016/j.orl.2005.09.008). The faster bit-complexity theorem uses [Jansen, Ohnesorge and Schumacher, version 5, Assumption 30 and Proposition 31](https://arxiv.org/pdf/2609.31328v5#page=40). The application here supplies the logarithmic cost oracle and the gap for sparse representations. The code uses the separate elementary count algorithm.
- [Tosta and coauthors](https://doi.org/10.1038/s41534-024-00883-0) and [Martyn and Rall](https://doi.org/10.1038/s41534-025-01003-2) motivate randomizing the circuit or degree. The serial Chebyshev baseline uses a free constant. The lower bound for the quadratic family covers every finite exact serial mixture in the paper's relaxed charge model. Combining the serial and parallel classes can reverse this ranking. Section 9.6 gives bounds for the combined model on different inputs.
- [Kato and coauthors](https://arxiv.org/abs/2606.10994) study the degree needed for QSVT estimation with small eigenvalues. [Chen, Gao and Wang](https://arxiv.org/abs/2608.11151) study copy complexity for von Neumann entropy. The [six large filters](entropy/costs.csv) assume a known lower cutoff on nonzero eigenvalues and a controlled block encoding. They use a polynomial chosen to admit an optimal direct split. The estimated cost excludes building that encoding, so these numbers cannot be identified with copy-optimal entropy estimation.

## Neighboring quantum questions

- [Rossi and Chuang](https://arxiv.org/abs/2205.06261) study multivariable QSP. The separate [single-entry synthesis project](../multivariable-qsp/README.md) concerns completion and implementation of a multivariate Laurent polynomial with a prescribed circuit length. Direct root allocation concerns several circuits acting on copies of **one** signal.
- [Motlagh and Wiebe](https://doi.org/10.1103/PRXQuantum.5.020368) give the generalized QSP synthesis framework. [Ko](https://arxiv.org/abs/2608.15161) and [Peng](https://arxiv.org/abs/2610.14259) address circuit construction or phase factorization once a polynomial is specified. Our cost is optimized before that step. The gate checks use exact rational rotations and an ideal controlled-involution access model.
- [Lin and Shang](https://arxiv.org/abs/2611.24147) consider products of matrices supplied through vectorized states. Their access assumption changes the resource accounting. We do not transfer shot or depth figures across these models.

## Ingredients of the second paper

- [Pommerenke](https://doi.org/10.1007/BF01236943) and [Fortier Bourque and Younsi, Lemma 3.3](https://arxiv.org/abs/1307.5042) give the analytic capacity background and interval formula for the Ahlfors function. We use the formula up to sign to select a signed sublist of total one with small potential error.
- The new partition certificate uses the classical meet-in-the-middle technique of [Horowitz and Sahni](https://doi.org/10.1145/321812.321823) and orthogonal searching as in [Bentley](https://doi.org/10.1145/358841.358850). Each sampled lower bound factors across two lists. The implemented bit-set sweep and the theoretical range-tree bound have different costs.
- The December 26 refresh identified the [first paper](https://github.com/nazeeh111/open-physics/commit/255b6a2be2c5270238b972653396d82a7b981eaf) and the subsequent main history through [c1e7e01](https://github.com/nazeeh111/open-physics/commit/c1e7e0137371cebbb61381bba7e02a4607773557). A further fetch through [c371d92](https://github.com/nazeeh111/open-physics/commit/c371d92109619163f2d62c54333df37190913277) found four additional heads, [cqc-cap-lean](https://github.com/nazeeh111/open-physics/commit/2539641ec68c287b74f076226a9d25bf21cdf2a4), [cqc-physical-lean](https://github.com/nazeeh111/open-physics/commit/67ded50d9fed8847cf6f624650f57f0059846b67), [cqc-spectral-lean](https://github.com/nazeeh111/open-physics/commit/c080edc2e609fc74bcfa9f58440c8e59a21d0f2f) and [fix-expanded-physical-cstdint](https://github.com/nazeeh111/open-physics/commit/8860809d4a6234b190f738ef27ed8f73056a8f9b). On each, the latest change in this project directory was the first paper. The four older non-main heads below had not changed. A renewed search in English and Japanese found no public solution to the sharp exponent question in the records inspected.

The new two-thread comparisons combine signed parallel words and random serial orders under a common cap. The amplitude and the weighted objective have separate optimizers. The restricted and unrestricted serial charges in the two analytic examples are stated separately in the [second paper](paper/endpoints.pdf). Its biased squared-sine comparison allows arbitrary parallel word degrees and requires odd serial polynomials of degree at most eight. The fact that a method uses fewer sufficient trials in this convention does not certify faster hardware.

## Search scope

We checked the starting papers, their cited inequalities, recent arXiv records and public web results in English and Japanese, GitHub issues and public proof leads, including [Physics Commons](https://github.com/OpenRSI-Foundation/physics-commons). We found no prior general resolution of this optimized direct question in the materials inspected. A literature search cannot prove priority.

The pre-publication scan of [open-physics](https://github.com/nazeeh111/open-physics) covered the following upstream branch heads, also checking history for the direct question. The main branch had the separate multivariable investigation.

| Branch | Snapshot |
| --- | --- |
| `main` | [0923d3c](https://github.com/nazeeh111/open-physics/commit/0923d3c079272cc8d9947426112234cd27f559f8) |
| `codex/battery-locality-lean-check` | [44fed66](https://github.com/nazeeh111/open-physics/commit/44fed662d91dc9d171db9272cf6b5a77542ecdf2) |
| `codex/dec14-upgrade` | [b5c0c84](https://github.com/nazeeh111/open-physics/commit/b5c0c8484310c4bd7384cab49ad54afcc71c25d2) |
| `cursor/add-citation-cff-3529` | [126e312](https://github.com/nazeeh111/open-physics/commit/126e31280df4eca7f2e87dc115e2c9ba85426b65) |
