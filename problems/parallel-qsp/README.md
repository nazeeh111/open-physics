# Direct factorization costs in parallel quantum signal processing

[Preprint](paper/direct.pdf) · [arXiv source](paper/arxiv/direct.tar.gz) · [LaTeX](paper/direct.tex) · [Optimizer](software/README.md) · [Lean 4](lean/README.md) · [Prior work](PRIOR.md) · [Verification record](AUDIT.md)

**The worst optimal cost is polynomial at every fixed thread count.** For two threads a constructive bound is $400\lceil D/2\rceil^2$. The best exponent for unrestricted inputs is still open.

Let $R$ be real of degree $2D$, nonnegative on the whole real line and of norm one on $[-1,1]$. Let $M=\lceil D/k\rceil$. We minimize the product of $k$ uniform norms subject to

$$
R(x)=\prod_{j=1}^k |F_j(x)|^2\quad (x\in\mathbb R),\qquad F_j\in\mathbb C[x],\quad \deg F_j\le M.
$$

Write $K_k(R)$ for this minimum and $\mathcal K_{D,k}$ for its supremum over inputs. The identity is global. All norms are on $[-1,1]$.

[Martyn, Rossi, Cheng, Liu and Chuang](https://doi.org/10.22331/q-2025-08-27-1834) already obtained polynomial measurement guarantees at fixed width by decomposing targets into sums. The question here concerns **one exact product**. All threads use the same scalar signal. [Multivariable QSP synthesis](../multivariable-qsp/README.md) is a separate problem.

## What is proved

- **All widths.** Uniformly for $D,k\ge2$, $\log\mathcal K_{D,k}=\Theta(k\log(1+D/k))$. For $2\le k\le D$, the exchange algorithm gives $\mathcal K_{D,k}\le (400M^2)^{k-1}$. A second construction allows prescribed loads. For $k\ge D$, a classical theorem of Borwein gives the exact singleton answer. The cases $D\le1$ and $k=1$ cost one.
- **Two threads.** The lower bound is $(1+o(1))\sqrt{2D/\omega}$ where $\omega e^\omega=e^{-1}$. It is the sharp equivalent among inputs with at most two distinct root types. For any fixed limit $r\ge2$ on the number of types, the sharp order is $\Theta_r(\sqrt D)$, uniformly even as complex locations coalesce. The constant in this last result can depend on $r$.
- **Optimization.** Deciding whether $K_2=1$ is NP-hard on normalized rational input. At fixed width there is a quasipolynomial approximation scheme for general inputs and a fully polynomial one for the endpoint family. With $q$ distinct types, dense rational input of bit length $b$ admits exact optimization in $2^{2^{O(q)}} b^{O(1)}$ bit operations, using the integer cone theorem cited in Section 8.4. The implementation uses an elementary dynamic program for rational quadratic types.
- **Basis comparison.** At fixed $k$, the largest ratio of the optimal signed Chebyshev product shot proxy to the direct shot proxy on even inputs is $\Theta_k(D)$, even allowing higher-degree cancellation. Other inputs favor the signed method by a polynomial factor. Neither bound compares all quantum algorithms.

## How a split works

One conjugate pair or one double real zero is an object. Multiplicities give repeated objects. With the upper-half-plane representatives write $P(x)=\prod_i(x-z_i)$. The complete minimization is the finite search over partitions into bins of size at most $M$, with objective

$$
\frac{\prod_{j=1}^k\left\|\prod_{i\in B_j}(x-z_i)\right\|_\infty}{\|P\|_\infty}.
$$

Conjugating individual representatives preserves all real-axis magnitudes. The leading scales have prescribed product of moduli. Every feasible factorization arises this way up to those choices. Empty bins and uneven loads can matter.

The fast construction exchanges roots to increase the product of within-bin distances. At termination a partial-fraction identity bounds the ratio at distinct peak points, and a zero count controls small distances. This guarantees a feasible split. The [exact optimizer](software/README.md) uses a separate search with independently verified lower and upper bounds. Its worst-case work can be exponential. The checker distinguishes an exact minimizing partition from a relative guarantee and from a partial search.

## Where the advantage survives

For a raw input the direct outcome scale is $A=\|R\|_\infty K_k^2$ after normalization. With statistical error 0.01 and confidence 95%, $\lceil73780 A^2\rceil$ independent trials suffice in the stated model. The weighted proxy $W$ multiplies an upper bound on the second moment by mean charge, with charge one plus peak query depth. These measures answer different questions.

| Case | Verified comparison |
| --- | --- |
| $T_{2m}^2$, two threads | The split by sign can cost exponentially much. The minimum is exactly $3+2\sqrt2$. A signed expansion can be cheaper still. |
| $((3x-x^3)/2)^4$, two threads | Direct $A=1$ against optimal signed amplitude $11941/8192$ at unrestricted degree. Randomized serial Chebyshev orders beat the direct weighted cost. |
| $((9x^2-4)/5)^4$, two threads | Direct $W=3$ beats optimized signed words and separately beats every exact finite serial mixture in the relaxed model. A mixture that switches between the two classes can do better than three. |
| Scaled $T_{128}$ filters | Direct $W=129$. Even allowing mixtures of serial responses with parallel signed words and trace bias 0.01 on rank-two states, $W>133$ at width 64 and $W>325$ at width 4,096. These widths require substantial copy resources. |

Theorem 9.2 gives a growing-width separation even for a larger mixture class. It allows a free offset and any width up to $k$ in a parallel atom. Arbitrary direct filters as atoms, adaptive protocols and spectrum-dependent variance optimization fall outside this comparison.

## Reproducing the work

| Material | What to check |
| --- | --- |
| [22 benchmark rows](results/costs.csv) · [spectra](results/states.csv) · [exchanges](exchanges/exchange.csv) | Exact direct winners, 1,024 seeded shuffles per row, the Appendix E and cap-respecting decompositions, 88 dictionary optimizations, rational gate lists and 66 ideal-state tests |
| [Approximation examples](approximations/) · [multiplicities](profiles/) | Five general sweeps, the degree-188 endpoint input and five count-based examples including a 30-thread certificate |
| [Larger entropy filters](entropy/costs.csv) | Six separately designed powers, degrees 1,152 through 5,760, with spectral promises, continuous error certificates and ideal controlled-walk implementations |
| [Software guide](software/README.md) · [audit](AUDIT.md) | Reproduction commands, resumption, assumptions, checks against altered data and limitations |
| [Formal statements](lean/README.md) | The two independent upper bounds, lower bounds, and selected ingredients of the comparisons verified by Lean |

Run the following from this directory using Python 3.12 and a TeX installation with `pdflatex`, AMS classes, Latin Modern, TikZ and microtype. The numerical checks use only the Python standard library.

~~~sh
python3 -BO paper/build.py
python3 -BO checks/cubic/replay.py
cd software
python3 -BOm unittest -v
python3 -BOu replay.py
python3 -BOu vandermonde.py ../results ../exchanges --batch
python3 -BOu approx_examples.py
python3 -BOu profile_batch.py
python3 -BOu entropy_batch.py
python3 -BO mixed.py
python3 -BO tables.py
~~~

The paper builder extracts and compiles the bundled source. With the original TeX stack, add `--match` to require an identical PDF. See the [formal build instructions](lean/README.md) for the pinned Lean and mathlib versions.

The November 2026 [Muramatsu, Senda and Kawachi report](https://ken.ieice.org/ken/paper/20261105y2a6/eng/) motivated the entropy tests. All four fixed-input entropy rows show a lower direct shot bound than either the original or the optimized signed expansion, yet the optimized weighted comparison reverses the ranking. These are independent inputs. The public record we found did not expose the authors' coefficients or samples.

All shot counts are sufficient theoretical bounds. Approximation and implementation errors are additional. State preparation, implementing the block encoding, native gates and noise are outside the comparison. No hardware run or device speedup is claimed.

## Contributions and status

Nazeeh Abdul-Hadi set the research objective, comparison priorities and publication requirements. OpenAI Codex developed mathematical arguments, implementations, formal proofs, experiments and manuscript drafts with fresh-context AI reviews. The repository records these as preprint results pending external review. The source package is prepared for submission. No arXiv submission is implied.
