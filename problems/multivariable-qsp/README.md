# Single-entry synthesis for multivariable quantum signal processing

**Research preprint · 20 December 2026** · Nazeeh Abdul-Hadi

[Read the paper](paper/projection.pdf) · [LaTeX](paper/projection.tex) · [Source and ancillary files](paper/arxiv/projection.tar.gz) · [Run the solver](checks/README.md) · [Lean 4](lean/README.md) · [Prior work](PRIOR.md)

Given only a Laurent polynomial $P$ and a signal count $n$, one can decide exactly whether $P$ is the upper-left entry of a single-qubit multivariable QSP word, for every $m\ge2$ and $n\ge0$. The structural criterion is over $\mathbb C$. For algebraic inputs it returns one circuit per possible complement up to constant phase, or a checkable reason for impossibility.

This answers [Qingyun Qian’s formulation](https://github.com/OpenRSI-Foundation/physics-commons/issues/4138) of the missing-entry question from [Ito, Mori, Sakamoto and Fujii, `5](https://arxiv.org/abs/2410.02332). The other part of [A48](https://open-quantum-problems.vercel.app/p/A48), a concise nonalgorithmic characterization of arbitrary pairs, remains open here.

## Criterion

For $a=(a_1,\ldots,a_m)$, write $A(z)$ for the symmetric matrix with diagonal $(z+z^{-1})/2$ and off-diagonal $(z-z^{-1})/2$, and $D(u)=\mathrm{diag}(u,\bar u)$ for $|u|=1$. The target is the first entry of $D(u_0)A(a_{s_1})D(u_1)\cdots A(a_{s_n})D(u_n)$. Star conjugates coefficients and negates exponents. A bar conjugates coefficients alone.

1. Check $|P(\mathbf 1)|=1$ and $P(a^{-1})=P(a)$. Put $d_j=\max_{k\in\mathrm{supp}(P)}|k_j|$ and $D=\sum_jd_j$. Require every exponent to have parity $d$ coordinatewise, and $n-D$ to be even and nonnegative. A constant phase then works with $Q=0$.
2. For a nonconstant target write $P=a^{-d}p(a^2)$, using coordinatewise squares. Absolutely factor $F=p\bar p-y^d=l\prod_f f^{e_f}$ with monic primes in a fixed order. In the original variables $F(a^2)=-a^{2d}(1-PP^\star)$. The sign is essential. Require $l>0$.
3. Let $Cf=\bar f$ and let $Jf$ be the monic reversal in its multidegree. Try the integer multiplicities $0\le k_f\le e_f$ with $k_f+k_{Cf}=e_f$ and $k_{Jf}=k_f$. Set $h=\sqrt l\prod_f f^{k_f}$. Keep $Q=a^{-d}h(a^2)$ only if $y^dh(y^{-1})=-h(y)$.
4. Apply [Ito et al., Algorithm 1](https://arxiv.org/pdf/2410.02332v3) to each remaining pair at length $D$. A passing representative gives a circuit. Append $(n-D)/2$ copies of $A(a_1)D(i)A(a_1)D(-i)=I$ and multiply the resulting matrices independently. If all candidates fail, no circuit exists.

Widths of Laurent supports add under multiplication, even in the presence of cancellations. They force the shift of any inversion-odd complement. Conjugating a word by a diagonal phase supplies every constant phase of that complement. These two facts make the search exhaustive. The paper also proves the same reduction by factoring the original Laurent residual directly.

At most $2^{\lfloor D/2\rfloor}$ representatives reach the pair test. For each odd $D$ the power $((a_1+a_1^{-1})/2)^D$ reaches that bound with every class realizable. The cost in `5 charges absolute factorization, all candidates, field operations and output. There is no polynomial-time claim for the single-entry problem. If one length works, the complete set of lengths is $D,D+2,D+4,\ldots$.

## Two checks worth trying

* [Two valid orders](checks/examples/two.json) give the same $P$ with inequivalent complements. The [certificate](checks/proofs/two.json) includes both exact phase lists.
* [The first entry](checks/examples/nemeth.json) of the bidegree $(2,2)$ pair of [Németh et al.](https://arxiv.org/abs/2312.09072) has two norm-completing classes with the required symmetries. Both fail synthesis at every length, even with unused signals available. The paper gives a direct obstruction from two vertex coefficients and a separate factor proof. Replay the negative certificate in [squared](checks/proofs/nemeth.json) or [original](checks/proofs/nemeth-raw.json) variables.

## Evidence and contributions

* The [paper](paper/README.md) combines classical multidimensional phase retrieval with the specified-pair test. It derives the multiplicity constraints, sharp family, length statement and a proof of greedy reduction using the exposed coefficients of a product of signed signal blocks.
* The [executable](checks/README.md) implements the compressed and direct factorizations. The separate verifier checks absolute irreducibility by linear algebra, accounts for every complement, replays failed reductions and multiplies all four entries of every circuit.
* The [Lean development](lean/README.md) proves the single-entry equivalence for real angles, exact length, the full matrix and coverage of all complements up to phase. It uses a different finite search over $\mathbb C$ with no pair-test assumption. The optimized algorithm, arithmetic backend, complexity bounds and examples lie outside the formal proof.
* The original pair algorithm and bidegree example retain their authors’ credit. See the [statement comparison](PRIOR.md) for sources. OpenAI Codex assisted with the derivations, writing, implementation, formalization and internal checks. This preprint has not undergone external peer review.
