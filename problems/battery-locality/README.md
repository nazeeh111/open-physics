# Square-root battery locality in quantum charging bounds

> **Status for citation (2026-12-16).** For the extremal function F(k) of Open Quantum Problems PO4, the supremum of ‖[H_B⊗I, C]‖/(q g ‖C‖) over qubit batteries with interaction size at most k and supplied decompositions, with an arbitrary finite auxiliary, this unrefereed preprint proves F(1) = 2 and, for every integer k ≥ 2, max{2, √(k+1)} ≤ F(k) ≤ min{2(k−1+1/k), 30720√k}, hence F(k) = Θ(√k). The new ingredient is the unrestricted upper bound 30720√k, which settles PO4's growth question (order √k, not k). The lower bound builds on Mathew's construction (arXiv:2609.06104), which posed the question, and the linear bound 2(k−1+1/k) is Wang's; Kuwahara gave the earlier bound 6k. The result is asymptotic: the constant is loose, and 30720√k is smaller than the linear bound only for k above about 2.36×10^8. The theorem is Lean-verified for qubit batteries (Battery.Qubit.theorem_1_1, standard axioms), and we have high confidence in it. The paper's remark that the upper bound extends to arbitrary finite local dimensions is not formalized or checked. The optimal leading constant and the effect of initial-state constraints remain open.
>
> Pinned commit: [`7b1196e`](https://github.com/nazeeh111/open-physics/tree/7b1196e005ca0e0e2be8f9eecfc1a80f99d78b27/problems/battery-locality) · Paper: [locality.pdf](paper/locality.pdf) (blob `39dda83`) · [Lean theorem (qubit batteries)](lean/Battery/Qubit.lean) · [Lean README](lean/README.md) · [How to cite](#cite)

**Companion result on initial states.** The [initial entanglement study](../battery-entanglement/README.md) addresses the separate power question from the ground space. It determines the product optimum and the relative entropy cost for Mathew’s matching, then quantifies how the permitted charger and the time window change the answer. The historical status above concerns the original locality result.

[Paper (PDF)](paper/locality.pdf) · [LaTeX](paper/locality.tex) · [Source bundle](paper/arxiv/locality.tar.gz) · [Lean proof](lean/README.md) · [Reproduction](#reproduce-the-checks) · [Prior work](PRIOR.md)

**The preprint proves $F(k)=\Theta(\sqrt{k})$.** The lower bound is realized by finite qubit systems. The converse is uniform in both system sizes, the number of interaction terms, and the effective charging locality $q$.

This is [P3 in this repository](../../RESEARCH_PLAN.md#p3) and [PO4 in Open Quantum Problems](https://openquantumproblems.com/np/PO4). The result concerns the instantaneous commutator norm. The best leading constant and the performance under additional initial-state constraints are separate questions. The preprint has not been peer reviewed.

## Statement

Take a battery $H_B=\sum_X h_X$ with $|X|\le k$ and $g=\max_i\sum_{X\ni i}\|h_X\|$. Let $C$ be a charger on the battery and an arbitrary finite auxiliary. Write $q=k_C^{\rm eff}$ for the largest number of battery sites in any one charging term. The two Hermitian decompositions are supplied. Use operator norms and take the supremum only over positive denominators.

$$
F(k)=\sup\frac{\|[H_B\otimes I,C]\|}{qg\|C\|}.
$$

Theorem 1.1 gives $F(1)=2$ and, for every integer $k\ge2$,

$$
\max\{2,\sqrt{k+1}\}\le F(k)\le
\min\{2(k-1+1/k),30720\sqrt{k}\}.
$$

The square-root upper bound establishes the order without any power-law assumption. Its explicit constant is loose. Wang's linear estimate is more useful for small $k$.

## Why the cancellation matters

A triangle inequality on individual charging terms can replace $\|C\|$ by the much larger sum of term norms. The proof keeps the whole charger.

1. For $H=H_B/g$, the exponential $R=\exp(H/(128k))$ admits a positive expansion into products of projections on disjoint sets. The load of the enlarged projection weights through each site is at most $1/(4k)$.
2. Introduce one binary register per projection label. For real arguments, each block of the map in Section 4 averages away a set of battery sites. At $i/(2\sqrt k)$ the map gives $R^{1/2} C R^{-1/2}$ exactly. Equation (13) is the weight cancellation that makes this work.
3. Each side of a compressed matrix entry sees at most $q$ occupied sets. This limits the degree of the numerator to $2q$. The multiplier lemma controls the denominators even when many labels overlap.
4. Complex interpolation yields a derivative estimate. When $q/\sqrt k$ is small, the difference at the two imaginary arguments and a contractive logarithm integral avoid losing a factor of $\sqrt k/q$.

## Constants and credit

[Sheryl Mathew](https://arxiv.org/abs/2609.06104v1) introduced the complete-graph construction. For even $M\ge4$, the two models have $k=M-1$, $q=1$, $g=2$ and $\|C\|=\sqrt{M/2}$. The commuting and noncommuting commutator norms are $2\sqrt{2M}$ and $\sqrt2\,M$. The normalized values are $2$ and $\sqrt M$. Mathew's factor $\sqrt M/2$ compares the latter with the commuting ceiling. A cycle assignment in Section 2.3 gives the lower bound for either parity.

[Tomotaka Kuwahara](https://arxiv.org/abs/1509.00521) proved the $6k$ estimate. [Ximing Wang](https://github.com/vexpaer/justsomepaper/blob/96660ab7ce6bb0fe7b3a596ee1e30bcb54357fb9/papers/po4-battery-locality-partial-bounds/PO4_Battery_Locality_Manuscript.md) obtained $2(k-1+1/k)$ and matching orders for restricted classes. The preprint supplies the unrestricted converse. The initial connected expansion has precedents in quantum statistical mechanics, detailed in [the source review](PRIOR.md).

The research question, normalization, checks and publication scope were specified by Nazeeh Abdul-Hadi. OpenAI Codex developed the unrestricted argument, prepared the manuscript and verification material, and ran separate fresh-context mathematical checks. One fresh reader also suggested the cycle assignment for the odd case. These checks do not constitute outside peer review.

## Formal verification

[Lean 4](lean/README.md) proves [all of Theorem 1.1](lean/Battery/CycleResult.lean) for the [supremum over the specified finite systems](lean/Battery/Problem.lean). This includes the exact one-site value, the cycle construction for both parities, Wang's weighted matching estimate and the unrestricted square-root converse. The analytic argument uses a strip estimate where the manuscript uses a logarithm integral. All 44 [audited declarations](lean/Acceptance.lean) depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Reproduce the checks

Run from this folder with Python 3.11 or later. The two exact checks use only the standard library. The dense replay requires NumPy.

```sh
python3 -O checks/reference.py
python3 -O checks/stars.py
python3 -O checks/replay.py
python3 checks/paper.py
```

- The reference check tests the spectral sign average and the weighted matching decomposition with rational arithmetic, including repeated labels and exact endpoints.
- The exact Pauli replay checks the pairwise Pauli relations and support counts through $M=65$ and every perfect matching of the stated form at even sizes in that range.
- The dense replay checks Mathew's $M=2,4$ matrices, the connected expansion recovered from subsystem exponentials, the compression at real and imaginary arguments, the numerator degree, and the logarithm integral in an eigenbasis. Inputs include exact cancellation, noncommuting overlaps and a three-dimensional auxiliary. Negative controls omit the nested-vector overlap or charge a shared label twice. The replay must detect each error.
- The paper check validates the archive, compiles only the bundled source in a fresh directory with pdfLaTeX, and rejects unresolved references or box warnings. Use `--match` to compare PDF bytes on the same TeX Live 2026 setup or `--write` to rebuild. The source archive contains one top-level file with its bibliography.

The finite tests exercise identities in the proof. The mathematical and formal proofs establish uniformity over all finite sizes.

## Cite

```bibtex
@misc{AbdulHadi2026Locality,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Square-root battery locality in quantum charging bounds},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-physics, commit 7b1196e005ca0e0e2be8f9eecfc1a80f99d78b27},
  url          = {https://github.com/nazeeh111/open-physics/tree/7b1196e005ca0e0e2be8f9eecfc1a80f99d78b27/problems/battery-locality},
  note         = {Software Heritage: swh:1:dir:202761e3ffb94ba350d482052c32e5d5737ef8b1;origin=https://github.com/nazeeh111/open-physics;anchor=swh:1:rev:7b1196e005ca0e0e2be8f9eecfc1a80f99d78b27;path=/problems/battery-locality/}
}
```
