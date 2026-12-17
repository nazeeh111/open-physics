# Complementary correlations for a qubit and a qutrit

**Partial result. The general inequality remains open.** For all states, including mixed and rank-deficient states on $\mathbb C^2\otimes\mathbb C^3$, we obtain the strict bound

```math
I(Z:Q)+I(X:R)-I(A:B)<1/200\ \text{bit}.
```

Here $Z,X$ and $Q,R$ are the qubit and qutrit mutually unbiased pairs, respectively. Each measured mutual information is classical. The quantum mutual information is $I(A:B)=S(\rho_A)+S(\rho_B)-S(\rho_{AB})$. The question asks whether the same excess is **at most zero**. Products give zero.

[Paper](paper/complementary.pdf) · [TeX](paper/complementary.tex) · [Bundled source and certificates](paper/arxiv/complementary.tar.gz) · [Exact checks](checks/README.md) · [Lean 4](lean/README.md) · [Search and controls](experiments/README.md) · [Prior results](PRIOR.md) · [Problem statement](../../RESEARCH_PLAN.md#p2)

## Cases with a proof of the zero bound

Each row gives a sufficient condition. No condition in this table imposes a positive lower bound on the eigenvalues.

| Condition | Where to look |
| --- | --- |
| The qubit marginal lies in the region given by the secant inequality. This includes a uniform qubit readout. | Sections 1–4 |
| The joint state splits along one measured qutrit ray. Every zero-probability qutrit outcome gives such a split. | Section 6 |
| Subtracting the product of the marginals leaves a single tensor product or zero. This covers every mixture of two product states, including nonorthogonal records and unequal priors. | Section 8 |
| The qutrit marginal is uniform on its support. | Sections 10, 11 and 17 |
| The state is sufficiently close to the product set or the qubit marginal is sufficiently close to pure. | Sections 13–17 |
| One diagonal matrix of conditional qubit means commutes with the qutrit marginal. In particular, it suffices for one measured readout to attain its Holevo information. | Section 20 |
| Each table has at most two distinct conditional qubit means among occupied qutrit outcomes. | Sections 22–23 |
| One qutrit readout is uniform, or one qutrit outcome in either basis has probability at least $7/10$. | Section 24 |

The results use the actual Born tables. For example, the conditional mean at an occupied column in the first table is $\Pr(Z=+1\mid Q=j)-\Pr(Z=-1\mid Q=j)$. A uniform qutrit readout fixes the three column totals at $1/3$. The qutrit marginal may have coherences and zero eigenvalues.

## Other results

- With one qubit marginal fixed, the paper determines the largest excess over **all** finite-dimensional extensions and arbitrary finite measurements on the other side. A binary ensemble recorded in dimension four attains it. Maximizing also over the qubit gives an excess strictly between $0.0233623406931$ and $0.0233623406932$ bits.
- With one rank-one yes/no question in each setting on the other party, squared overlap $1/3$ suffices in every finite dimension. This is the theorem used after grouping columns with equal posteriors.
- For every $c<2\log(2)/27$ with the natural logarithm in the constant, there is a neighborhood of all products on which the gap in bits is at least $c\,I(Z:Q)I(X:R)$, also in bits. Section 14 gives the limiting example. Section 16 allows the rank and outcome supports to vary.
- Section 21 gives an information loss estimate for measurements and a sufficient matrix test using the two observed tables and the qubit marginal. The tables alone do not specify the unmeasured Bloch coordinate. A negative lower bound from that test would be inconclusive.

## What remains

If a positive excess exists, some state attains its positive maximum. Sections 18 and 22 show that **every such maximizer** must have rank six, all twelve table entries positive and the stated logarithmic stationarity equation. This conclusion concerns maximizers. It does not independently rule out a smaller violation at a singular state.

A violation would require all four local readouts to be nonuniform. Every qutrit outcome would have probability strictly between $0$ and $7/10$. Both measurements on the qutrit would lose information, neither score would commute with its marginal and at least one table would need three distinct conditional means. The missing step is a nonpositive excess at all remaining full-rank stationary points, or a verified strict counterexample. [Methods and limitations](ROUTES.md) gives more detail.

The article credits the earlier authors and the contributions of OpenAI Codex to the proofs, computations, formalization and writing. The checks include independent reconstructions of several arguments. This work has not been peer reviewed.
