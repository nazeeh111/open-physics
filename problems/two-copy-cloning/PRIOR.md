# Earlier results and checks

The comparison uses both the statement and the title. The local identifier P17 belongs to the [physics research plan](../../RESEARCH_PLAN.md#p17).

## The 2026 paper

[Parallel repetition in the two-player quantum cloning game](https://arxiv.org/abs/2608.00930v1) by E. Coe Naig and Stephen A. Fenner gives $(5+\sqrt{17})/16 \leq \omega_2 \leq (11+\sqrt{65})/32$ in Theorem 4.1 and Corollary 5.1. The lower value is about $0.5701941$ and the upper about $0.5956956$.

For the lower strategy, form $N$ by stacking the four Bell contractions with their factor $1/2$ omitted. The average test is $N^*N/16$. The controlled signed flips in [strategies.py](checks/strategies.py) give the characteristic polynomial of $NN^*$ as

```math
(t-2)^2(t-3)^3(t-4)^2(t-5)^3
(t^2-7t+4)(t^2-10t+8)(t^2-11t+22).
```

The largest eigenvalue is $5+\sqrt{17}$. The $64\times64$ product adds 48 zeros. For the upper bound, contracting one competing Bell pair on a common referee wire costs $1/2$ in operator norm. The two endpoint challenges cost $1/4$ since their decoders act on opposite players and both coordinates change. Keeping only one competing pair for the other overlaps gives the comparison matrix in Section 1.2 of the [compatibility paper](paper/compatibility.pdf). Its characteristic polynomial is $(t-2)(t-3)(t^2-11t+14)$ after scaling by four. The factor of sixteen in the final value includes averaging the four challenges.

## Public advances

[Chucheng Xiang's archive at 3541eb8](https://github.com/xccElephant/two-copy-cloning-game-bounds/tree/3541eb8b5284453a513f0458ed928123c3b41729) gives the same cubic used here and the four commutations for that circuit. The from-scratch replay reconstructed the state, verified all four commuting pairs and computed its exact success probability. The smaller upper certificate passed with zero residual words and bound $14402843421928886609/25000000000000000000$. Xiang's larger certificate reports $719528587/1250000000$.

```sh
python3 -IB scripts/verify_lower_bound.py --solve-from-scratch
python3 -IB scripts/verify_nc_sos.py certificates/cert_nc_sos_T2.json.gz
python3 -IB scripts/verify_nc_sos.py certificates/cert_nc_sos_T3_P01_SameCoord.json.gz
```

[Ronak Patel's archive at 36b65a8](https://github.com/ronak14p/two-copy-quantum-cloning-bound/tree/36b65a8decb1df7f700eb9398b5e58298096cb21) gives its own permutation strategy. The exact replay, run from its `verifier` directory with NumPy, gave 3,892 words, 962 columns and the following totals.

```text
constant            36822951782632602931138688
absolute residual   47848990226679566976
upper               143839842311026678166819/250000000000000000000000
```

Run `python3 -B verify.py` in that directory. The replay included the Bell expansion, 256 Pauli products and the rotation quadrature. The local strategy check independently implements the ten active rows in Patel's construction. Neither external upper certificate is an input to the new upper proof.

## Search for a resolution

On 12 December 2026 we checked the [QIQCOP statement](https://qiqc-op.com/problem/op_f92f25883c32f923/) and its [progress issue](https://github.com/Naixu-Guo/quantum-open-problems/issues/186), the [Left to Solve entry](https://lefttosolve.com/physics/p/exact-two-copy-quantum-cloning-game), public papers and proof repositories, and the branches and pull requests of [open-physics](https://github.com/nazeeh111/open-physics). The matching changes in [217986](https://github.com/lefttosolve2/open-math-agents/pull/217986), [239977](https://github.com/lefttosolve2/open-math-agents/pull/239977), [241894](https://github.com/lefttosolve2/open-math-agents/pull/241894) and [250459](https://github.com/lefttosolve2/open-math-agents/pull/250459) contained problem statements with proof placeholders. The [formalization of 2608.00930](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2608.00930) covers the published bounds. We found no matching proof of an exact unrestricted value.
