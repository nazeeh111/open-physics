# How long an interval do two numbers force?

[Read the paper](interval.pdf) · [LaTeX](../paper/interval.tex) · [Try the two inputs](https://nazeeh111.github.io/quantum-ruler/#interval) · [Explore the fitted chains](https://nazeeh111.github.io/quantum-ruler/#ising)

Keep a specified interval of $n$ spins. Discard everything else. A state is **biseparable** if one can prepare it by drawing a split at random and preparing one state on either side. The parts can interleave, and the split can vary from one draw to the next. In every other case the interval is genuinely multipartite entangled.

The **genuine weight** is the smallest fraction of a pure ensemble that is entangled across *every* split. A positive result excludes biseparability. It need not mean that a distant pair is entangled after its neighbors are removed.

## A lower bound and its limit

Measure the transverse polarization $m=\langle Z_0\rangle$ and the nearest-neighbor product $x=\langle X_0 X_1\rangle$ along an orthogonal axis, in Pauli units. Define
$$
s_0(\lambda)=\int_{-\pi}^\pi |1-\lambda e^{ik}|\,\frac{dk}{2\pi},
\qquad \delta=s_0(\lambda)-m-\lambda x.
$$
Here $\lambda$ is a choice of test direction. The inequality $\delta\ge0$ holds for **every** translation-invariant infinite qubit chain. No temperature or Hamiltonian is needed.

For $0.655\le\lambda\le107/163$ set $d=2\delta/(1-\lambda)$. If $d\le10^{-6}$ and $n\ge32$, the weight is at least
$$
\max(0,\ 0.52-60(n-25)d).
$$
The instrument evaluates a sharper inequality with a wider operating range. Its edge costs bound the probability that a split cuts each nearest-neighbor bond. The proof uses an operator contraction valid for each state in a decomposition of the reduction. Exterior spins lost at the two ends are charged separately. No independence between cut events is assumed.

The [two-mean example](../examples/interval.json) gives simultaneous floors of 0.88207 and 0.34875. They force at least **24.13%** genuine weight at 100 spins and a positive weight for lengths 32 through 224. An explicit mixture of products of 55,039-site blocks is compatible with the floors. This provides an upper limit to inference. The gap between 224 and 55,039 is unresolved.

For the exact means of the ideal gapped Ising chain the lower and upper bounds on the longest inferable interval both grow in proportion to $1/\delta$ at low temperature. That order is optimal for these two means. A separate Gaussian decomposition proves biseparability of sufficiently long intervals of the actual thermal state. It isolates ordinary spins. Bounding the size of the remaining group would be a stronger claim.

## Two measurement contracts

1. **Static averages** use [`qr-interval/1`](../examples/interval.json). Supply lower limits that hold jointly on the same spin ensemble, with the same translation weights. `stationary` concerns a specified interval. `uniform-origins` concerns the mean translated state. A positive bound on its weight also bounds the average of the weights. For `finite-open` provide `chain_sites` and the mean over internal bonds. The proof inserts an uncorrelated seam, discounts the bond mean and removes the windows crossing the seam. A field of view with unknown sampling weights cannot be treated as uniform. The code checks compatibility, including a product construction where possible. An inconsistent or unresolved feasibility check withholds the witness.
2. **A binary probe** uses [`qr-mode/1`](../examples/mode.json). The [report](../reports/mode.json) gives signed coefficients of spin strings divided by the square root of `norm_squared`. One coherent measurement on 25 sites can read their normalized sum. One minus in a million trials would force **14.31%** at 100 spins at risk at most $\exp(-5)$ under the stated calibration. It requires the fixed probe, prior betting rule and no postselection. The conditional observed minus probability must be at least 0.95 times its ideal value less $10^{-7}$. The target is the mean of the premeasurement states conditional on the history used for calibration. The guarantee need not apply to a sequence of hidden preparations. A rare run can differ from that conditional average.

Both examples are designs. No such calibrated measurements are claimed. For 100 spins, at the fixed test ratio 0.655, even a change in the lower score from 1.1104963 to 1.1104962 drops the certified length from 100 to 99. Large lengths require extremely small systematic errors.

## What the cobalt niobate fit predicts

[Liang et al., Fig. 5](https://doi.org/10.1038/ncomms8611) fit a free-fermion chain to the heat capacity of CoNb₂O₆. For the transverse field along $b$, the effective model in kelvin is $H=-(\Gamma/2)\sum_i(Z_i+\lambda X_iX_{i+1})$. We enclose both the caption ratio and the ratio from $J_0/(2\Gamma)$ for $J_0=21.4$ K. At 8 T the interval is $[0.655,107/163]$. At 6.5 T it is $[0.806,10.7/13.24]$. These are ranges of conventions, with no confidence level. We do not report an interval certificate for the near-critical 5.4 T fit.

| Temperature at 8 T | Selected interval | Conclusion about that interval | Entangled pair distances |
|---|---:|---|---|
| 0.35 K | 100,000 | At least 46.15% genuine weight | 1 and 2 steps |
| 0.45 K | 10,000 | At least 5.30% genuine weight | 1 and 2 |
| 1 K | 100,000 | Open | 1 and 2 |
| 7 K | 100,000 | Biseparable, entangled across every fixed split | 1 |
| 7.455 K | 100,000 | Biseparable | First pair open, all farther pairs separable |
| 8 K | 100,000 | Biseparable | None |

At 7 K every fixed split cuts a neighboring entangled pair. A mixture allowed to isolate a different spin in each term evades that argument. At 1 K only the nearest neighbors are entangled for the 6.5 T fit, whereas the second pair is also entangled for the 8 T fit. At 7.455 K the first pair changes sign between the endpoints of the 8 T ratio box. The table makes no interpolation claim between temperatures.

**These are properties of the ideal chains.** The heat data begin at 0.45 K, so the 0.35 K point extrapolates below the measurements. The authors report glassy response at low temperature above 7 T. [Woodland et al.](https://arxiv.org/abs/2308.07699) resolve additional interactions. No measured interval length follows from the fit. A direct test would need the two spin means or a calibrated probe.

## Read and reproduce the records

```sh
python3 -S -m quantum_ruler verify examples/interval.json reports/interval.json
python3 -S -m quantum_ruler verify examples/mode.json reports/mode.json
python3 -S -m quantum_ruler ising --field 8 --temperature .35 --sites 100000
python3 -S -m quantum_ruler ising --field 8 --temperature 7 --sites 100000
python3 -S -m quantum_ruler ising --field 6.5 --temperature 1
python3 -m tools.check_interval
```

* `through` is a sufficient endpoint starting at `from_sites`. Zero means this test gives no such length. Null at the ground state means all lengths above the starting size.
* `blocks_suffice` describes a **different preparation** matching both exact means. Null means the construction did not provide an endpoint.
* `biseparable_from` applies to the actual ideal thermal reduction. The field is null at zero temperature or when the conservative finite bound would be too large to print. Neither endpoint is asserted to be the transition length.
* `pair_test` reports each margin enclosure and explicit decisions. Nonpositive upper limits propagate to all greater distances by the transfer argument. A sign-straddling enclosure is left open unless monotonicity decides it.

The [independent check](../tools/check_interval.py) needs NumPy. It verifies grid coverage, spin and string conventions, thermal Fourier coefficients, the two-mean construction and the finite Gaussian channel. The proof of the continuum bounds, including truncation and interpolation, is in the paper.
