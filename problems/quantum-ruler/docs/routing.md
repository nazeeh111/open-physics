# When does a different pair supply entanglement?

A measurement program on four spins can have several distinct uses. The [order test](order.md) compares the original two-spin states. This page studies a simpler task. A user chooses a matching, keeps a uniformly selected pair from that matching, randomizes its common orientation and discards the pair label. Which choices produce an entangled two-qubit output?

A single new diagonal measurement could settle this question for the [germanium experiment](valence.md). The numbers in the [worked example](../examples/routing.json) are a design. The diagonal result has **not** been observed.

## An experiment with three readout choices

Use four qubits labeled 1 through 4 cyclically. Require one common state for all readout choices within a preparation. Require a fixed spin basis at each site in which every pair effect tests the ordinary singlet. Each probability is the chance that **both pairs** in a matching test positive on the same copy.

| Choice | Pairs | Corresponding projector |
|---|---|---|
| Horizontal | 12 and 34 | $P_X$ |
| Vertical | 23 and 14 | $P_Y$ |
| Diagonal | 13 and 24 | $P_D$ |

The three choices require separate copies. No assumption of a spin-rotation invariant input is involved. To export a pair, choose one of the two listed edges fairly, discard the other spins, apply the same random rotation to both retained spins and discard the classical labels. This operation is the [twirl](valence.md#one-operational-change-that-needs-no-common-input). It preserves singlet probability and mixes the three triplets uniformly. The calculation concerns the state that this operation would produce **before** invasive readout.

Consider the reported horizontal-start ramp and a different program with an exchange pulse on 23. Assume simultaneous errors of at most 0.05 on their four reported side means, including all calibration and transfer uncertainties. Supply no initial diagonal measurement. Suppose the new post-pulse diagonal interval were $[0.56,0.64]$ after all corrections.

| Preparation | Horizontal output concurrence | Vertical output concurrence | Diagonal output concurrence |
|---|---:|---:|---:|
| Ramp | 0.46–0.70 | 0.22–0.46 | 0 |
| Pulse, proposed extra interval | 0 | 0 | 0.12–0.64 |

Thus in this design both kinds of side output would be entangled for the ramp, and only the diagonal output would be entangled for the pulse. A zero here establishes separability **after the specified operation**. It does not settle separability of either original pair. Positive lower limits also hold for each original edge of the corresponding matching because its singlet fraction is at least the coincidence probability.

Any compatible post-pulse diagonal floor strictly above one half suffices for this switch with these side intervals. There is also an upper consistency limit. The largest feasible diagonal probability on the pulse intervals is $(\sqrt{0.18}+\sqrt{0.26})^2$, about 0.87267. A claimed lower bound of 0.88 would contradict this common-state, common-axis model. If a future preparation differs from the published one, use the new side data or use the [test that needs only one later setting](order.md).

## Exact consistency test

Orient the three products of singlets as in [the four-spin derivation](valence.md#if-the-spin-axes-are-consistent). Then $D=X-Y$ and
$$
 P_X+P_Y+P_D=\tfrac32\Pi_0 ,
$$
where $\Pi_0$ projects onto total spin zero. Write $p,q,z$ for the three probabilities and $m=2(p+q+z)/3$ for the total-spin-zero weight. A nonnegative triple is physical if and only if

1. $m\le1$.
2. $\sqrt p,\sqrt q,\sqrt z$ form the sides of a possibly degenerate triangle.

For necessity, purify the state and contract the four measured qubits against each vector. This leaves three vectors of the stated lengths on the other systems, the third the difference of the first two. For sufficiency choose complex amplitudes of the first two lengths whose difference has length $\sqrt z$. There is a unique vector in the singlet plane with those first two projections. The projector identity gives its squared norm $m$. Add any vector of squared norm $1-m$ orthogonal to that plane.

With interval data, use $[0,1]$ for an unknown probability. First try the lower endpoints. If their sum exceeds $3/2$, there is no solution. If a triangle fails, one lower length $a$ exceeds the sum of the other lower lengths. At the least total mass one can hold $a$ fixed and raise the other two lengths to sum to $a$. To see this, interpolate the other two from their lower values toward any feasible pair. They reach sum $a$ before exceeding that pair. On the line $b+c=a$, minimizing $b^2+c^2$ amounts to placing $b$ as close to $a/2$ as its own interval and the reflected interval for $c$ permit. It suffices to try $a/2$ and endpoints of either interval with roles interchanged. The code works with squared lengths and checks signs before squaring. The report includes a physical point specified by rational squares and, if needed, one difference of square roots.

## What is known about all three outputs

Write $p_i$ for the joint probability of matching $i$ and $\lambda_i$ for the probability of **exactly one** singlet there. The exported singlet fraction is $p_i+\lambda_i/2$. A singlet times a triplet has total spin one. Therefore $0\le\lambda_i\le1-m$ and the exported concurrence satisfies
$$
 \boxed{\quad (2p_i-1)_+\le C_i\le (2p_i-m)_+ .\quad}
$$
Here $r_+=\max(0,r)$. This follows from the two-qubit [concurrence formula](https://arxiv.org/abs/quant-ph/9709029) applied to the twirled state. At fixed probabilities, each endpoint is sharp. Place the unassigned mass in total spin two for the minimum or in a one-singlet subspace of the chosen matching for the maximum.

The three upper endpoints need not be attained together. In fact the **joint** possibilities are exactly
$$
 \lambda_i=\omega_j+\omega_k,\qquad
 \omega_i\ge0,\qquad \omega_1+\omega_2+\omega_3\le1-m
$$
for distinct $i,j,k$. To verify this, use the subspace with one down spin. In its four position coordinates form three vectors with entries $+1/2$ on the first pair of one matching and $-1/2$ on its second pair. These are orthonormal, orthogonal to the uniform vector, and generate the three spin-one multiplets by total-spin lowering. For matching $i$ the exactly-one projector kills its own vector and fixes the other two. This follows by taking antisymmetric differences on its two edges. The projector commutes with total-spin lowering and vanishes in spins zero and two. Taking the weights on the three multiplets proves necessity. Allocating those weights there and the unassigned remainder to spin two proves sufficiency.

For a box with lower and upper endpoints $l_i,h_i$ the instrument uses the safe upper probability $\bar p_i=\min(h_i,3/2-l_j-l_k)$. It bounds $C_i$ below by $(2l_i-1)_+$ and above by
$$
 \min\left\{\bar p_i,\ \big((4\bar p_i-2l_j-2l_k)/3\big)_+\right\}.
$$
These interval bounds can be conservative. All decisions, including zero, are made before display rounding.

## How to do the third measurement

A verified exchange of sites 2 and 3 before a horizontal assay would map the diagonal matching to the measured one. Characterize the **combined** pulse and sequential readout as a joint effect. Prepare independent references with known singlet and triplet populations and probe coherent errors. Reusing a preparation pulse as its own calibration can manufacture a spurious switch. Interleave directions and sham operations, hold the dwell distribution fixed, retain losses and denominators, and set a simultaneous confidence budget before reading the outcome. Use the [effect bounds](valence.md#measurement-contract-and-next-run) or another independently justified interval for each input.

```sh
python3 -S -m quantum_ruler analyze examples/routing.json
python3 -S -m quantum_ruler verify examples/routing.json reports/routing.json
python -m unittest tests.test_routing -v
```

The [calculator](../quantum_ruler/routing.py) implements `qr-routing/1`. The [tests](../tests/test_routing.py) check the projector identities, construct attaining states and compare every box on a five-point grid of lengths against an independent finer grid. The [report](../reports/routing.json) identifies which observations are proposed.
