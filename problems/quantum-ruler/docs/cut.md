# How many spins must meet across a cut?

[Read the paper](cut.pdf) · [Run the test](https://nazeeh111.github.io/quantum-ruler/#both-sides) · [Check the 28-spin example](../reports/cut.json) · [Inspect the proof code](../quantum_ruler/cut.py)

Suppose two chains could share a very large quantum group, but each such group visited only one spin on the other chain. Ordinary entanglement depth could still be large. This test asks how many sites **of each side** must occur together in a single factor.

## The hypothesis being tested

Divide the sites into sets A and B once. For each pure product preparation, split the spins into any groups. Inside a group allow an arbitrary quantum state. The partition may change from one preparation to the next and all randomness may be shared. Count the smaller of the group's two site counts. We test whether **all** groups in **some** decomposition can have smaller count at most $k$.

* Setting $k=0$ permits arbitrary entanglement inside each chain, with only classical correlations between chains.
* Setting $k=1$ allows a group of a million spins on A and one on B. A different group can reverse the roles.
* Ruling out $k=2$ forces positive weight on a preparation containing one group with at least three spins on A **and** three on B.

The positions can vary. The result does not identify a particular pair of sites, and tracing out all but a subset of the group can leave a separable state.

## What to measure

Use spin halves in equilibrium, matched spatial phases on the two sides and the same spin response throughout the energy scan. Measure the difference and sum channels. Average over $p$ equally weighted orthogonal spin directions. At a general wavevector combine both spatial quadratures, equivalently the opposite-momentum average. A momentum window must be normalized and identical in the two channels.

Denote by $O$ a lower bound on the selected difference mass above **true** absolute energy $E_*$, and by $V$ an upper bound on the seen sum mass. Both use the same intensity units. Suppose the **entire** sum mass is at most $U=(1+t)V$. Include the elastic line, the quasielastic region, unmeasured high energies and all other missing sum intensity. All leakage, backgrounds, form factors and instrumental effects have to be covered by the supplied bounds. The lower temperature sensitivity is

$$
 f=\tanh^2\!\left(\frac{E_*}{2k_{\mathrm B}T_{\max}}\right).
$$

In a measurement with scale $g$ physical units per recorded unit, a lower bound on the contrast is $4g(fO-U)$. Use a lower bound on $g$ only when the difference in parentheses is positive. A positive sign is already sufficient to exclude separate sides. To count sites one needs a scale. For a spin-half ladder an upper bound $R$ on the complete reciprocal-period average of both channel masses gives $g\ge1/(2R)$ from the spin sum rule. The average must cover the entire period and all energies. A local momentum average can exceed this period average.

The [cut theorem](../paper/cut.tex) gives the following sharp upper limits for the contrast if the smaller count is always at most $k$. They are uniform over arbitrary site phases, group shapes and system sizes. Strictly exceeding an entry excludes that column's hypothesis.

| Matched spin response | $k=0$ | $k=1$ | $k=2$ | General $k\ge2$ |
|---|---:|---:|---:|---:|
| One direction | 0 | 4 | 8 | $4k$ |
| Two equal orthogonal directions | 0 | 2 | 4 | $2k$ |
| Equal three-axis trace | 0 | 2 | $8/3$ | $4k/3$ |

In a pure product the difference between two variance sums is a sum of connected spin correlations crossing the partition. The proof replaces all the connected correlations at any one qubit by ordinary correlations of a single auxiliary state. This permits sharp bounds on the whole row of correlations even when a pure component is polarized. Convexity of the quantum Fisher information and concavity of variance give the same upper bound for mixtures.

## An experimental target for DIMPY

The [two available peak constraints](limits.md) leave the direct leg split open. A proposed absolute measurement at 70 mK uses $E_*=0.25$ meV, $V/R=0.20$, $t=0.20$ and a matched spin trace. To force at least three spins on each leg, the lower difference mass divided by the full-period upper limit must **exceed 1.573334**. At 1.5 K the sufficient target is 2.816541. These are design numbers. See the [channel settings and controls](experiments.md).

```sh
python3 -S -m quantum_ruler cut-target --each 3 --axes 3 --temperature .07 --energy .25 --even .20 --tail .20
python3 -S -m quantum_ruler verify examples/cut.json reports/cut.json
python3 -S -m quantum_ruler cut-family --m 32
```

The `qr-cut/1` file contains the two named sides, component count, kernel description, calibration and a `qr-parity/1` file. With `mode=relative` the test can force one spin on each side. Use `mode=absolute` with `physical_per_unit_lower` for a calibrated signal or `mode=period` with `full_period_sum_upper` for the complete ladder sum. Explain the calibration in `evidence`.

### A total ceiling and a missing fraction have different meanings

A joint fit can change both channel weights. Let $v$ be a candidate value of the **actual** observed even mass. The following two contracts are deliberately distinct.

* With `even_tail_ratio_cap` equal to $t$, the missing even mass must be at most $t v$ at every feasible value of $v$. A small $v$ implies a small missing signal.
* With `even_tail_ratio_cap` set to `null` and `even_total_upper` equal to $U$, only the total is bounded. The verifier requires $0\le v\le U$ and subtracts $U$ even if a [coherent measurement](interference.md) forces $v$ close to zero. Without either bound the sign test stays open.

The [fixed-total control](../examples/even-total.json) demonstrates the distinction. Use two spins at 1 K with populations proportional to $1,0.01,0.005,0.0005$ in the orthonormal basis

$$
 |00\rangle,\quad(3|10\rangle-|01\rangle)/\sqrt{10},\quad
 (|10\rangle+3|01\rangle)/\sqrt{10},\quad |11\rangle.
$$

Any full-rank state is thermal for a suitable Hamiltonian. This one is separable. Before normalization, subtract 0.1 times the uniform phase average of the product projectors on the unnormalized vectors $(|0\rangle+\sqrt{0.015}e^{i\phi}|1\rangle)\otimes(|0\rangle-\sqrt{0.015}e^{i\phi}|1\rangle)$. The remainder is diagonal and positive. For $x$-spin readout on the first gap the odd mass is about 0.198917 and $v$ is a quarter of that. The amplitude of half the difference minus the sum vanishes. The total even mass is about 0.249261, less than 0.275 but far above $1.1v$. Assigning a 10% tail cap would exclude a real separable alternative. The [correct answer](../reports/even-total.json) is unresolved.

## Every triple can agree and the global answers can differ

This is a mathematical control. Put $a=6m+2$ spins on each side for an integer $m\ge2$. Couple each side to its maximum spin and those two spins to a singlet. Mix that singlet with white noise of weight $2/3$. The projector Hamiltonian in the paper realizes this as an exact Gibbs state.

Every reduction on up to three sites agrees with **one common fully separable preparation**. With probability one third, draw an axis and align the two rows oppositely along it. Otherwise, match the rows at random and independently draw an opposite direction pair on each matched bond. The two-spin dot products and all odd Pauli moments agree. Yet the dynamic contrast forces a single group with at least $m+1$ sites of each side.

| Spins per side | Required in one group on each side | All individual reductions guaranteed fully separable through |
|---:|---:|---:|
| 14 | 3 | 3 sites |
| 194 | 33 | 4 sites |
| 2,048 | 342 | 5 sites |

For the 28-spin example, even after widening the synthetic intensities and allowing 5% additional even signal, the contrast is at least 2.7975998. The threshold for three sites per side is $8/3$. This asks about a group in the whole system. It does not certify an entangled six-spin marginal.

There is a precise sense in which four-site information is necessary and sufficient to exclude separate sides in this family. Write $A,B$ for the two total spin vectors and $X=A^2+B^2$. The expectation of $X[(A+B)^2-2X/(a+2)]$ is nonnegative on separate sides but negative for the constructed state. It is assembled from correlators involving up to four sites. Three-site means cannot work because of the common alternative. **Order counts the sites in each correlator.** A full outcome distribution of a collective measurement can encode higher-order correlations. Moreover, separate fully separable descriptions of individual four-site reductions can fail to extend to one compatible preparation of the full crystal.

[Independent spin-matrix tests](../tests/test_cut.py) · [Source and scope](evidence.md) · [Return to the atlas](https://nazeeh111.github.io/quantum-ruler/#both-sides)
