# What can seven temperatures tell us about the same copper bonds?

Three different calculations start from the same [public table](https://github.com/asche1/EntanglementWitnessesTutorial/blob/9b1d5ebeb066cd1de029c0edf9eedb516d6f7274/CopperNitrate_dimer/CopperNitrate_SdotS.dat).

* **A formula check.** At the last point a notebook squares a negative quantity. Applying the nonnegative part in its own displayed formula changes one squared concurrence from 0.0054642 to zero.
* **A conditional change of entanglement.** Use a thermal model only for the last point and allow the other six states to be arbitrary. With the budgets below, at least 35.20% of the sampling weight lies on intradimer bonds that have entangled reduced states at the first point and separable reduced states at the last. This is a fraction of bonds when all weights are equal.
* **An incompatibility.** If we instead impose a stronger equilibrium model at both ends, a single positive gain cannot fit the two endpoints within twice the tabulated errors. This holds for all three specified interaction profiles. At three times the errors this particular contradiction disappears.

These conclusions have different premises. No observation forces the thermal assumptions. The second calculation has explicit feasible examples. The third supplies no entanglement inference.

[Example](../examples/series.json) · [Report](../reports/series.json) · [Source reader and calculation](../quantum_ruler/copper_series.py) · [Integer proof](../tools/heat_bounds.py) · [Checks](../tests/test_copper_series.py)

## 1. Fix the physical meaning of the table

The [Scheie notebook](https://github.com/asche1/EntanglementWitnessesTutorial/blob/9b1d5ebeb066cd1de029c0edf9eedb516d6f7274/CopperNitrate_dimer/CopperNitrateEntanglement.ipynb) attributes the values to [Xu et al.](https://doi.org/10.1103/PhysRevLett.84.4465) and describes setting the peak to the physical cap. The [published analysis](https://arxiv.org/pdf/cond-mat/9908201#page=5) is based on fitted neutron data. We checked the pinned notebook text and numeric table. We have no detector reduction, covariance, gain history or independent absolute calibration from this notebook.

Let $y_i,e_i$ be the positive magnitude and listed error in column $i$. The candidate means are $g_i=-\langle\mathbf S_A\cdot\mathbf S_B\rangle$, averaged over the same physical strong bonds with the same nonnegative weights summing to one. For the base sensitivity take
$$
 g_i\in s[l_i,h_i],\qquad [l_i,h_i]=[y_i-2e_i,y_i+2e_i],\qquad s>0.
$$
The gain $s$ converts the normalized table to physical units. Each temperature lies within 0.05 K of the tabulated value. Both allowances are choices. They must jointly cover digitization, fit errors and transfer for the interpretation to hold. No Gaussian assumption, independence or confidence level is attached. The [earlier analysis using an absolute cold fit](evidence.md#copper-nitrate--two-pinned-tables-and-an-independent-calibration-question) is separate.

For one pair the singlet probability is $p=1/4+g$. Always $g\le3/4$. In a state invariant under common rotations, the triplet weight is uniform and concurrence is $[2g-1/2]_+$. In a general state this is only a lower bound. Neither the concurrence of the mean state nor a mean of squared concurrences can usually replace the concurrence on each bond.

### A small but consequential calculation detail

The markdown cell at zero-based index 2 displays the positive part. The code cell at index 3 evaluates the squared untruncated expression. For a fixed reported magnitude $0\le y\le3/4$ the expression is
$$
 c=2(2|y/3|-|1/4-y/3|)=2y-1/2.
$$
At $7.0055107\ldots$ K the value $y=0.2130398671\ldots$ gives $c=-0.07392026578\ldots$. The code produces $c^2\in[0.005464205693,0.005464205694]$. The intended single-pair quantity is $\max(0,c)^2=0$, also zero throughout the twice-error interval at that fixed normalization. The other six central values have $c\ge0$. A clipped interval should be propagated through the positive part, especially near the threshold. This check concerns the notebook's **one-neighbor contribution**. It says nothing about the total two-tangle of the crystal or the accuracy of the original experiment.

## 2. Use just the warm point to constrain an unknown gain

At the last point alone assume every selected pair belongs to a thermal system of the [form proved here](pair-heat.md#1-one-pair-against-an-arbitrary-environment). Its strong exchange lies between 0.440 and 0.444 meV. Other terms involving one selected endpoint at a time have **combined spectral diameter** at most 0.324 meV per selected pair. This is twice the 0.162 meV contact budget in the dispersion profile. No other terms touch that pair. The rest of the Hamiltonian may be arbitrary. These are upper budgets. Weak interactions need not be present. There is no assumption of spin symmetry, uniform bonds or equilibrium at lower temperatures.

Equation (1) of the [pair proof](pair-heat.md) puts each warm singlet probability in $[0.392739970322,0.432589965592]$ and each warm concurrence at zero. Hence
$$
 s\ge\frac{0.392739970322-1/4}{h_6}>0.59364049.
$$
The upper endpoint also gives $s\le0.98361664$. At any earlier row the mean concurrence is at least $[2s l_i-1/2]_+$ by convexity of the positive part. Since one is the maximum concurrence of a spin-half pair, this lower-bounds the fraction of sampled weight on entangled pairs. All of those pairs are separable at the warm reference. With equal weights it is a fraction of bonds. The positions of the affected pairs at different temperatures need not agree.

| Approximate K | Tabulated magnitude | Listed error | Sampling weight entangled at this row and separable at the last | Allow 10% relative gain drift |
|---:|---:|---:|---:|---:|
| 0.293 | 0.73256 | 0.00748 | ≥ 35.20% | ≥ 26.68% |
| 0.985 | 0.75000 | 0.00997 | ≥ 36.67% | ≥ 28.01% |
| 1.439 | 0.68272 | 0.01495 | ≥ 27.50% | ≥ 19.75% |
| 1.994 | 0.57558 | 0.00997 | ≥ 15.97% | ≥ 9.37% |
| 2.988 | 0.44975 | 0.01121 | ≥ 0.73% | open |
| 3.989 | 0.32766 | 0.02118 | open | open |
| 7.006 | 0.21304 | 0.01370 | reference | reference |

The last column permits each earlier gain to be between $0.9s$ and $1.1s$ independently. In a separate perturbation with common gain, adding an arbitrary defect of diameter 0.05 meV per selected warm pair leaves a first-to-last floor of 16.43%. For [contacts to spin halves](pair-heat.md#2-more-structure-in-the-contacts), requiring the sum of largest singular values of their real $3\times3$ exchange matrices to be at most 0.162 meV per endpoint with no defect raises the common-gain floor to 40.37% by the signed response estimate. None of these variants assumes the full low-temperature chain model.

**Nonempty hypotheses.** At $s=0.8$ take independent warm dimers with $J=0.442$ meV and $k_B=0.0861733$ meV/K at the central temperature. They give $g_6\approx0.15940008$ and $g_6/s$ is inside the final band. On each earlier row take independent rotation-invariant pairs with $p_i=1/4+0.8 y_i$. These examples describe a kinematically allowed family under the stated assumptions. They do not claim an equilibrium path for a single unchanged Hamiltonian. With no anchor or reference assumption at all, $s=1/4$ makes the entire series compatible with products of separable rotation-invariant pair states.

### Running the transfer on other data

In `qr-series/1` provide intervals in the normalized units, before applying the gain. The last point in the example is reference index 6. All other temperature windows must lie strictly below the reference. For a relative allowance $a$ every nonreference gain lies in $s[1-a,1+a]$. Divide the warm magnitude interval by the reported warm band and impose $s\le(3/4)/[(1-a)l_i]$ for every earlier row. Empty intersections return `inconsistent` with no row conclusions. Passing this screen is necessary, generally insufficient. Each reference model field has the [pair contract's meaning](pair-heat.md#replay-and-numerical-limits). If the reference concurrence upper bound is positive, the code still reports a bound on mean decrease but makes no claim of a switch to separability.

## 3. A stronger hypothesis fails a consistency check

Now separately assume the full [array models](bridges.md#three-explicit-interaction-hypotheses) with the given strong, weak and signed residual exchange intervals at the cold and warm points. Use an equal-weight mean over **all** strong dimers of the array, equilibrium, zero field and the same sample transfer to the reported numbers. The first temperature is below 0.35 K including its allowance. Keep only the two endpoint bands for this test. Even allowing the couplings to vary inside each box between endpoints cannot repair the following contradictions.

| Profile | Cold $g_0$ floor | Warm $g_6$ ceiling | Cold $s$ must be at least | Warm $s$ at most | Minimum cold/warm gain ratio | Listed-error multiplier necessary for overlap |
|---|---:|---:|---:|---:|---:|---:|
| dispersion | 0.6778484 | 0.1654286 | 0.90681 | 0.89117 | 1.01755 | 2.20621 |
| narrow | 0.6991974 | 0.1632375 | 0.93537 | 0.87937 | 1.06368 | 2.71943 |
| aggregate | 0.7144213 | 0.1690492 | 0.95573 | 0.91068 | 1.04948 | 2.56568 |

For cold floor $L$ and warm ceiling $U$ the intervals require $s_c\ge L/h_0$ and $s_w\le U/l_6$. The minimum scale ratio in the table is a lower bound on $L l_6/(U h_0)$. For one gain, an error multiplier $m$ requires
$$
 m\ge\frac{L y_6-U y_0}{L e_6+U e_0}.
$$
The displayed thresholds are necessary conditions only. A digitization shift, a background bias, a different model, broader errors or changing normalization could all matter. This does not isolate a problem with an experiment. It shows why the stronger assumptions cannot be used to promote the conditional change in section 2.

### The cold floor by a tiling of four dimers

Write $T_i=I-P_i$ and $q$ for the mean triplet probability. Relative to the energy of independent strong singlets the strong terms are $\sum J_i T_i$. Use the [eight-dimer trial](bridges.md#cold-comparison-i-a-state-below-the-independent-singlets) to upper bound the free energy relative to that reference by $-2D$ per dimer. The positive $D$ in that calculation is given **per spin**.

Apply the [signed star inequality](bridges.md#cold-comparison-ii-an-exact-signed-star-inequality) to just the residual links. When present they consume $j_\perp=j_0-2(0.615)k_1-0.190$ of the lower strong exchange penalty on each dimer and cost at most $v_\perp$ per dimer. If absent both charges are zero. This uses the second residual debit already proved in each profile. Assign a further $j$ per triplet to a chain bound, leaving $\gamma=j_0-j_\perp-j>0$.

| Profile | $j$ | Block cost $v$ per dimer | $v_\perp$ | $\gamma$ |
|---|---:|---:|---:|---:|
| dispersion | 0.20 | 0.009403 | 0.001540 | 0.12284 |
| narrow | 0.19 | 0.006006 | 0.000626 | 0.10455 |
| aggregate | 0.29 | 0.008589 | 0 | 0.163 |

All entries are meV. For each of four shifts tile the periodic chains with disjoint open four-dimer blocks. Multiply the internal weak bonds by $4/3$. Every weak bond occurs in three of the four tilings and the strong terms occur in all four. Thus the mean of the four block Hamiltonians is the desired chain Hamiltonian. For each tiling entropy subadditivity bounds the total energy minus temperature times entropy from below by the sum of block free energies.

Each block has its lowest allowed free energy at the largest temperature (monotonicity by the variational principle) and largest weak exchanges. To check the latter, rotate alternate sites by $\pi$ about $z$. In the spin basis the transformed Hamiltonian has nonpositive off-diagonals, so its exponential with negative real time parameter is entrywise nonnegative by a scalar shift and the power series. A neighboring transverse spin product changes sign under this rotation and has nonnegative entries before the sign. The original transverse mean is therefore nonpositive. Rotation invariance makes the full dot mean three times that mean. The derivative of the block free energy in that coupling is the dot mean, which proves the monotonicity even when other weak bonds differ.

At the worst values the local Hamiltonian is
$$
 H_4=j\sum_{i=1}^4 T_i+k\sum_{i=1}^3\mathbf S_{B_i}\cdot\mathbf S_{A_{i+1}},\qquad k=4k_1/3.
$$
The [trace checker](../tools/heat_bounds.py) proves $-\theta\log\operatorname{tr} e^{-H_4/\theta}\ge-4v$ at $\theta=0.35\times0.086174$ meV. Combining all terms gives
$$
 -v-v_\perp+\gamma q\le -2D,\qquad
 g_0=3/4-q\ge 3/4-\frac{v+v_\perp-2D}{\gamma}.
$$
These bounds are uniform on the chain lengths and couplings in the stated array class. They pass to limits of uniform dimer averages.

### How to verify the trace without trusting an eigensolver

Set $c=4j+3k/4$. The matrix $M=cI-H_4$ is a sum of positive multiples of singlet projectors, bounded by $(4j+3k)I$. Use a common denominator and magnetization sectors of dimensions at most 70. Spin reversal matches opposite sectors. The first trace is $2^6(4j+3k)$ and the zeroth is 256. Successive Frobenius products of integer powers give all higher moments. For $z=(4j+3k)/\theta$ add the tail bound
$$
 256\,\frac{z^{181}}{181!}\frac{1}{1-z/182}
$$
to the degree-180 series for $\operatorname{tr}\exp(M/\theta)$. The result is below the positive degree-180 partial sum for $\exp[(c+4v)/\theta]$ in each case. The relative gap exceeds 0.00014. The test contains no floating diagonalization tolerance.

### The warm ceiling

Use [equation (4)](pair-heat.md#3-a-signed-second-order-estimate-for-a-warm-reference) with $L_{\rm contact}=k_1+r$. The actual arrays obey these exchange budgets per endpoint. In the dispersion case the isolated probability is at most 0.411481717655, the positive second-order term at most 0.002466777401, and the remaining orders cost at most 0.001480086155. Subtract $1/4$ to convert the upper probability to a magnitude. The code uses the unrounded rational enclosures throughout.

## What to measure next

Keep the same specimen and align the two endpoint reductions on a single absolute scale, with paired vanadium, phonon and background runs, absorption corrections and the relative monitor history. Preserve the common normalization factor and the covariance of the fitted strong-bond amplitudes. Publish the unsaturated estimates too. The smallest ratio gap above is 1.755%. A test of the dispersion scenario needs a combined envelope narrower than that discrepancy after all other budgets are included. Recheck the interaction hypothesis independently before using it as a reference. A direct experiment would separately constrain the full warm pair state or its departure from a rotation-invariant state.

## Replay

```sh
python3 -S -m tools.fetch_archive --only copper
python3 -S -m tools.fetch_archive --only notebook
python3 -S -m quantum_ruler analyze examples/series.json
python3 -S -m quantum_ruler verify examples/series.json reports/series.json
python3 -m tools.verify bridges
python3 -m tools.verify heat
python3 -m unittest tests.test_copper_series -v
```

The optional notebook command checks both the full-file and code-cell hashes in [the data ledger](../quantum_ruler/data/heat.json). It parses text only. The numbers in the example can be checked without that download. The full [atlas report](../reports/atlas.json) includes all three profiles and both error multipliers. No upstream program is run.
