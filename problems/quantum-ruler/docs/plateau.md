# What can magnetization tell us about the rungs?

[Read the paper](plateau.pdf) · [LaTeX](../paper/plateau.tex) · [Try the field test](https://nazeeh111.github.io/quantum-ruler/#plateau) · [Try the neutron test](https://nazeeh111.github.io/quantum-ruler/#shapes)

A magnetometer cannot see a bond label. Permute a collection of independent antiferromagnetic dimers from the rungs to the legs of a ladder. The magnetization at every field and temperature is unchanged. The second preparation separates the legs completely.

There is a way around this ambiguity if the **strength of the interactions along the legs is bounded**. A small equilibrium magnetization at one field can then force singlet character on the rungs. The strength and even the sign of the common rung exchange may be unknown.

## Two fields

A second field can replace both numerical exchange estimates if we know the interaction pattern. Assume two identical Heisenberg chains of spin halves linked by uniform rungs. Both exchanges are antiferromagnetic or zero. Use a uniform field coupling and bulk equilibrium. [Section 5 of the revised preprint](plateau.pdf#page=6) gives two separate tests.

| Test | Input | What follows under the stated assumptions |
|---|---|---|
| Ideal plateau | Zero temperature, no other interactions, onset field at least 0.481 times the saturation field | The rung exchange exceeds twice the leg exchange. At least 68.86% of the rungs are entangled below onset. |
| Two finite readings | At least 6.4 T with at most 3% magnetization, then at most 14.1 T with at least 94%, both as fractions of saturation | At least 55.79% entangled rungs at the first reading. Relative entropy of entanglement across the legs decreases by at least 0.04360 bits per rung. |

For the second row both temperatures must be at most 0.12 K. Use a common field axis, a calibrated saturation scale, $g\ge2$, and an unchanged residual interaction whose full energy width is at most **0.04 K per rung**. The two states can have different temperatures. The comparison bounds their difference. It does not identify a transition field. Relative entropy of entanglement measures distinguishability from the closest state separable across the chosen split. The loss bound holds for every split separating all rungs, with no assumption of independent pairs.

**Check the data separately.** [Klanjšek et al., p. 2](https://arxiv.org/pdf/0804.2639#page=2) give 6.703 ± 0.008 and 13.888 ± 0.006 T at 40 mK, 9° from the $b$ axis. The ratio at the unfavorable ends is 0.4818626. Their corrected isolated-ladder estimates are 6.763 and 13.828 T. Neither gives a hard zero-temperature limit. The second row is a proposed sensitivity test motivated by the [100 mK magnetometer curve](https://arxiv.org/pdf/2002.10168#page=3) along $b$. The experiment does not establish both caps or the residual width. The [anisotropy analysis](https://arxiv.org/abs/1908.00724) makes the latter particularly important.

### Run the comparison

Use the [revised source tree](https://github.com/nazeeh111/quantum-ruler/tree/plateau-v2) with Python 3.10+ and NumPy. This research supplement postdates the 1.0.0 wheel and atlas.

```sh
python3 -m tools.two_fields
python3 -m tools.two_fields --ratio .48 --D .5
python3 -m tools.check_two_fields
```

The [first command](../tools/two_fields.py) proves each finite inequality with integer or rational arithmetic. Compare [the saved results](../reports/two-fields.json). The minimum positive gaps prove entire intervals of exchange ratios by linearity. The second run returns `open` for both tests. A failed sufficient test leaves the question undecided. The [last command](../tools/check_two_fields.py) independently reconstructs density matrices using floating-point arithmetic and checks the spin relabeling.

**Why the geometry matters.** Place dimers on consecutive sites within each physical chain. Join second neighbors on the same chain. Each chain now implements a half-length ladder. Reconnecting just four bonds turns the two shorter ladders into one long ladder. The cost per rung vanishes in the bulk, so the entire uniform free energy agrees even though the physical chains are independent. A spatial probe or independent evidence on the allowed bonds is essential.

## What the BPCB record supports

[Blosser, Facheris and Zheludev](https://arxiv.org/pdf/2002.10168#page=3) report a low-field plateau at 100 mK along the crystallographic $b$ direction. They describe points below 6.6 T as zero for a sensitivity calculation. Their scatter is under 0.5% of saturation. The subtracted flat cantilever background was under 1%. The authors obtained the scale by comparison with measurements at higher temperatures. [Nayak et al.](https://arxiv.org/pdf/1912.01576#page=7) discuss the normalization to saturation. Do not count these as independent datasets.

**What would be sufficient?** Under the common exchange assumptions below, a validated upper bound below **16.02% of saturation** at 6.4 T already proves some entangled rungs. At a chosen cap of **3%**, the lower bound on the fraction becomes **38.67%**. This conclusion concerns the measured equilibrium state and, separately, each lower nonnegative field at that same temperature. Different rungs can contribute at different fields. At zero field throughout 0 to 0.50 K, the more conservative entropy allowance still gives **21.50%**.

The paper gives a plateau description. We have no raw magnetization row at 6.4 T. That field is a test point inside the stated range. An equilibrium upper limit anywhere between 6.4 and 6.6 T on the same isotherm would suffice by monotonicity. The cap, spin temperature and energy allowances are hypotheses. The scatter does not bound a common offset. There is no confidence level or unconditional pair count here.

| Rung energy model | Extra width per rung | Sufficient response below | Minimum entangled fraction with a 3% cap |
|---|---:|---:|---:|
| Common exchange | 0 K | 21.48% | 53.23% |
| Common exchange | 0.5 K | 16.02% | 38.67% |
| Common exchange | 1 K | 10.56% | 22.49% |
| Common exchange | 1.5 K | 5.10% | 6.63% |
| Common exchange without a transverse floor | 0.5 K | 4.27% | 4.18% |
| Arbitrary joint label energy | 0.1 K | 5.81% | 9.71% |
| Arbitrary joint label energy | 0.5 K | 1.44% | Open |

## Why this works

Label each rung by its spin sector, singlet or triplet. Let $t$ be the mean probability of a triplet in the state of interest. The singlet probability of a separable pair is at most one half. Even assigning probability one to every entangled pair leaves at least the fraction $[1-2t]_+$ entangled. The brackets mean to keep a positive result and replace a negative result by zero.

Imagine a competing preparation in which every triplet points up. For arbitrary energies of the joint label pattern, keep the entire probability distribution of those patterns. If only the mean matters, a coherent superposition of moving triplets costs less leg energy. Both preparations preserve the unknown rung energy and gain a known amount from the applied field. Equilibrium limits that gain. This is a variational comparison, with no need to manipulate a rung in the laboratory.

The main input to the comparison is a lower bound on the original leg energy at a given $t$. The [proof](plateau.pdf) reduces arbitrary real leg matrices to five inequalities on a six-rung ring. A nonnegative matrix and a positive integer vector verify each inequality. An [independent check](../tools/check_plateau.py) uses exact elimination in a basis of 44 symmetry orbits. No assumption of a Gaussian state, conserved magnetization or identical pair density matrices is needed.

## Field input

Use [the field example](../examples/plateau.json) and [its certificate](../reports/plateau.json). Supply numbers as decimal strings. Magnetic energies are divided by Boltzmann's constant and given in kelvin.

* `geometry` must be `bulk-even`. The calculation takes the thermodynamic limit through even rings. Small isolated ladders are outside its scope.
* `reference_field_T` and `g_lower` give a lower Zeeman energy per polarized rung. The coupling is uniform and linear, with no field dependence of the zero-field Hamiltonian. `magnetization_upper` is a fraction of the spin saturation response. Bound all calibration, background, temperature and field errors jointly.
* Use `target` equal to `isotherm` and `target_temperature_upper_K` equal to null for the field interval. For `zero-field` supply the target temperature ceiling. The latter test uses the larger of the reference and target ceilings. In both cases the spins must be in equilibrium for the same interactions.
* `leg_norm_upper_K` bounds the largest singular value of every real three by three leg coupling matrix. `leg_transverse_lower_K` bounds from below the mean of the two transverse diagonal entries over all leg bonds. Zero drops this assumption. `other_width_upper_K` bounds the difference between the largest and smallest eigenvalues of all omitted terms combined, divided by the number of rungs. A norm bound on those terms may cost twice that norm.
* `rung_energy` equal to `uniform` assumes the same unknown isotropic rung exchange. `arbitrary-label-function` allows any real energy of the full pattern, including different exchanges on different rungs and interactions between their labels. Use zero for the transverse floor in this version.
* `total_width_strictly_below_K` is the **total** sufficient width at the chosen magnetization cap. `magnetization_strictly_below` holds the entered width fixed. Neither limit may be increased on the assumption that the other one stays valid. A negative ceiling means this sufficient test cannot work under the other settings.

The [neutron fit](https://arxiv.org/pdf/1806.10392#page=7) gives $g=2.16(3)$ and a leg exchange of $3.54(3)$ K. [The anisotropy study](https://arxiv.org/pdf/1908.00724#page=6) also permits a rotated exchange in case (d). Its parameters $J=3.55(1)$ and $D_{\rm DM}=1.44(2)$ K yield an operator norm for the coupling matrix of $J+D_{\rm DM}^2/(4J)$ and a minimum diagonal entry of at least $J-D_{\rm DM}^2/(4J)$. Taking the indicated ranges gives the ceilings and floors 3.72 and 3.38 K. The example also uses $g\ge2.13$, $\mu_B/k_B>0.67171$ K/T from [CODATA](https://physics.nist.gov/cuu/Constants/Table/allascii.txt) and $T\le0.12$ K. Other anisotropy fits and transfer between specimens require separate checks.

## Two spectral shapes for DIMPY

A different test can exclude a product mixture across the legs even if no cross-leg pair remains entangled. **The two neutron channels can have different unknown gains.** All the unmeasured intensity above either edge can be left free. This trades the missing high-energy budget for an upper bound on a weighted first moment from exchange physics. The [direct contrast test](experiments.md) has different requirements and works without that exchange hypothesis.

Use [the spectral design](../examples/shapes.json) and [its report](../reports/shapes.json). Both channels must see the same thermal state. Take the trace over three orthogonal spin directions divided by three. Use the [folded energy convention](spectroscopy.md), including elastic signal, with weight $w(q)=\max(0,-\cos q)$ over one full leg period. For each channel bound the **entire** mass below the true energy edge divided by the retained mass at or above that edge. This needs an in-channel calibration across energy and momentum. Include parity leakage, resolution, unobserved elastic weight and backgrounds. Check that the retained even mass is strictly positive.

| Channel | True edge | Proposed upper limit on low / retained |
|---|---:|---:|
| Even | 1.80 meV | 0.03 |
| Odd | 0.25 meV | 0.01 |

Take `periodic_rungs` equal to null for a bulk integral. Use the actual even circumference for a finite periodic system. Its discrete momentum average can make a decisive difference. The continuous integral would give a false exclusion for two independent two-site rings with doubled leg bonds.

Set $f(E)=\tanh(E/(2k_BT))$. Let $M_+$ be the weighted even moment with multiplier $E f(E)$. The symbol $L$ denotes minus one third of the mean leg spin dot product. Let $C$ be the average of $w(q)(1-\cos q)$. It is $1/4+1/\pi$ in the bulk. Require
$$
(1-\eta) M_+ \le 2J C L .
$$
The ideal zero-field isotropic leg exchange gives equality for $\eta=0$ even with arbitrary rung label energies. The input `relative_moment_allowance` is $\eta$. It must cover any defect in this relation. The variable `leg_exchange_upper_meV` bounds $J$. At 0.10 K, $J\le1.48$ meV and $\eta=0.02$, the design gives an even energy above 1.7126 meV, while a leg-separable state could reach at most 1.6907 meV. At 1.5 K the same allowances give an open result.

The [published separated channels](https://arxiv.org/pdf/1306.1671#page=4) have a residual artifact. The [100 mK fit](https://arxiv.org/pdf/1105.4832) describes a sharp mode. They do not supply those two low-energy limits at the same temperature. [A separable alternative](limits.md) still fits the restricted endpoint information. The real DIMPY test stays open.

## Reproduce

```sh
python3 -S -m quantum_ruler verify examples/plateau.json reports/plateau.json
python3 -S -m quantum_ruler verify examples/shapes.json reports/shapes.json
python3 -m tools.check_plateau
```

The last command needs NumPy. It also checks a physical control of two-rung plaquettes. At rung exchange 0.4 times the active leg exchange, the test excludes separation of the legs although every cross-leg two-spin reduction is separable. Dropping the rung exchange leaves independent legs and the test stays open. The thermal leakage bound uses the analytic excitation gap in the paper. Tiny values from floating-point diagonalization do not resolve the physical leakage.
