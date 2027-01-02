# Research assessment and handoff

**The original DIMPY question remains open for the specimen.** Two selected peak constraints have an explicit independent-leg explanation. The full channel-resolved experiment contains more information. No proof here establishes that all of it can or cannot be matched. The instrument and the restricted theorems are ready for scrutiny. A claim of an experimentally discovered 193-rung group or a measured 100,000-spin interval would be wrong.

## What survived the reassessment

| Result | Evidence and scope | What it does not establish |
|---|---|---|
| [DIMPY endpoint completion](limits.md) | An explicit rotation-invariant, leg-separable thermal state matches the restricted summary. Independent spin diagonalization checks the spectral weights. | Agreement with all scans, momenta or thermodynamic data |
| [BPCB field comparison](plateau.md) | An operator inequality, a Gibbs comparison and one reported plateau. At 6.4 T, the response need only fall below 16.02% for the specified common-exchange model and 0.5 K allowance. | A hard experimental cap, a confidence level or the identity of a particular entangled pair |
| [Two magnetic fields](plateau.md#two-fields) | A critical-field ratio or two finite readings can eliminate both exchange estimates for a uniform ladder. Independent chains with second neighbors can match the entire bulk equation of state. | A measurement of the claimed fraction in BPCB or a way to determine the interaction geometry from magnetometry |
| [Two spectral shapes](plateau.md#two-spectral-shapes-for-dimpy) | A sufficient criterion independent of the gains between channels. A four-spin thermal control passes with separable cross-leg pairs. | That the archived DIMPY measurements meet the criterion |
| [Reduced intervals](interval.md) | A proof for arbitrary stationary spin-half chains from two means. On a gapped Ising family the longest length forced by those means has matching asymptotic upper and lower orders. | The exact leading constant, the thermal crossover length or a direct bound on a crystal from heat capacity |
| [193 complete rungs](geometry.md) and [pair range](pairs.md) | Energy and reflection arguments under a specified uniform ladder fit. Large factors in every ensemble coexist with only nearest-neighbor pair entanglement. | Genuine entanglement of a particular reduced rectangle |
| [Copper nitrate scan](scan.md) | A 68-point archived reduction. After allowing one arbitrary row, the tested gain change from 0.8894 to 0.8898 switches the conclusion from a dimer completion to a four-spin requirement. | Which side of the threshold the actual absolute calibration occupies |

## What was tried and why it stopped

The [single-mode fit](https://arxiv.org/abs/1105.4832) omits continuum weight. Treating it as the entire first moment creates a [consistency problem](pole.md). The [separated channels](https://arxiv.org/abs/1306.1671) do not bound the residual artifact or unseen elastic response in our weighted windows. The [pulsed-field alternative](sweep.md) needs an integrated pickup signal and thermal information. Catalog entries do not supply those data. The [counterexamples](limits.md) show how even complete linear spectra can fail to identify a partition in sufficiently general interaction classes.

Moving from spectroscopy to a low-field variational comparison eliminates the unknown rung exchange. It works particularly well for the strong-rung material BPCB. In the strong-leg material DIMPY the cost of perturbing the legs is too large for the low plateau to settle the issue. Repeating the calculation on finer grids would leave that distinction intact.

## Where the work sits

* [Magnetic susceptibility witnesses](https://doi.org/10.1088/1367-2630/7/1/258), [spectral first moments](https://doi.org/10.1103/PhysRevB.10.128) and [Fisher information from dynamical response](https://arxiv.org/abs/1509.01739) are established tools. [Neutron spectroscopy practice](https://arxiv.org/abs/2409.15249) and [spatial quantum correlations](https://arxiv.org/abs/2306.11723) motivate the measurement conventions. The new questions here are how to retain unknown rung energy in a comparison and how to test a particular leg split using independently normalized spectra.
* [Quantum Ising microscopy](https://arxiv.org/abs/2412.12533) studies small reduced density matrices and global entanglement. The interval theorem asks about a specified, potentially long reduction of an unknown state consistent with two data. [Finite bond dimension](https://arxiv.org/abs/2602.13386) and [bounded blocks in thermal chains](https://arxiv.org/abs/2609.35973) concern distinct decompositions. Our Gaussian upper bound permits one separated spin per term and leaves the other spins unrestricted. It gives no circuit-depth bound.
* Source code, exact inequalities and alternative derivations make the results testable. Test counts, more materials, model fits and numerical agreement alone are not evidence of a new physical phenomenon. The preprints are AI-assisted. Priority and external peer review remain open.

## What would change the verdict

1. **DIMPY.** Recover the same-temperature parity-resolved counts with a full momentum period, resolution, masks, sample environment, measured backgrounds and an elastic upper bound. Test either the [matched contrast](experiments.md) or [two shapes](plateau.md#two-spectral-shapes-for-dimpy). For the latter the design at 0.10 K needs the full even low / retained ratio below 0.04341 when the odd ratio is at most 0.01 and the two exchange-related budgets hold. The existing 1.5 K conditions are insufficient for those particular targets.
2. **BPCB.** Validate a single calibrated equilibrium upper bound at or just above 6.4 T, and a total width for the terms omitted after bounding the leg matrices. Repeat with both rung assumptions. For the [two-field alternative](plateau.md#two-fields), independently constrain the interaction geometry, measure both responses on one axis and justify the much smaller 0.04 K residual allowance or derive a comparison that includes the measured anisotropy explicitly. The field test is still meaningful when the sign and magnitude of the common exchange are unknown.
3. **Long intervals.** Obtain joint static spin bounds or validate the binary probe calibration. A theoretical improvement would be a closer upper bound on genuine interval length for the actual Gibbs state, or a measurement that outperforms the proven two-mean information limit.

[Run the checks](reproduce.md) · [Audit the sources](evidence.md) · [Inspect the failed controls](checks.md)
