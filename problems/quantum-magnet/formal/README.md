# What Lean checks

The ten source files contain isolated arguments used in the papers. In particular, the finite dephasing bound takes the half-mass constraint on conditional scores as an input. Its physical justification is the entanglement-breaking property of a complete measurement. Lean does not supply that justification here.

| Module | Checked steps | Recorded axiom output |
| --- | --- | --- |
| [Screening](Screening.lean) | Chain homotopy, annihilator logic, orientation and complement steps, an injectivity argument and a scalar entropy estimate | [Output](../runs/lean.txt) |
| [Extensions](Extensions.lean) | Plane cancellation, polynomial identities for the reduced cooling dynamics and sector calculations | [Output](../runs/lean-extensions.txt) |
| [Selector](Selector.lean) | Sums over cosets, a repeated shift, the quarter-period relation and incompatibility | [Output](../runs/lean-selector.txt) |
| [Memory](Memory.lean) | Rotation, steering, affinity, iteration and recovery inequalities, plus the count for projection of the seam | [Output](../runs/lean-memory.txt) |
| [Dephasing](Dephasing.lean) | Why selecting the larger probability of each complementary pair is optimal under a global score budget, and the four-spin polynomial | [Output](../runs/lean-dephasing.txt) |
| [Patterns](Patterns.lean) | Variational field choice, block estimates, contrast, disturbance through a finite quadratic form and an event bound conditional on the thermal estimates | [Output](../runs/lean-patterns.txt) |
| [Address](Address.lean) | Current-address score, posterior collision bound, finite recovery bracket, parity expansion and cancellation of even levels in odd-sized majority | [Output](../runs/lean-address.txt) |
| [Activation](Activation.lean) | Weighted row costs, equality and sharpness tests for the finite four-spin bound | [Output](../runs/lean-activation.txt) |
| [Participation](Participation.lean) | Ordering a kernel word with at most two defects, the degree thresholds and the abstract subspace identity for the commuting basis | [Output](../runs/lean-participation.txt) |
| [Traps](Traps.lean) | The decrease of weighted exterior energy, isolation of a trap and equality of the accepted move lists on two inputs through any finite sweep schedule | [Output](../runs/lean-traps.txt) |

The reports cover 137 declarations, including two private helpers in Patterns. Address assumes the inner-product identities of the Pauli signals and moment constraints on a recovery effect. The physical realization, closed majority coefficients, optimal collective decoder for a uniform address and limiting law are proved in the [manuscript](../paper/sideinfo.pdf).

In [the six-check paper](../paper/incidence.pdf), Participation checks the finite ordering argument for columns of weight at most two and the subspace calculation under its explicit hypotheses. The entropy estimate, channel comparison, converse construction and perturbative bounds remain mathematical arguments on paper.

In the same paper, Traps assumes the incidence and weight conditions on each move, and the small initial bound on the weighted exterior. It does not formalize the geometric construction of the bend, the lattice sum giving that bound, or the Poisson and channel estimates.

## Recheck

Start in this directory with Elan and Lake available. The [toolchain](lean-toolchain) pins Lean 4.19.0 and the [Lake file](lakefile.toml) requests the matching Mathlib release. Fetching dependencies and the binary cache needs network access on a fresh machine.

```sh
lake update
lake exe cache get
for module in Screening Extensions Selector Memory Dephasing Patterns Address Activation Participation Traps
do
  ./check -j 2 -DwarningAsError=true "$module.lean" || exit 1
done
```

The wrapper changes to this directory. By default it invokes `lake env lean`. For a prebuilt local Mathlib, set `LEAN_BIN` to the Lean executable and `LEAN_PATH` to the corresponding compiled dependencies. The recorded Mac run used the latter route. Each module asks Lean to print its axiom dependencies. The standard foundations that occur are propositional extensionality, classical choice and soundness of quotients.

The physical theorems, large parts of the operator estimates, hypotheses imported from other papers and the numerical outputs are outside this formalization. See the [verification record](../VERIFICATION.md) for the separation of evidence.
