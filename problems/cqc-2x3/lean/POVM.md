# How much information can a qubit measurement retain?

A measurement on a qubit has positive semidefinite effects $E_i$ summing to the identity. For a nonzero effect write $E_i=w_i(1+n_i\cdot \sigma)$ with $w_i=\operatorname{Tr}E_i/2$. Use $n_i=0$ for a zero effect. For each unit direction $v$, the number $\sum_i w_i(n_i\cdot v)^2$ measures the sensitivity of the readout in that direction at the maximally mixed state. Call the largest value $d$.

If a message $j$ with probability $p_j$ prepares a qubit state $\rho_j$, write $Y$ for the measurement outcome. The joint table has entries $p_j\operatorname{Tr}(\rho_j E_i)$. The following two bounds use the **best possible uniform coefficient at each $d$**.

$$
 I(J:Y)\le\frac{2d}{1+d}\left[S\left(\sum_jp_j\rho_j\right)-\sum_j p_j S(\rho_j)\right],
 \qquad D(E\rho\Vert E\tau)\le \frac{2d}{1+d}D(\rho\Vert\tau).
$$

All rates are in bits. Both alphabets can have any finite size. The statement includes complex matrices of any rank, zero effects and messages with zero probability. The finite relative entropy theorem assumes support inclusion. A singular reference then forces the same qubit state. The proof checks support of the output separately. For infinite input divergence the comparison is vacuous when $d>0$. At $d=0$ the output is constant.

## Read the proof

| Question | Lean 4 entry point |
|---|---|
| What is measured, and where are the eigenvalues? | [Reader.measured](CQC/OrbitReader.lean) gives the statement in terms of eigenvalues and both classical marginals. |
| How does the second moment control information? | [View.fisher_bound](CQC/OrbitFisher.lean) bounds the Fisher information. [Measurement.convex](CQC/OrbitBall.lean) integrates it on a closed ball. |
| Where are the matrix assumptions used? | [from_povm and born](CQC/OrbitEffects.lean) and [density_entropy](CQC/OrbitQubit.lean) verify both sides of the comparison. |
| How are zeros treated? | [classical entries](CQC/OrbitRates.lean), [reference support](CQC/OrbitSpectrum.lean) and [probability_support](CQC/OrbitRelative.lean) handle the boundary. |
| Does a largest second moment exist? | [least_parameter](CQC/OrbitMoment.lean) uses the least bound on every directional quadratic form. It lies in $[0,1]$. |
| Can the constant be lowered? | [Two diagonal effects and two messages](CQC/OrbitSharp.lean) refute each smaller nonnegative constant. [Both optimality theorems](CQC/OrbitOptimal.lean) are statements about least elements. |

At $d=1/2$ the coefficient is $2/3$. For instance, one of two orthogonal messages is rare. A measurement identifying that message with probability $2/3$ and never signaling it falsely retains a fraction of the information approaching $2/3$. A particular measurement can retain less. The proof uses the second moment alone.

## Replay

Use the [pinned project](lean-toolchain) with Lean 4.19.0, the matching mathlib and Python 3.10 or later. From this directory run the following commands. The compilation directory must be new.

```sh
lake exe cache get
lake build CQC.RigidPair CQC.HiddenRadial CQC.HiddenClosed CQC.PlaneLaw CQC.PlaneHessian CQC.CoverScores
out="$(mktemp -d)"
lake env python3 -IB certificates/measurement_replay.py "$out/proof"
```

The [replay](certificates/measurement_replay.py) builds all 29 modules with warnings as errors. It checks the names and foundations of all [141 declaration reports](certificates/measurement-axioms.txt). A second import reads the declarations together and proves that $1/2$ fails as the information coefficient at $d=1/2$.

```sh
lake env sh -c 'LEAN_PATH="$1/lib:$LEAN_PATH" lean -j1 -s131072 -DwarningAsError=true "$1/MeasurementAudit.lean"' sh "$out/proof" > "$out/reports"
cmp "$out/reports" certificates/measurement-axioms.txt
```

No generated qutrit certificate is used in this proof. The only dependencies reported are among `propext`, `Classical.choice` and `Quot.sound`. The statements in this directory do not yet formalize the classification of individual extremal measurements or the qutrit application of this contraction bound. The [unrestricted qubit–qutrit proof](../paper/cover.pdf) has a separate [Lean status](Table.md).
