# When both settings reveal information

Let $I_{X,2}$ and $I_{Z,2}$ be the classical mutual informations of the two measured tables in bits. Write $G_2$ for quantum mutual information minus their sum. Use qubit scores $+1,-1$ and call their means $x,z$. A mean of zero says that the two qubit outcomes are equally likely.

The three-column estimate gives a quantitative reason why both measured tables cannot be strongly correlated near equality. In the following table the entries in the middle column multiply $I_{X,2}I_{Z,2}$ to give a lower bound on $G_2$.

| Region | Coefficient in bits | Lean 4 proof |
|---|---:|---|
| Both qubit readouts fair | $4\cdot10^{-7}$ | [Support.fair_product](CQC/RigidResult.lean) |
| Each absolute mean at most $1/5$, boundary included | $10^{-10}$ | [Support.square_product](certificates/CQC/RigidClose.lean) |
| All means | $2\cdot10^{-16}$ | [Support.product_from_table](certificates/CQC/RigidClose.lean) assumes the original [finite check](Table.md) |

All three statements use complex density matrices and the two local pairs of mutually unbiased projective bases. The inequalities include every rank. Empty outcomes and zero eigenvalues make zero contribution. The first two rows have **no outstanding proof obligations**. The second uses the [ten small-square comparisons](SquareProof.md) already checked in Lean.

The third row is a conditional theorem in Lean. The [computer-assisted proof](../paper/cover.pdf) and independent integer verifiers cover all 1,753 entries. Lean proves all 77 fixed comparisons and both tests for [seven entries](SevenRegions.md). The 1,746 other entries still need kernel proofs. The product inequality now has the same remaining calculation as the original sign theorem. The previous additional hypothesis [CentralEstimate](certificates/CQC/RigidCenter.lean) is [proved here](certificates/CQC/RigidClose.lean).

**Improved bounds.** The later [sharp readout result](Readout.md) raises the global coefficient to $3.64\cdot10^{-14}$ and gives $10^{-10}$ throughout $x^2+z^2<0.851$. The two Lean implications use the same finite hypothesis. The unconditional small-square proof above remains the input for the new argument.

## The mechanism

Write $a^2,b^2$ for the variances of Alice's conditional means given Bob's result in the two settings. For example, $a^2$ is the average squared change in the predicted score for $X$ after observing the qutrit outcome. Define $g=(\ln 2)G_2$ and $r=z^2a^2+x^2b^2$.

On the closed square, [Columns.closed](CQC/RigidLaw.lean) proves

$$
a^2 b^2 \le 1200^2 (g+r).
$$

When both readouts are fair, $r=0$. The rest of the square uses $g\ge r/4000$. The arguments have four steps.

1. **Choose a column.** With a real diagonal matrix $U$, compare two distinct diagonal values. At least one is separated from the third value by half the distance between the pair. The commutator $UT-TU$ controls the off-diagonal entries in that column of $T$. A second estimate with $UV+VU$ handles the case of nearly opposite values. See [pair](CQC/RigidPair.lean), [rows](CQC/RigidRows.lean), [control](CQC/RigidControl.lean), [variance](CQC/RigidVariance.lean) and [matrix](CQC/RigidMatrix.lean).
2. **Control the two errors.** Set $T=\sqrt{\rho_B}$. Apply two variational tests with a common matrix. A trace identity bounds the error from changing parentheses in a Jordan product, the symmetric product $(UV+VU)/2$. See [norms](CQC/RigidNorm.lean), [associator](CQC/RigidAssociator.lean), [tests](CQC/RigidTesting.lean), [scales](CQC/RigidScales.lean), [test choice](CQC/RigidSelected.lean), [weights](CQC/RigidWeighted.lean) and [product](CQC/RigidJordan.lean).
3. **Use the qutrit bases.** The second centered score matrix $V$ has a constant diagonal in the first basis. The diagonal of $V^2$ is constant too. In dimension three this forces all three off-diagonal moduli to agree. See [spread](CQC/RigidSpread.lean), [frames](CQC/RigidFrames.lean), [shape](CQC/RigidShape.lean), [transport](CQC/RigidTransport.lean) and [common modulus](CQC/RigidModulus.lean).
4. **Return to the state.** Mix in a vanishing amount of the maximally mixed state. The approximation stays in the closed square. The variance contributed by any disappearing column tends to zero. See [information](CQC/RigidBits.lean), [all ranks](CQC/RigidLaw.lean), [fair means](CQC/RigidResult.lean) and [the whole square](certificates/CQC/RigidClose.lean).

The sharp commuting constants $\sqrt6$ and $2$ and the perturbation estimate with leading coefficient $2$ are separate mathematical results in Section 3 of *A three-column estimate for complementary quantum correlations*. They are outside this Lean proof. The [distance estimate](Rigidity.md) also has additional geometric steps.

## Reproduction

Start in this directory with the pinned Lean 4.19.0 toolchain and mathlib. Use Python 3.10 or newer. The ordinary replay proves the result for two fair means and the variance bound on the square.

~~~sh
lake build CQC.SmallSlopeBox CQC.SmallCost CQC.SmallScoreSize CQC.SmallGamma
lake build CQC.FairBudget CQC.CoverProduct CQC.CoverBasis
lake build CQC.CentralMatrix CQC.CoverThree CQC.ExplicitBits CQC.SmallJordan CQC.SmallLabel
out=$(mktemp -d)
lake env python3 -IB certificates/columns_replay.py "$out/basic"
~~~

For the all-rank product estimate on the square and the reduction for arbitrary means, also build the [regional prerequisites](PhysicalReplay.md#reproduction). Then run the longer replay in a fresh directory.

~~~sh
out=$(mktemp -d)
lake env python3 -IB certificates/columns_replay.py "$out/regions" --regions
~~~

| Replay | Modules including prerequisites | Expected declaration reports | New modules and reports |
|---|---:|---:|---:|
| Ordinary | 29 | 151 | 20 and 104 |
| With regions | 699 | 6,169 | 21 and 109 |

The [driver](certificates/columns_replay.py) accepts `--generate-only` to assemble the inputs without compiling. We verified the development in stages. All 21 new modules compiled with warnings treated as errors against the pinned imports. A [separate import](certificates/ColumnsAudit.lean) reproduced the [109 reports](certificates/columns-axioms.txt) exactly. The reports use only standard Lean dependencies. A dependency check alone cannot tell whether the statement assumes the finite table. The last two theorems of [RigidClose](certificates/CQC/RigidClose.lean) show the difference explicitly.

Nazeeh Abdul-Hadi directed the project. OpenAI Codex developed the proof and formalization, building on the coordinated work on the [original inequality](Cover.md) and [near equality](Rigidity.md).
