# Two tables leave a whole interval of possible gaps

[Statement in Lean](certificates/CQC/SignalFiber.lean) · [Rank-two theorem](certificates/CQC/SignalPair.lean) · [Sign comparison](certificates/CQC/SignalMixed.lean) · [Reproduce the proof](#reproduction)

[Illustrated paper](../paper/verification.pdf) · [Contour plot and exact values](../checks/preparation/README.md) · [Source with checks](../paper/arxiv/verification.tar.gz). The interval and sign comparisons are formalized here. The two-thirds bound in Section 6 has a separate analytic proof.

Suppose Alice and Bob know every cell in both probability tables. Can they recover their quantum mutual information? Even in the following two-signal experiment the answer is no. Two rank-two states give exactly

$$
 P_Q=\frac1{240}\begin{pmatrix}124&19&19\\36&21&21\end{pmatrix},
 \qquad
 P_R=\frac1{150}\begin{pmatrix}42&18&18\\58&7&7\end{pmatrix}.
$$

Both tables are informative. Let $\Delta$ be the difference between the two quantum mutual informations. Since the tables agree cell by cell, the two gaps differ by exactly the same amount. The [rank-two theorem](certificates/CQC/SignalPair.lean) gives the strict bounds in bits

$$
0.279225257 < \Delta < 0.279225258.
$$

The theorem checks the bases, positivity, unit trace, both ranks and the two full measurement tables in the same statement. More generally, Lean identifies every possible gap for compatible data in this model. Both signals may be mixed. There is no finite cover hypothesis.

## What the preparation allows

With probability $p$ prepare a qubit signal $A_+$ and give Bob the qutrit vector $|0\rangle$. Otherwise prepare $A_-$ and give Bob $f_0=(|0\rangle+|1\rangle+|2\rangle)/\sqrt{3}$. The resulting state is

$$
 \rho=p A_+\otimes |0\rangle\langle0|+(1-p)A_-\otimes |f_0\rangle\langle f_0|.
$$

Both parties use the standard bases in $Q$. In $R$ they use the Hadamard and Fourier bases. Write the Bloch vectors of the two qubit signals as $(x_j,y_j,z_j)$ for $j=+,-$. In the Lean files the visible coordinates are $(a,b)=(x_+,z_+)$ and $(c,d)=(x_-,z_-)$.

For $0<p<1$ the tables fix $p$ and all four visible coordinates. Bob's first outcome in $Q$ has probability $p+(1-p)/3$. His two other outcomes select the minus signal. In $R$ those two outcomes select the plus signal. This recovers one visible coordinate per signal. Alice's two marginal distributions give the others.

Only $y_+$ and $y_-$ can vary. Their ranges are $[-u,u]$ and $[-v,v]$, where $u^2=1-a^2-b^2$ and $v^2=1-c^2-d^2$ with $u,v\ge0$. The rectangle includes its edges. It can reduce to a segment or a single point. For the displayed example take $p=1/2$, $(a,b)=(0.44,0.75)$ and $(c,d)=(-0.36,-0.05)$.

## What the proof says

The gap $G$ is the quantum mutual information minus the sum of the two measured mutual informations, in bits. For fixed tables their measured sum stays constant. The set of attainable gaps in this preparation is exactly

$$
 [G(0,0),G(u,-v)].
$$

The midpoint minimizes the gap by convexity and complex conjugation. Convexity puts a maximum at a corner. Reversing one sign orders the two possible corner values. Continuity fills the interval. The same sign comparison works for mixed signals anywhere in the rectangle. For $0\le y\le u$ and $0\le z\le v$,

$$
 G(y,-z)-G(y,z)\ge\frac{4}{3\ln 2}p(1-p)yz.
$$

This uniform coefficient is best possible. For pure signals the best coefficient at a fixed weight $p$ is obtained by multiplying the uniform coefficient by $\operatorname{arctanh}(s)/s$ with $s=|2p-1|$, taking the value one at $s=0$.

| How to read the formal result | Declaration in `CQC.TwoSignals` |
|---|---|
| Verify the bases and both Born tables | [`unbiased_pair` and `tables`](certificates/CQC/SignalTables.lean) |
| Recover the mixing weight and four measured coordinates | [`recover_parameters`](certificates/CQC/SignalResult.lean) |
| Identify compatible preparations, prove positivity and trace one, and characterize the range | [`possible_states` and `gap_range`](certificates/CQC/SignalFiber.lean) |
| Compare mixed states, including singular cases, and prove uniform optimality | [`mixed_signs` and `mixed_best`](certificates/CQC/SignalMixed.lean) |
| Determine the best constant at each fixed weight for the pure corners | [`sharp_at_weight`](certificates/CQC/SignalWeight.lean) |
| Verify the example and a strict gap difference | [`Example.data`, `Example.informative` and `Example.distinct`](certificates/CQC/SignalExample.lean) |
| Enclose four binary entropies using rational bounds on the logarithm | [`Interval.comparison`](certificates/CQC/SignalNumbers.lean) |
| Check the information difference in bits | [`Example.quantum_interval` and `Example.gap_interval`](certificates/CQC/SignalPrecision.lean) |
| Prove rank two for arbitrary pure corners and interior mixing weights | [`corner_rank`](certificates/CQC/SignalRanks.lean) |
| Put the two states, both ranks, both tables and the strict interval together | [`Example.pair`](certificates/CQC/SignalPair.lean) |

### Why the rank is exactly two

Each conditional signal at a corner is pure. The two product vectors are independent because the qutrit labels are. The proof also works directly with the eigenvalues. Write $s=(2p-1)^2+4p(1-p)q$ for the squared overlap $q$ of the product vectors. Since $0<p<1$ and $q<1$, one has $s<1$. Each nonzero eigenvalue $\lambda$ satisfies $\lambda-\lambda^2=(1-s)/4$. The trace minus the trace of the square is $(1-s)/2$. Summing therefore counts exactly two nonzero eigenvalues, even if they are equal.

The [set of compatible states](certificates/CQC/SignalFiber.lean) explicitly requires a two-signal preparation with these labels. Arbitrary density operators can have the very same two tables. See the [unrestricted question and its formal status](Table.md) separately.

## Reproduction

From this Lean directory, use the pinned Lean 4.19.0 and Mathlib versions. The commands use a fresh output directory on a filesystem that supports symbolic links.

~~~sh
lake build CQC.HiddenClosed CQC.HiddenSupport CQC.CoverMatrixPinch \
  CQC.CoverConditional CQC.FiberRank CQC.PlaneLaw CQC.FiberContinuity \
  CQC.ExplicitBits CQC.CoverGibbs CQC.EdgeLog CQC.PlaneCost \
  Mathlib.LinearAlgebra.Matrix.SchurComplement \
  Mathlib.Analysis.Convex.Function Mathlib.Topology.Order.IntermediateValue \
  Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
out=$(mktemp -d)
lake env python3 -IB certificates/preparation_replay.py "$out/run" --recheck
~~~

The [driver](certificates/preparation_replay.py) builds the two existing basis modules [TiltedRecord](certificates/CQC/TiltedRecord.lean) and [TiltedBases](certificates/CQC/TiltedBases.lean), then the 28 modules for this proof. It compares each printed dependency list with the [149 saved reports](certificates/preparation-axioms.txt) and checks them together through [a joint import](certificates/PreparationAudit.lean). They use only `propext`, `Classical.choice` and `Quot.sound`.

The [kernel replay](certificates/RecheckModules.lean) first checks the joint development against its imports. It skips compiler-generated unsafe or partial declarations in the older basis modules. The second pass checks the 28 new modules with **zero excluded declarations**. In the recorded run it replayed 324 declarations and matched one identical repeated declaration. The replay rejects new axioms, admissions and shortcuts using native evaluation. The trusted imports include the preceding matrix and entropy theory.

Nazeeh Abdul-Hadi selected the problem and directed the research. OpenAI Codex developed the proof, formalization, checks and exposition. The basis proof comes from the coordinated work on the [rank-two record](Band.md).
