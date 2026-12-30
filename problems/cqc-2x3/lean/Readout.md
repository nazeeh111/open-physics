# The most information in a biased qubit readout

Alice measures one of two perpendicular qubit axes and assigns the scores $+1,-1$. Call the smaller absolute mean $x$ and the larger $z$. The corresponding measurements are $X$ and $Z$. Write $I_X$ and $I_Z$ for the classical mutual informations with Bob's matching measurements, in bits.

A bias is observable before looking at Bob's results. Once we know the two biases, how much can Bob learn about Alice's $Z$ outcome?

## The sharp one-table bound

Put $H(t)=h_2((1+\sqrt t)/2)$, where $h_2$ is binary entropy in bits. The [fixed-mean bound](CQC/StripCapacity.lean) is

$$
 I_Z \le H(z^2)-H(1-x^2).
$$

To attain it, let Bob read an orthogonal label identifying which of two qubit states Alice received. Each has $X$ mean $x$. Give them $Z$ means $\pm r$, where $r=\sqrt{1-x^2}$. The probability of the positive sign is $(1+z/r)/2$. For example, $x=0.6$ and $z=0.7$ give $r=0.8$ and weights $15/16$ and $1/16$.

Now fix only the squared radius $s=x^2+z^2>0$. The largest possible value of $I_Z/[z^2(1-x^2)]$ is

$$
 K(s)=\max\left\{\frac{4[H(s/2)-H(1-s/2)]}{s(2-s)},\ \frac{H(s)}s\right\}.
$$

The first expression comes from equal biases, the second from one fair readout. At $s=1$ both vanish. At $s=0$ the ratio has no meaning and the largest unnormalized information is one bit.

| Result in Lean | Meaning |
|---|---|
| [Readout.capacity](CQC/StripCapacity.lean) | Conditioning on the qutrit gives qubit states in the closed Bloch ball. The bound includes zero outcome probabilities. |
| [Reciprocal](CQC/StripReciprocal.lean), [average](CQC/StripAverage.lean) and [integral](CQC/StripIntegral.lean) | Integrate a convex reciprocal to reduce the optimization to two endpoints. |
| [Readout.formula and measured_bound](CQC/StripMaximum.lean) | The displayed maximum bounds the actual measurement table for every complex qubit–qutrit state. Only Alice's bases have to be mutually unbiased here. |
| [Readout.optimal](CQC/StripAttain.lean) | The maximum is attained over finite laws of conditional Bloch vectors. Two labels suffice, even if one has zero probability. |
| [Readout.decreasing and cutoff](CQC/StripThreshold.lean) | $K$ is nonincreasing and $149/851\le K(0.851)\le 50/91$. See the [convexity](CQC/StripChord.lean), [logarithm bounds](CQC/StripEndpoints.lean) and [interpolation](CQC/StripEstimate.lean). |

These results use no rectangle tests. The [physical sharpness theorem](CQC/ChordMaximum.lean) also proves that the maximum is attained by an actual density matrix. You may fix all four bases in advance, with only Alice's pair required to be mutually unbiased. The proof constructs the [qubit projectors](CQC/ChordPoint.lean), [orthogonal labels on Bob](CQC/ChordLabel.lean) and [their mixture](CQC/ChordPair.lean). It checks positivity, trace, both means, the measured table and its information, including the case of a zero label weight. The classification of every maximizing density matrix, the strict switch between directions and the decimal root enclosures are outside this Lean development.

## What this adds to complementary correlations

Assume also that Bob's two qutrit bases are mutually unbiased. Let $G$ be quantum mutual information minus the sum of the two classical mutual informations. The [previous coefficient](Columns.md) was $2\cdot10^{-16}$. The improved bounds in bits are

$$
G\ \ge\ \frac{2\cdot10^{-14}}{K(0.851)} I_X I_Z
   \ \ge\ 3.64\cdot10^{-14} I_X I_Z,
\qquad
G\ \ge\ 10^{-10} I_X I_Z\quad(s<0.851).
$$

The first rounded coefficient improves by a factor of 182. These are lower bounds on the gap. Optimality concerns the one-table readout problem.

The [variance estimate](CQC/StripWeights.lean) keeps both weights when converting to bits. At high bias it suffices to keep the better of the two available orders. Both the [rounded estimate](CQC/StripSharper.lean) and the [exact estimate](CQC/StripExact.lean) on the supporting region are unconditional once the stated conditions on the means hold. The [geometric proof](certificates/CQC/StripGeometry.lean) checks that every remaining point in the middle region belongs to one of the comparison rectangles.

**The all-state applications are conditional in Lean.** [Support.exact_from_table](certificates/CQC/StripRelease.lean), [Support.improved_from_table and Support.inner_from_table](certificates/CQC/StripComplete.lean) use the same [finite hypothesis](Table.md) as the sign theorem. They take arbitrary complex positive semidefinite trace-one matrices, with the two local squared overlaps $1/2$ and $1/3$. The entropies are defined on the support. Independent [matrix](MatrixArchive.md) and [disk](DiskArchive.md) programs verified every entry. Those computations do not supply a kernel proof of the hypothesis.

## Running the verification

Use Lean 4.19.0, the pinned mathlib and Python 3.10 or later. Start in this directory. For just the sharp bound and its supporting-region application, build the ordinary imports and run the [driver](certificates/readout_replay.py).

~~~sh
lake build CQC.RigidProduct CQC.PlaneRegion CQC.PlaneCost CQC.ExplicitBits CQC.EdgeLog CQC.CoverMotion
out=$(mktemp -d)
lake env python3 -IB certificates/readout_replay.py "$out/basic"
~~~

For the all-rank implications, also build the [physical prerequisites](PhysicalReplay.md#reproduction) and the [ordinary prerequisites for the three-column estimate](Columns.md#reproduction). The longer run reconstructs the earlier inputs.

~~~sh
out=$(mktemp -d)
lake env python3 -IB certificates/readout_replay.py "$out/full" --regions
~~~

| Requested scope | Proof files in the replay | Expected reports | Files and reports added here |
|---|---:|---:|---:|
| Analytic | 17 | 78 | 17 and 78 |
| Including the all-state applications | 719 | 6,264 | 20 and 95 |

The option `--generate-only` prepares sources without invoking Lean. Verification was performed in stages. The twenty new files compiled with warnings as errors against the pinned imports. Separate imports for the [maximum and its application](certificates/ReadoutAudit.lean) and the [physical construction](certificates/ChordAudit.lean) check example uses of the theorems and reproduce the [95 dependency reports](certificates/readout-axioms.txt). They contain only standard Lean dependencies. A dependency report does not discharge a theorem's explicit assumptions.

Nazeeh Abdul-Hadi selected and directed the investigation. OpenAI Codex developed the arguments, proofs and verification code. These results build on the coordinated work on the [original inequality](Cover.md) and the [three-column estimate](Columns.md).
