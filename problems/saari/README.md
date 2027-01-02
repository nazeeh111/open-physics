# Saari’s conjecture in three dimensions

**Can gravity change the shape of a system while keeping its overall spread exactly fixed?**

[Illustrated guide · 26 pages](paper/inertia.pdf) · [Affine relations](paper/affine.pdf) · [Four derivatives of shape](paper/shape.pdf) · [The 32nd derivative](paper/observation.pdf) · [Ordered masses](paper/hierarchy.pdf) · [Exact near misses](paper/contact.pdf) · [Four-body manuscript · 160 pages](paper/saari-four.pdf) · [Proof map](notes/geometry/README.md) · [Lean 4](lean/README.md) · [Reproduce the work](VERIFY.md)

[![Four unequal masses moving about their center of mass. The orange edge shortens by 12.07 percent while the change in scalar inertia rises to 1.122 times ten to the minus nine.](visualization/tetrahedron.gif)](visualization/README.md)

**A near miss.** The orange edge shrinks from 3.36474 to 2.95861. The first 19 derivatives of inertia vanish exactly at the start. Yet the twentieth derivative is positive, and inertia increases strictly throughout the motion shown. The graphs use separate scales. [Explore the orbit](visualization/README.md) · [Watch the film](visualization/four-bodies.mp4) · [Check the exact initial state](checks/jets/finite-jets.md)

## The four-body claim

> Let four point masses of arbitrary positive mass follow Newtonian gravity in three dimensions on a collision-free time interval of positive duration. If the scalar moment of inertia about their center of mass is constant, then in the barycentric inertial frame there is one constant vector $\Omega$ such that $\dot q_i=\Omega\times q_i$ for every body throughout the interval.

**Proposed proof for independent review.** The argument allows unequal masses, flattened configurations and arbitrary angular momentum. The [manuscript](paper/saari-four.pdf) combines algebraic geometry, local expansions and exact polynomial calculations. Lean verifies the mechanical reductions and several separate theorems. The algebraic argument between those reductions still requires mathematical review and has no complete Lean verification.

**Five or more bodies remain open here.** No counterexample is claimed. The near miss shows why a short sequence of derivatives or a very accurate numerical integration cannot decide the general question.

## When does an affine prediction fail?

[![A six-body orbit where a fixed relation breaks before the change appears in scalar inertia](visualization/six.gif)](notes/affine/six.md)

The open circle is the position of body 4 predicted from bodies 1, 2 and 3 using their initial affine relation. The prediction is exact through three derivatives. **It fails at order four, two orders before the spread changes.** The [interval calculation](notes/affine/six.md) follows the motion until the prediction misses by almost one length unit while scalar inertia changes by less than one percent.

For any fixed positive masses and a generic spatial configuration of **five or more** bodies, the [proposed proof](paper/affine.pdf) rules out constant inertia if all affine relations are preserved. From six bodies on it forces pure scaling without assuming constant inertia. A [separate linear test](notes/affine/rank.md) is verified in [Lean 4](lean/Saari/AffineTest.lean). The paper also studies [complex force cancellation](notes/affine/spatial-forces.md) when those relations can change.

[Explore the proof and its limits](notes/affine/README.md) · [Source, Lean and checks](paper/affine-source.zip) · [Replay the results](VERIFY.md#fixed-affine-relations-and-complex-forces)

## A single-instant test in Lean

For any $N\ge2$ and any positive masses in space, look at **every pair**. If all their squared distances have zero first, second, third and fourth time derivatives at one interior instant, the motion is a relative equilibrium throughout the interval. This [Lean theorem](lean/Saari/DistanceDerivatives.lean) does not assume constant inertia.

[![A moving triangle passes the first three distance tests. One side then shrinks by more than 28 percent as inertia rises by less than 0.22 percent.](visualization/three.gif)](notes/continuation/triangle.md)

**Three derivatives can miss a change.** In the example above, a plane starts to tilt while all three side lengths pass the first three tests. The first changes in the side lengths occur at order four. Inertia starts changing at order eight. The [verified trajectory](notes/continuation/triangle.md) gives a sharpness example for the theorem and rules out this orbit as a counterexample to Saari.

[Read the 25-page paper](paper/shape.pdf) · [Download the TeX, Lean and checks](paper/shape-source.zip) · [Replay the proof](VERIFY.md#four-derivatives-of-every-distance) · [Explore the example](visualization/README.md#three-bodies-and-a-tilting-plane)

**What remains for the scalar problem** is to control changes in the individual distances when their weighted sum of squares is constant. We give several mathematical arguments for review.

| Extra information | Consequence under constant scalar inertia |
| --- | --- |
| All the squared distances have zero first three derivatives at one time | [Rigid rotation](notes/continuation/shape-turns.md). Two derivatives suffice if the positions are coplanar at that instant. At zero angular momentum even one simultaneous zero derivative is impossible. |
| A nonrigid motion exists | Its [angular momentum deficit](notes/continuation/four-derivatives.md) bounds how flat the whole array can be. The squared distances or their reciprocals must have [nearby singularities in complex time](notes/continuation/radius.md) at every real instant. |
| Motion in a fixed plane, generic masses and entire squared distances | [Rigid rotation](notes/continuation/holomorphic.md), by a [force estimate across groups](notes/continuation/force-cuts.md). The continuation hypothesis is substantial. |

## What the 32nd derivative reveals

Seven bodies begin in one plane. An oriented volume changes at once. A squared distance changes at order two. **All 31 inertia derivatives before order 32 vanish exactly.** The next derivative is negative. Yet those derivatives together with the initial value and the 32nd derivative locally determine the entire relative state at these masses. The [integer interval proof](checks/contact/turning.md) checks the zeros, the first change and the rank of all 33 measurements.

**[Read the 34-page paper](paper/observation.pdf)** · [Source and checks](paper/observation-source.zip) · [Seven-body data](checks/contact/space7.json) · [Run the calculation](VERIFY.md#the-32nd-derivative)

The paper asks how much a single scalar can tell us about $N\ge4$ labeled bodies. Count the initial inertia as the first measurement. Work in a barycentric inertial frame and disregard one common rotation.

| Question | Result proposed for review |
| --- | --- |
| Can the measurements identify nearby positions and velocities? | At **each fixed positive mass vector**, $6N-9$ consecutive measurements suffice on an open dense set of states. [Local inverse](notes/observability.md) |
| What if the masses are unknown too? | With $G$ and the units known, $7N-9$ measurements generically suffice, or one fewer if the total mass is known. [Unknown masses](notes/unknown-masses.md) |
| Can a changing orbit match a rigid one? | Yes. For open sets of fixed masses there is exact agreement through derivative $6N-11$. In a separate construction any $6N-10$ prescribed times can have equal inertia with nonzero slopes. [Spatial construction](notes/spatial-contact.md) · [Collinear starting point](notes/transverse-contact.md) |
| Where could a nonrigid constant orbit hide? | The full observation map must lose rank. With nonzero angular momentum its first five rows must still be independent except at isolated times. [Rank restrictions and a central configuration test](notes/singular-observation.md) |

Local reconstruction assumes exact data. The order needed to **certify constancy at every state** is a different question. A high-order zero alone cannot answer it.

## How many bodies can rotate together?

**[Seven with a leading pair. Five with a single dominant mass.](notes/restricted/README.md)** These counts apply to a specific limit. Starting at the third body, each mass must be sufficiently small compared with the one before it. The longest-to-shortest distance ratio must be bounded at one instant. The first two masses can have any ratio. If the second is also sufficiently small compared with the first, the count drops from seven to five.

[![Two certified Newtonian rotations with seven and five positive masses](visualization/rotations.gif)](notes/restricted/sites.md)

The [46-page paper](paper/hierarchy.pdf) proposes that every constant-inertia orbit in this regime rotates rigidly. Both limiting counts are attained. The [two interval proofs](notes/restricted/sites.md) in the animation locate exact solutions near the displayed positions. The mass threshold in the theorem is qualitative.

An estimate in the same paper applies to **all positive masses and all length ratios**. The maximum relative speed divided by separation is at most a constant depending only on $N$ times the [fastest pair frequency](notes/pair-frequency.md). A [second argument](notes/observation-bound.md) bounds how well rapid motion can imitate a polynomial trend. These results use no four-body classification.

[Proof guide](notes/restricted/README.md) · [Source and checks](paper/hierarchy-source.zip) · [Collinear rotating centers](notes/restricted/collinear-centers.md) · [Local rigidity](notes/collinear-local.md)

## What a finite record can hide at zero angular momentum

**[Long contact and force bounds](paper/contact.pdf)** · [Source archive](paper/contact-source.zip) · [Five and seven bodies](checks/contact/README.md)

For every $N\ge3$, the construction gives positive masses and zero angular momentum with an exact cancellation of the first $4N-7$ inertia derivatives. At order $4N-6$ either sign is possible. The proof starts with Kepler circles and uses consecutive zeros of a Legendre polynomial. It works on open sets of masses which can depend on the body count and the chosen sign. It gives no single choice that works at every mass vector.

| Observation | What the orbit can still do |
| --- | --- |
| Exactly the same inertia at any prescribed $4N-6$ distinct times | Cross that level with nonzero slope at every observation. [Interpolation argument](notes/observations.md) |
| Five distinct masses, zero angular momentum and thirteen zero derivatives | More than triple one edge while relative inertia change stays below $10^{-20}$. [Verified input](checks/contact/five.json) |
| Seven positive masses and twenty-one zero derivatives | First change at order 22. [Verified input](checks/contact/seven.json) |

The [zero angular momentum proof](notes/zero-contact.md) keeps the initial positions fully spatial for $N\ge4$. The [force estimate](notes/gradient-gap.md) goes in the other direction. For a truly constant orbit it gives a positive lower time average of the squared departure from central force balance whenever the angular momentum deficit is positive. For $N\ge4$ it also excludes an explicit interval above the minimum potential at fixed spread. These results are independent of the proposed four-body proof.

## Where the restriction comes from

In center-of-mass coordinates $q_i$ let $r_{ij}=|q_i-q_j|$ and $M=\sum_i m_i$. Two weighted sums must stay fixed.

$$
I=\sum_i m_i|q_i|^2=\frac{1}{M}\sum_{i<j}m_i m_j r_{ij}^2,\qquad
U=G\sum_{i<j}\frac{m_i m_j}{r_{ij}}.
$$

Inertia measures overall spread. The potential energy is $-U$. Energy conservation and the virial identity give $2T=U$ constant, where $T$ is kinetic energy. No single pair can approach collision. This leaves the harder question of how the six distances might trade against one another.

The proposed proof studies **all polynomial relations** among the lengths on a real orbit. Their common zero set over the complex numbers has a dimension $d$, the number of algebraically independent distances. A single parameter, time, can generate several algebraically independent functions.

| Dimension | Decisive step in the proposed proof |
| --- | --- |
| $4$ | Two [adjacent vanishing lengths](notes/geometry/adjacent-boundary.md) conflict with the differentiated force equations. |
| $3$ | [Components at infinity](notes/geometry/two-zeros.md) would force a fixed disjoint pair of lengths. |
| $2$ | [How the components meet](notes/geometry/surface-incidence.md) requires three vanishing spokes. [Four points on a conic](notes/geometry/star-line.md) exclude them. |
| $1$ | Every varying length has a pole. The [star analysis](notes/geometry/star-rank-one.md) and [count of zeros and poles](notes/geometry/cycle-contact.md) finish the graph classification. |
| $0$ | All distances are fixed. The [Lean proof](lean/Acceptance.lean) gives a single constant angular velocity in space. |

The complex boundary records identities that would have to hold if a real orbit varied. Its points need not be physically accessible. The [proof map](notes/geometry/README.md) identifies each local case, the exceptional mass ratios and the calculations used to exclude them.

## Results that can be checked separately

| Result | Scope and evidence |
| --- | --- |
| [Escape from a nearly regular tetrahedron](lean/README.md) | Lean 4 verifies escape from $[1,h]$ in time $\pi/\omega$ for $G=M=1$, $h=1.237$ and $\omega^2=(1+h^{-2})/(1+h)$. No inertia assumption. A [longer-time argument](checks/shell/shell128.md) reaches 1.28. |
| [Four tight groups](notes/clusters/centers.md) | The same escape time holds for the centers of four groups if every body remains within $1/700$ of its own center. [Lean 4, any finite body count](lean/Saari/Clusters.lean). |
| [A polynomial that detects change in inertia](notes/detector.md) | For each body count one polynomial works for every mass ratio. On a fixed inertia level its derivative is positive exactly when inertia differs from that level somewhere on the orbit. [Lean theorem](lean/Saari/Detector.lean). |
| [Transverse collinear instants](notes/transverse.md) | Under constant inertia a collinear configuration with perpendicular velocities forces a positive angular momentum bound and a uniform potential bound. [Lean](lean/Saari/Transverse.lean) checks the scalar deductions from the imaginary-time estimates. |
| [Finite contact](notes/contact.md) | Lean proves existence of a finite derivative test, uniform in masses. The analytic upper bound uses a separate multiplicity estimate. [Two exact examples](checks/jets/README.md) rule out every cutoff below 20 for four bodies. |
| [Shape restrictions for any finite body count](notes/two-modes.md) | Analytical arguments for two fixed real label patterns, a [reversible distance history](notes/reversal.md), [a moving line](notes/moving-line.md) and [complex continuation](notes/continuation/README.md) each have their own hypotheses. |
| [Clusters and mass imbalance](notes/clusters/README.md) | Separate arguments treat one isolated binary, limits of four-body clusters and a [dominant primary](checks/jets/README.md). |

## Start with a short replay

From the repository root, the following commands use Python’s standard library.

~~~sh
cd problems/saari
python3 -B checks/jets/check.py
python3 -B checks/jets/crosscheck.py
python3 -B visualization/trajectory.py
~~~

The [verification guide](VERIFY.md) covers the larger runs, including the 205-prime integer reconstruction, the independent algebra checks, the Lean replay and the validated dynamics. The [source archive](paper/saari-four-source.zip) contains the standalone [TeX manuscript](paper/saari-four.tex) and its calculation scripts.

## Context and review

The [literature guide](PRIOR.md) separates the Illinois planar work, the December 2026 preprints and this spatial proposal. For a focused audit, start with the [time rescaling at infinity](notes/geometry/two-zeros.md), [recovery of shapes from masses](notes/geometry/rank-separation.md) or [frequency ties](notes/geometry/cycle-tie.md). A useful correction identifies the section, the first unsupported implication and, for a calculation, the command and input that reproduce it.
