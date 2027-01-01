# Replaying the Lean 4 proofs

The toolchain is Lean 4.19.0. The manifest pins Mathlib to revision
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. This is an independent library.
No Illinois project files, numerical certificates, generated theorem
declarations or project-specific axioms are imported.

With an ordinary installation of elan, Lake and Python 3.10 or newer, run
the following from this directory. On a fresh installation the first two
commands fetch the pinned source packages and precompiled Mathlib dependencies.

~~~sh
lake env lean --version
lake exe cache get
lake build Saari
lake env lean -DwarningAsError=true Acceptance.lean
lake env lean -DwarningAsError=true Orbit.lean
lake env python3 -B verify.py
~~~

The last command recursively reads the project imports, concatenates their
sources in dependency order under fresh sections, imports only the required
Mathlib modules and asks Lean to check that single file. It also fails on a
missing source, a nonzero Lean exit, an unexpected report count or an
unexpected axiom list. It needs no previous build of Saari. The earlier
build commands separately exercise the ordinary module boundaries.
[The captured replay](axioms.txt) has 91 reports for 30 input files.
They use propositional extensionality, classical choice and quotient soundness.

## Fixed affine relations

[Secants.lean](Saari/Secants.lean) proves a linear test on a connected family of length arrays. It uses the exact divided difference of the inverse cube as a function of the squared distance. [AffineTest.lean](Saari/AffineTest.lean) supplies the Newtonian application. It differentiates each fixed relation twice, identifies a measurement that must vanish and uses the inertia constraint on the changing squares. The theorem `Saari.Mechanics.Acceptance.affine_rank` gives one angular velocity in three-space if that measurement passes the specified rank test at any time. It assumes injective affine representations throughout the interval.

[The paper](../paper/affine.pdf) gives a six-body example and studies the generic and finite-order cases separately. The latter results and the complex force estimates have no full formalization here.

## Four derivatives at one time

The [paper on shape](../paper/shape.pdf) gives two proofs of the single-instant criterion. The Lean proof uses double centering and a linear equation along the actual Newtonian motion.

1. [DistanceDerivatives.lean](Saari/DistanceDerivatives.lean) differentiates the pair squares and inverse cubes using the given equations. The first two tests allow the coefficients of the force to be frozen for the remaining two derivatives.
2. [EdgeJets.lean](Saari/EdgeJets.lean) transfers the four tests to the centered Gram matrix, whose entries are the inner products of centered positions.
3. [FourGram.lean](Saari/FourGram.lean) proves that one skew map carries every position to its velocity and every velocity to its acceleration.
4. [GeneratorOrbit.lean](Saari/GeneratorOrbit.lean) propagates the equality in both directions using linear uniqueness. The underlying Newtonian force remains nonlinear.

The interface uses `iteratedDeriv` of the measured squared distances and concludes with the three Cartesian rotation equations. [Isolated replay](../VERIFY.md#four-derivatives-of-every-distance) needs only the files in the source archive. The example showing that three derivatives can fail uses an exact Python calculation. The shorter tests under constant inertia and the quantitative deficit and radius estimates are outside this formalization.

## Where to start

[Acceptance.lean](Acceptance.lean) states the consequences in physical
coordinates. [Orbit.lean](Orbit.lean) constructs an exact circular orbit
for every pair of mass fractions `a,1−a` with `0<a<1`. It also disproves
a doubled universal separation bound by equality in the true estimate.

| Entry point | Conclusion |
|---|---|
| `Saari.Mechanics.Acceptance.reductions` | Affine center motion, constant potential and kinetic energy, virial balance, bounded separated states and compact closure. |
| `Saari.Mechanics.Acceptance.four_distance_derivatives` | Zero ordinary derivatives of orders one through four on every squared distance at one interior instant imply a common angular velocity throughout. No constant-inertia hypothesis. |
| `Saari.Mechanics.Acceptance.fixed_spatial` | Fixed distances force a single angular velocity, also through deficient rank. |
| `Saari.Mechanics.Acceptance.detect_rigidity` | The angular momentum deficit is constant. Zero at one time is equivalent to rigid motion. |
| `Saari.Mechanics.Acceptance.plane_spatial` | A transverse affine two-plane constraint on the **array of squared distances** suffices. This is different from physical planarity. |
| `Saari.Mechanics.Acceptance.two_spatial` | Constant inertia suffices for two bodies. |
| `Saari.Shell.Acceptance.physical_escape` | Four positive masses of total one, gravity one, cannot remain in the closed shell from 1 to 1.237 for the specified length of time. There is no constant-inertia assumption. |
| `Saari.Shell.forced_escape` | The same shell exclusion allows any common acceleration plus separate errors of norm at most 0.0001 in the normalized units. |
| `Saari.Cloud.Acceptance.physical_clusters` | Any finite number of particles in four tight groups. The six distances between group centers cannot stay in the shell when each group's radius stays at most 1/700. |
| `Saari.NewtonContact.Acceptance.contact_order` | For each body count, a single finite cutoff on derivatives at one time suffices for constant inertia for all masses and gravity. |
| `Saari.NewtonContact.Acceptance.positive_change` | For a fixed body count a polynomial has positive derivative on a target inertia level exactly when inertia differs elsewhere on the interval. |
| `Saari.Transverse.Acceptance.moment_bounds` | Angular momentum and potential bounds from the specified imaginary-time data. The geometric construction remains a paper argument. |
| `Saari.Transverse.Acceptance.stronger_fails` | An exact rational example rules out the factor 28.001 for the triangle estimate. |

[Contact.lean](Saari/Contact.lean) proves the finite-test theorem for any
finite polynomial vector field. It closes a finite list of polynomials by
Noetherianity and propagates the squared norm by a differential inequality
in both time directions. [NewtonContact.lean](Saari/NewtonContact.lean)
constructs all coordinates, verifies the lifted Newton equations and
identifies the coefficients with any supplied tower of derivatives on the
interval. The polynomial criterion requires no additional solution data.
The tower version assumes the indicated derivatives exist. Analyticity
off collisions supplies them in the mathematical application.

[Detector.lean](Saari/Detector.lean) proves the polynomial derivative
criterion by an induction that completes squares. The [mathematical
explanation](../notes/detector.md) describes how the criterion relates to
the unresolved step for general body counts.

[ForceTaylor.lean](Saari/ForceTaylor.lean) bounds the quadratic remainder
of the inverse-square acceleration in the units of the shell theorem.
[Clusters.lean](Saari/Clusters.lean) averages the exact equations.
The conditional weights in `Groups` are each body’s mass divided by its
group mass on that group, and zero elsewhere. Internal force cancellation
and the vanishing first moments remove the singular interactions and
linear terms. [The explanation](../notes/clusters/centers.md) gives the
physical rescaling and shows where the radius enters.

[Restricted.lean](Saari/Restricted.lean) checks eight algebraic steps in the
[spatial test-particle proofs](../notes/restricted/README.md). These include
the contradictions when a single length vanishes with unbounded coordinates,
the calculation at two vanishing lengths, the relation on the leading rate
and the coefficient at one-third frequency. Each lemma takes its stated
coefficient equations as inputs. The construction of the series and their
orders, the passage back to positive masses and the two sharp counts
are outside the Lean formalization.

[Transverse.lean](Saari/Transverse.lean) proves the triangle factor 28,
the logarithmic derivative identity and the contradiction from a bounded
function with a strictly positive lower bound on its derivative. It also
checks a binary equality case. The [transverse crossing proof](../notes/transverse.md)
explains how the ordered gaps, force estimates and two bounded differences
enter the hypotheses of the scalar theorems.

The proofs concern the supplied interval, including any endpoints, using
derivatives within that interval. The extension to a complete orbit uses
analytic ordinary differential equations outside this library. The
numerical contact bound, the 1.28 shell, algebraic geometry, asymptotic collision limits,
the contact construction, Fourier estimates, interval certificates and the unrestricted conjecture are outside this
formalization.
