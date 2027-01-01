# Complete orbits and complex time

## Measuring the entire shape

**[How slowly can a Newtonian system change shape?](../../paper/shape.pdf)** brings the results below together. For the standalone Lean replay and numerical certificate see the [verification guide](../../VERIFY.md#four-derivatives-of-every-distance).

- [The sharp local criterion](shape-turns.md) identifies relative equilibrium from four derivatives of all the squared distances at one instant. [A triangle](triangle.md) shows exactly why three can fail. [Lean](../../lean/Saari/DistanceDerivatives.lean) proves sufficiency. The improvements assuming constant inertia use the [imaginary-time rank test](../reversal.md) and a sixth derivative of the potential.
- [A quantitative estimate](four-derivatives.md) controls angular momentum deficit by four distance derivatives without inverting the position Gram matrix.
- [Complex-time disks](radius.md) give a bound on how far away all singularities of the squared distances and their reciprocals could be. This also constrains the spectrum of any invariant measure on a nonrigid constant-inertia orbit.
- [A force bound across a cut](force-cuts.md) prevents cancellation in the complex planar equations for generic masses, uniformly in the configuration. This gives [rigidity under entire continuation](holomorphic.md) for any body count. [Hidden rotation](hidden-rotation.md) bounds the singular angular rate under a finite branching hypothesis on the distance data.

The [spatial force estimate](../affine/spatial-forces.md) uses the planar bound to control force cancellation for up to six bodies with generic masses. Under constant inertia this implies rigidity if all centered Cartesian positions are entire.

## Other estimates

[Recurrence and auxiliary functions](recurrence.md) shows why it suffices
to rule out recurrent nonrigid trajectories on a fixed positive-deficit
level. It also gives a polynomial observable once a positive lower bound
on a finite sum of derivative squares has been proved. The comparison
oscillator in the same note illustrates the limitation of bounding the
spectrum without using the inverse-cube edge law.

[The elementary tests](elementary.md) include a separate derivation of
the shell estimate and a conditional rigidity theorem when every squared
distance extends to an entire function of finite exponential type.

For four bodies the following arguments assume single-valued continuation
in **complex time**. Real collision exclusion by itself gives no such
extension. In order of increasing scope, read the proofs for
[entire positions](entire.md), [meromorphic positions](hidden-poles.md)
and [isolated singularities](isolated.md). The final fixed-distance
argument in the first file applies to every finite body count without
any complex-time hypothesis. [The algebraic boundary arguments](../geometry/README.md)
instead work on varieties of initial data and do not assume that evolution
in physical time reaches every point.

~~~sh
python3 -B check_shell.py
python3 -B check_hill.py
python3 -B check_identities.py
~~~

These are exact intermediate arithmetic checks. None tests a proposed
unrestricted solution by integrating it for an infinite time.
