# Which shapes can gravity deform affinely?

[Read the illustrated paper](../../paper/affine.pdf) · [Download its source and checks](../../paper/affine-source.zip) · [Replay](../../VERIFY.md#fixed-affine-relations-and-complex-forces)

Imagine using four moving bodies as a coordinate frame. If every other body keeps the same coordinates in this frame, all the original affine relations persist. The frame can still change size and shape. What constraints does Newtonian gravity put on that freedom?

[![The ring predicts body 4 from the first three positions. Body 4 departs from the prediction while scalar inertia changes by less than one percent.](../../visualization/six.gif)](six.md)

**The prediction fails at order four. The spread changes at order six.** In this example the first three bodies determine a prediction for the fourth because those four start in a plane. The two gray bodies exert gravity throughout. The [exact initial data and interval proof](six.md) quantify the difference.

## Results for review

| Hypotheses | Conclusion |
| --- | --- |
| [Five bodies](five.md), any positive masses, generic spatial starting configuration, its one affine relation fixed | Scalar inertia cannot stay constant. A fourth-order Gram equation rules out a pole on the distance curve. |
| [At least six bodies](fixed-affine.md), any positive masses, generic spatial template, all affine relations fixed | The motion can only scale about the mass center. Even without the inertia constraint only finitely many metric shapes pass the force test for each template and mass vector. From eight bodies on, the generic set can be chosen independently of the masses. |
| [An individual template](rank.md), any finite body count, constant inertia, injective affine maps, full rank of a linear test at one time | Relative equilibrium. [Lean 4](../../lean/Saari/AffineTest.lean) verifies this implication. The finite-order extensions use separate mathematical arguments. |
| [Up to six bodies in space](spatial-forces.md), generic positive masses, constant inertia, entire centered Cartesian positions | Relative equilibrium, even with changing affine relations. This argument uses [the planar force estimate](../continuation/force-cuts.md) in a reduction involving low matrix ranks. |

Generic means off a proper algebraic subset, such as a set cut out by simultaneous polynomial equations. The generic conditions in the first two rows concern the initial positions. The last concerns masses. None of the hypotheses requires equal masses.

The [integer test for five bodies](check_five.py) gives concrete templates, including one with all masses equal. The [line incidence test](check_lines.py) verifies the finite geometry used for eight and nine labels. The [polynomial rank test](check_stress.py) checks the obstruction for a complex tetrahedron. The general proofs and the role of each computation are in the linked notes.

For four bodies spanning three-space there are no affine relations to keep. For other body counts a trajectory could change those relations over time. The real dynamics also need not extend through the entire complex time plane. These are genuine restrictions on what the results establish.
