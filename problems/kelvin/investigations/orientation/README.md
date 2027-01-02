# Can distant defects cooperate?

One test looks at an observation ball, tries every rigid placement of the reference, and measures the volume whose cell names cannot be matched. The next observation starts afresh. These local pictures can rotate or shift, and the matchings need have no common choice of names across the foam.

**Under the hypotheses of the second paper, a saving of γ per unit volume requires at least a constant times γ of the observation centers to fail a fixed local test.** Here the cost counts a wall once. The constant, observation radius and tolerance are existential. The conclusion applies to nonperiodic arrangements and permits a change of neighbors. The sign of the net cost of a positive density of defects is unknown.

| Argument | Conclusion | Key hypotheses |
| --- | --- | --- |
| [From local pictures to collective stability](orientation.pdf) · [Source](orientation.tex) | A saving of γ requires a failing fraction at least proportional to γ⁴ | A labelled comparison on finite covers with constants independent of their size |
| [A linear bound on the benefit of defects](linear.pdf) · [Source](linear.tex) | The necessary fraction is at least proportional to γ | A uniform estimate for regular marked images, local recovery, and the stated regularity and symmetry of the reference |

The stronger argument distributes the first change of area among neighboring cells so it cancels in every interior block. Cutting a large regular region for a periodic test then costs quadratic strain in the transition layer. Testing enough different sizes keeps that cost smaller than the stability estimate. The comparison needs a consistent marking only within each of those regions. A loop around a hole can return with a different assignment.

For a smooth Weaire–Phelan reference these are **conditional** results. The [lattice comparison](../../proofs/affine.md), [recovery argument](../../proofs/selection.md) and [proof companion](../../output/pdf/Proof-companion.pdf) give the input statements and their dependencies. The explicit [graded partition](../refinement/README.md) is a separate rational construction. Its existence does not verify the smooth hypotheses.

From the research root run `python3 -B paper/build.py orientation linear` to produce the PDF and the two source archives. The arguments are analytic. Rebuilding a document verifies its source package and typesetting.
