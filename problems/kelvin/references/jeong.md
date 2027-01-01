# What was checked against Jeong

The external source is Mingyu Jeong’s [Project Kelvin](https://github.com/rathmango/project-kelvin/tree/6cf9bf96f940d0af0a2868072ed8fb23b8de515f), pinned at commit 6cf9bf96f940d0af0a2868072ed8fb23b8de515f. The paper links below designate specific versions where possible. A matching numerical result is only a cross-check. All the finite geometry and upper-bound certificates outside the sections explicitly using the source below are separate.

- [Paper 1](https://doi.org/10.5281/zenodo.24779895) reports a polyhedral upper bound of 5.288347313148799. Its high-order estimate of the equilibrium is about 5.28833899. Our separate degree-six admissible construction is enclosed in [5.288338993419208623,5.288338993419210015]. It improves that *polyhedral numerical bound as a bound on the unrestricted problem*. The method uses curved patches and the known topology. It does not prove an improvement over the smooth equilibrium.
- [Paper 2, 4 December](https://hexagonmath.org/2612.00384v1) addresses finite flat Laguerre periods, combinatorial rigidity under two additional local predicates, and defect costs. In the same reduced coordinates src/flat.py reproduces the primitive and X spectral scales. The all-period proof derives new coefficients by exact local jets. The contact assumption on dodecahedra is retained in our mixed combinatorial theorem. Its other extra restriction is replaced by the manifold, occurrence and growth hypotheses in assembly.md. A pure-barrel counterexample in the source falls outside the mixed theorem. The numerical SSST wall on 31 cells gives excess 0.107610389 at quadratic order compared with Jeong’s approximately 0.107655 at a finer discretization with different strain handling. This is a useful scale check.
- [Paper 3 version 2, 21 December](https://hexagonmath.org/2612.02396v2) supersedes v1. The version notice identifies a mirror incidence on the 24-edge family, a corner boundary estimate and a regularity argument requiring pressure terms. All references here are to v2. The asserted fixed-torus equilibrium, material bounds, Crouzeix–Raviart comparison, index bound and topology-flexible local minimality are separate steps. Its numerical interval describes an equilibrium, not a bound from below on the optimum. Our comparisons do not establish the full analytic chain. In particular no claim is made about independently verifying the nonlinear selection argument.

## A direct test of the comparison

The unchanged numerical data file [goal_b_coercivity_cert.json](https://raw.githubusercontent.com/rathmango/project-kelvin/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/research_v2/goal_b/goal_b_coercivity_cert.json) by Mingyu Jeong has SHA-256 1a70abe424ed1fc6c62d67a3ddcd033a5ab9e1552e4cf2f7859cec071e2584bc. The repository and code licenses are included alongside the file. This project supplies its own implementation of the mathematical formulas and uses the original numerical data under the terms of the source project. No Jeong implementation is imported. The double.py proof is a conditional implication from the local enclosures and hypotheses stated in proofs/double.md.

1. Recreate the 2,400 representative local matrices by using the gradients of the three affine shape functions. The combined digest matches the archived value 4088c6f4dba44079a8bb19c260bc718cddbcbb444cfb815ee58e679008ebf411. The incidence checks regenerate the 120 chart assignments, 480 ordered attachments and the 72 ordinary and 112 triple identifications. The underlying geometry and curvature estimates are external inputs.
2. Test other periods by retaining the edge segments, assigning the signs of the two chamber lifts and projecting to the eight characters of the three coordinate reflections. With the original tip charges and our raw pressure penalty of two, a scout at shift 0.15 gives negative condensed directions in four axial sectors. This says the lower estimate fails there. It is not evidence that the true Hessian is negative or that Jeong’s primitive claim is false.
3. On terminal segments use a weighted trace bound, the cyclic trace rule and cancellation of the three Robin coefficients. The improved program charges radial caps only for bulk curvature. A separate fixed-point integer elimination tests these matrices at shift 1/8. The flux estimate and material comparison lower this to a conditional bound above 0.08 on the volume-preserving subspace modulo translations. This does not address the sign for every larger period.

Relevant primary inputs are the [material estimates and spectral proof in Section 3](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/paper3_v2/sections/03_goal_b_coercivity.tex), [geometric Appendix B](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/paper3_v2/sections/appendix_b_goal_b_details.tex), and [Xie, Xie and Liu, Lemma 1](https://mathweb.sc.niigata-u.ac.jp/~xfliu/pdf/2017_XieMantingXieHehu_LIU.pdf). The supplied implementation checks neither a new interval reconstruction of the 5,384 panels nor the original 224-bit Arb and FLINT chain.

## Beyond the doubled cube

The subsequent [outer comparison](../proofs/zone.md) and [directional argument](../proofs/directions.md) retain local inputs from the source and replace the primitive spectral test with their own inequalities. The [nonlinear extension](../proofs/strain_uniform.md), [selection argument](../proofs/selection.md) and [affine extension](../proofs/affine.md) require additional regularity assumptions. None of these implications verifies the external existence result.

## A second route to the geometry

The [signed edge calculation](../investigations/robin/README.md)
uses the original coefficients and scalar hypotheses to check every
regular edge coefficient and speed over 1,092 panels. The [chart
reconstruction](../investigations/rebuild/README.md) derives all 2,400
triangles from incidence, scalar bounds and 73 of the regular coefficient
ranges, withholding the original chart metrics and speeds. The remaining
assumptions include the weighted derivative estimates, welding bounds,
continuation and geometry of the center, and the stationary solution
near the center. This route does not reproduce the full Arb computation.

The following three additional unmodified data files are from the
same commit of Mingyu Jeong's Project Kelvin. See the [license](Jeong-LICENSE.txt)
and [code notice](Jeong-LICENSE-CODE.txt). The corresponding SHA-256
values are pinned in the original certificate.

| Local file | Path in the pinned project |
| --- | --- |
| [Surrogate](s20v2_a15_rect48_y3reg_surrogate.json) | `structures/certificates/s20v2_a15_rect48_y3reg_surrogate.json` |
| [Corner expansion](s20v2_a15_rect48_y3reg_ltps.json) | `structures/certificates/s20v2_a15_rect48_y3reg_ltps.json` |
| [Bulk record](c1_bulk_cert.json) | `research_v2/cert/c1_bulk_cert.json` |

For the newer explicit construction see the [graded certificate](../investigations/refinement/README.md). It uses a separate polynomial partition with exact volumes and does not take an equilibrium area from Jeong as input.
