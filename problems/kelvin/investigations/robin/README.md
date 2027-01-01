# Signed Robin coefficients from interior point evaluations

[The paper](robin.pdf) and [its source](robin.tex) give a conditional enclosure for all 128 signed Robin intervals and the corresponding spatial speeds of Jeong's welded comparison center. The [comparison chart reconstruction](../rebuild/README.md) uses 73 of these intervals. It can use this result without changing a single matrix entry.

## What was proved

A trial point for a junction can lie outside a projected film. Move its projection toward a disk in the star kernel, where every point sees the whole projected face along straight segments. This places the new evaluation point on the interior side. Taylor expansion along the segment to the true foot gives three linear equations with rigorous error intervals. Repeating this step reduces the position uncertainty. The normal curvatures at the recovered point give the signed edge coefficients. An arclength interpolation error covers every point between samples.

The point solves use the two graph coefficient files and locked corner data. They use neither Jeong's curve panels nor local metrics, Robin bounds or speed intervals to locate the points. The last two sets of intervals enter as targets of the containment test and determine when subdivision may stop. Failure of a bound would require further investigation. Success certifies containment subject to the stated hypotheses.

The simultaneous run tests each receiver individually. The slack is a lower bound on the smallest distance from any accepted enclosure to either of its target endpoints. The last column bounds the largest radius of a pointwise coefficient interval before the interpolation charge.

| Family | Signed ranges | Panels | Point solves | Joint slack greater than | Point radius below |
| --- | ---: | ---: | ---: | ---: | ---: |
| 12 | 38 | 313 | 314 | 0.000000000376 | 0.000000000459 |
| 24 | 36 | 236 | 237 | 0.000001408082 | 0.000000000854 |
| 48 | 54 | 543 | 544 | 0.000000094552 | 0.000000001416 |

The coefficient-only test with all receivers used 216, 229 and 419 panels. The joint speed and coefficient test used 1,092 panels and 1,095 point solves in total. Reversing the sign is incompatible with the target on at least one tested point of each of the seven receiver types. The program checks the orientation separately from that negative control.

## Conditions retained

Take the corrected center, common traces, locked tangents, cyclic signs and scalar corner branch of [Jeong, paper 3 v2](https://hexagonmath.org/2612.02396v2), §2 and Appendix B. Use the star disks of radius .23 and nonincident vertex separation .21 from the [geometry note](../geometry/README.md). The necessary scalar assumptions include the following bounds.

* On the two graph types the respective slope ceilings are .11 and .175. If d is projected distance to the nearest vertex clipped at .14, the Frobenius norms of derivatives of orders two, three and four, multiplied respectively by d to the powers .36, 1.36 and 2.36, are bounded by .23, .11 and .243. Fourth derivatives are needed only along regular edges.
* The weld has absolute height at most 1e-14, with componentwise first and second partials at most 1e-14 and 1e-11. See the [chart report](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/research_v2/cert/c1_charts_report.md) and [regular-edge source](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/research_v2/goal_b/verify_goal_b_coercivity.py#L160-L199). The paper explains the height estimate from a zero of the weld.

The bulk certificate reports sharper weighted derivative bounds than the ones used. Its rejection of two earlier bounds for derivatives of mean curvature does not affect this proof. The audit checks the reported fields. Verifying the analytic inequalities that produced them remains separate. This result proves neither existence of the stationary foam nor global optimality.

## Reproduction

Run from the Kelvin project root with Python 3.10 or later and a C++17 compiler supporting signed and unsigned 128-bit integers. No third-party Python libraries or downloaded executable code are used.

```sh
python3 -B investigations/robin/audit.py
python3 -B investigations/robin/check.py --all --speeds
```

The second command uses one process for the numerical solve. Omitting both options restricts the test to the 73 intervals of the reconstruction. With `--all` alone it checks all 128 signed intervals without speed tests. Use `--family 12`, `--family 24` or `--family 48` for a single family. The checker compiles to a unique file under `.scratch/robin` and removes that executable on exit. Assertions are required.

* [check.py](check.py) verifies input digests, recovers both reference mode specifications, checks their hashes and streams dyadic intervals to the executable.
* [modes.py](modes.py) determines the low corner modes by exact rational linear algebra and tests the 18 active entries against the four-limb data. Its wider dyadic enclosures include the exact modes. The original low dyadics alone would describe a different graph.
* [fixed.hpp](fixed.hpp) implements outward fixed-point arithmetic. Floating approximations propose trial values, with integer checks of the resulting enclosures.
* [raw.hpp](raw.hpp) evaluates the polar implicit corners, rectangular Chebyshev terms and radial blends, including derivatives through order two.
* [robin.cpp](robin.cpp) certifies the edge samples, signs and interpolation charges, then tests the targets on a complete recursive subdivision of every required interval.
* [audit.py](audit.py) checks the elementary geometric constants, reads the selected bulk fields and compares the interval primitives on 360 pairs of intervals against independent rational and 80-digit evaluations. This regression test complements the proof of outward rounding.

## Checking the coordinate conventions

The two SHA-256 digests in [check.py](check.py) identify the order
of the modes and their coordinate settings. They match [the original
assertion in Jeong’s program](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/research_v2/cert/c1_curves_and_traces.py#L347-L350).
The full source file at that revision has digest
`9c200695c939ef9a9bfee1dc48f4cadb89d9369e92cc19262854e60c134a63ff`,
also recorded in `goal_b_coercivity_cert.json`. Our checker generates
the coordinate lists independently of that program.

## Pinned inputs

These unchanged files in [references](../../references) come from Mingyu Jeong's [Project Kelvin](https://github.com/rathmango/project-kelvin/tree/6cf9bf96f940d0af0a2868072ed8fb23b8de515f), commit `6cf9bf96f940d0af0a2868072ed8fb23b8de515f`. The repository and code licenses accompany the files. The first two files come from `structures/certificates`. The edge targets and scalar record come from `research_v2/goal_b` and `research_v2/cert` respectively.

| File | SHA-256 |
| --- | --- |
| `s20v2_a15_rect48_y3reg_surrogate.json` | `939d10af763d04fef49ff9c1b53ee2f033e8602c091069dff6e02dd1dc6375b4` |
| `s20v2_a15_rect48_y3reg_ltps.json` | `125e3d00f9d538130d64cc82c8c6e0a91c853b086877540d34088dddf31aa2ee` |
| `goal_b_coercivity_cert.json` | `1a70abe424ed1fc6c62d67a3ddcd033a5ab9e1552e4cf2f7859cec071e2584bc` |
| `c1_bulk_cert.json` | `0c46e5d6aabd46614c5e718fbf1e7e2b7926b4a54f9b23042e37d78f8f444996` |

The scalar corner equations follow the [exact low-mode specification](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/experiments/scripts/s20v2_gate20a2a_certify_surrogate.py#L762-L873) and its [ray geometry](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/experiments/scripts/s20v2_a1_subthreshold_witness.py#L316-L475). The [center graph](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/research_v2/cert/c1_curves_and_traces.py#L632-L752) fixes the order of the corner contributions and radial switches. No source implementation is imported.
