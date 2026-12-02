# Review and reproducibility

The target was P12 in the plan at repository revision `76de494fdf5622326115d3d73e2dd20f0793d2cb`. Clay listed it as unsolved on December 2, 2026. The paper makes a lattice comparison. It does not claim a solution or priority over all prior literature.

A fresh Codex agent reviewed the manuscript independently of the derivation. The reader reconstructed the partial gauge action at one corner, the compact-group Hessian estimate near an orbit minimizer, the conditional product law at separated corners, the Haar pivots across the torus seams and the sign in the partition-function comparison. The reader separately exercised noncommuting pivot inversion on torus sides 3 through 6. The review found no consequential defect. A contributing agent also checked the isotropic estimate, the contour comparison and volume dependence. This was agent review. No external peer review or arXiv submission took place.

During review the uniformity claim was specified for a fixed coupling envelope. The same-contour estimate uses a simple, nonwrapping rectangle with a specified filling. The isotropic comparison uses periodic translation and coordinate symmetries. Free-box factorization for the separate sheet example uses a different boundary condition. The final manuscript includes the torus proof inline so only one TeX file is required.

Run `python3 check_cells.py` for the combinatorial checks, and follow [the Lean instructions](lean/README.md) for the formal components. To check the bounded covariance argument in the research record, compare its observable class and time variable with [Shen, Theorem 1.2](https://arxiv.org/pdf/2611.39042). To audit the construction endpoint, use the [pinned assessment package](https://github.com/yang-mills-group/YM/tree/319ecd5274241200b27bb5b143a59133fd670ea6). The manuscript's measure estimates and the continuum spectral criterion were reviewed as mathematical arguments.

A second pass on the [time-slice supplement](time-slice.md) checked the directional mark count against Shen’s §§2–5. The reader verified that the seeded faces are spatial, each covered time interval requires a distinct temporal mark, and the transfer interpretation assumes a positive self-adjoint reconstruction.

## Follow-up review

A fresh Codex reader reconstructed conditional link independence, the Fisher–Casimir integration-by-parts estimate, summation over the full group spectrum, and joint density convergence. The reviewer checked the Gaussian conditional precision, the random-wall Fourier bounds and the extension from linear observables to all centered Gaussian chaoses. A separate computation checked both bounds across all spatial Fourier modes on small tori. The reader also checked the finite-volume Wilson density comparison, the SU(2) tube transfer, and the radial Mehler spectrum. These are agent checks. The Lean declarations cover scalar and limiting arguments, and a finite-state form of the minorization-to-contraction step; the field-theory conclusions and the continuum problem are outside the formalization.

The final reading also checked the passage from joint graph laws to the rank-one reflection form on fixed dyadic positive-time cylinders and the count of wall-avoiding links in the graph variance inequality. The restriction to cutoff-independent bare cylinders is essential. The group proof treats each compact connected group with its own constants.

The final review verified the normalization and reversibility of the weighted two-replica variance form. For the finite Wilson cell, it checked the open-time hypothesis, the one-step minorization with respect to the next slice marginal, and composition across time steps. No uniform continuum bound was obtained.
