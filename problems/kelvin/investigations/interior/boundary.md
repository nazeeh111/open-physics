# From the edge derivatives to every frequency

[Boundary control of the Jacobi potential](curvature.tex) gives an analytic inequality for constant mean curvature disks. Its application to the Weaire–Phelan network is conditional on a specific regular material solution. [The area argument](areas.tex) accounts separately for the three scalar face areas. The two papers use the [corrected chord calculation](README.md) and the same two raw coefficient files.

## What changes

The pointwise curvature ceiling in the **open faces** is absent from this comparison. For a constant mean curvature disk with second fundamental form $A$ and unit normal $n$, take $w=n\cdot N>0$ for a fixed vertical direction $N$. The weight $F=|A|/w$ defines two useful metrics. The first bounds the Jacobi potential by ordinary gradient energy and a boundary integral. The second bounds the fourth power of the interior curvature by the square of a boundary integral. Both statements are proved from the surface equations and a disk isoperimetric inequality, including the passage to singular vertices.

The normalized boundary integral $k=(4\pi)^{-1}\int_{\partial} F$ controls the price. A first test using the uniform upper bounds $k_1<.083$ and $k_2<.110$ was too expensive for the two-odd primitive comparison. This failed sufficient test did not establish an unstable direction. On the regular edges a second grid of pointwise Hessian estimates and a secant error reduce the upper bounds to **.04968 and .06313**. The new finite forms reserve 1% and 1.4% of the two curved gradient energies to control the bulk potential. They charge the rest to the boundary. This changes the lower matrices and requires repeating the integer elimination.

All eight primitive reflection sectors gave the required indices, and all 129 outer frequency nodes passed. The [spectral transcript](edgeform.txt) records the new comparison. The existing directional and box estimates then give the same lower bound of $|k|^2/200000$ times squared surface mass on the true volume kernel for nonzero physical frequency $k$. At zero frequency only translations remain in the kernel.

The [area transcript](area.txt) uses 1,438 validated point solves. It encloses the complete face areas on both the center and the solution using the following common bounds.

| Face | Lower | Upper |
| --- | ---: | ---: |
| F1 | .438011864153 | .438014483910 |
| F2 | .305227617368 | .305229888544 |
| F3 | .552590671533 | .552592570017 |

These bounds lie inside the rounded intervals needed in the directional proof. The first variation supplies the face areas from boundary integrals because the pressure term on each twelve-faced chamber is fixed by symmetry and the unit-volume constraint.

## Exact scope

* The two disk inequalities are analytic theorems for the regularity and vertex hypotheses in Sections 1–3 of [curvature.tex](curvature.tex). They are independent of Jeong’s coefficient data.
* The network application assumes the labeled, simple, regular joined center in [interior.tex](interior.tex), the prescribed raw branches, tangent frames, symmetries and mirror parameters. It uses the chord parameter of the **corrected** free junction. It needs Frobenius upper bounds $d^{.36}|D^2h|\le .149,.225$ on the two curved graph types along the edges, including the straight axis. It also uses $d^{1.36}|D^3h|\le .11$ and $d^{2.36}|D^4h|\le .243$ on regular edge segments, including the regular part of the axis. Here $d$ denotes distance to the nearest projected vertex, clipped at .14. The height $h$ includes the joining corrections. These quantitative boundary hypotheses remain inputs.
* Use a stationary, equal-volume, symmetric solution with the regularity, pressures, traces, incidence and material norm of the [geometric comparison](../geometry/README.md), within the prescribed radius $4.502612\times10^{-8}$. The interior slope estimate in [interior.tex](interior.tex) uses the CMC equation on that solution. Neither paper establishes the existence of this solution or verifies the nonlinear right inverse.
* The [triangle reconstruction](../rebuild/README.md) and [spectral implications](../../proofs/directions.md) are part of the argument. Only the new finite comparison differs from their calculations. The conclusion concerns second variation on the prescribed smooth network. It does not settle the global Kelvin problem.

## Replay

From the Kelvin root use Python 3.11 or later and a C++17 compiler with signed and unsigned 128-bit integers. All steps use one CPU thread and require assertions.

```sh
python3 -B investigations/interior/chord.py
python3 -B investigations/interior/samples.py
python3 -B investigations/interior/edgeform.py
python3 -B investigations/interior/area.py
```

The point solvers share the geometric definitions in [chord.cpp](chord.cpp). The Python drivers take the definitions preceding its main function and append the corresponding numerical driver in [samples.cpp](samples.cpp) or [area.cpp](area.cpp). A temporary executable is removed in a finally block. Neither driver needs a prebuilt executable or a numerical package.

[material.py](material.py) checks the scalar bounds and can be run on its own. [samples.py](samples.py) regenerates all 325 rows of [samples.txt](samples.txt) and requires byte equality. Each row starts with an edge label index in the order `12,24,b,2,a,flat12,flat24,8` starting at zero. The two planar receivers follow by reflection. The remaining columns are outward pairs of endpoints at scale $10^{10}$ for the continuation coordinate, a slightly inflated Hessian norm, vertical normal component, conormal derivative of that component, signed edge weight and speed. The spectral calculation uses only the coordinate, Hessian bound and signed edge weight from the sample rows. A separate overlap test checks the point speed against the speed derived from the [original 73 intervals](../rebuild/README.md) in this gauge.

[curvature_bounds.py](curvature_bounds.py) recovers mesh dyadics, checks complete segment coverage and integrates the vector secant error. The final short axial piece through parameter .994 uses the third-derivative bound from the previous sample. [edgeform.py](edgeform.py) checks the sample digest, verifies the revised prices and repeats the three chart eliminations, eight reflection tests and 129 outer nodes. The options `--mode local`, `--mode gamma` and `--mode outer` restrict this last command. A local pass by itself proves no spectral assertion.

[area.py](area.py) performs a separate edge integration with a three-point line rule away from the tips and a total-variation bound on terminal segments. Its `--control` mode applies the rational pressure, symmetry and transfer checks only to the recorded integral enclosures. It does not regenerate the seven [integral enclosures](integrals.txt).

The coefficient sources and their licenses are identified in the [original signed calculation](../robin/README.md). Jeong’s implementation is not imported. The regular-edge derivative ceilings are numerical hypotheses about the model, even though the respective scalar fields in the supplied [bulk record](../../references/c1_bulk_cert.json) are below the thresholds used here.

## A smaller set of inputs

The list above gives sufficient hypotheses for the original calculation. [Recovering the first derivative](gauge.pdf) gives another route. On the regular part of an edge it uses one estimate on the second parameter derivative of the Hessian restricted to the edge and absolute continuity of the first derivative. This replaces the full third and fourth derivative bounds there. It still uses the terminal estimate and the assumptions on the joined center and nearby stationary solution. See [the alternate replay](gauge.txt).
