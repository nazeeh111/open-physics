# Constructing the reference faces

The [construction paper](center.tex) starts with the labeled complex, the graph data and the prescribed joining rules. It uses the actual interval tests in the other papers to construct a branch of each raw equation. Its result is a reference map of each face with exact incidence and controlled boundary derivatives. Constructing the stationary equal-volume solution is a separate problem.

## How the calculations fit together

| Calculation | Input needed at that stage | What it gives |
| --- | --- | --- |
| [Terminal intervals](terminal.tex) | Locked tangent frames, raw graphs and profile masks | An interval inclusion for every parameter up to the vertex and a bound on the weighted second derivatives |
| [Regular intervals](fourth.tex) | Initial samples from the terminal intervals | Existence by continuation, agreement of the two free branches and a bound on the second derivative of the Hessian along each regular edge |
| [Hessian differences](gauge.tex) | The two bounds just obtained | The weighted Hessian and its first arclength derivative, with the constants used by the quadrature and signed boundary arguments |
| [Projection and joining](center.tex) | These local curves and [the angle estimates](interior.tex) | Agreement at the last mirror join, monotone profiles, positive second coordinates on the regular raw first-type feet, simple projected domains and a unique scalar corner branch throughout each domain |

On the regular edges the estimate concerns a curve of symmetric matrices. The matrix is the planar Hessian evaluated at the projected edge point. Its two parameter derivatives include the movement of this point. No estimate on every component of the third or fourth derivative in the open face is used. The earlier [shorter Hessian calculation](hessian.md) has a stronger input assumption and may be omitted from this route.

## Reproduction

Use a C++17 compiler supporting signed and unsigned 128-bit integers and Python 3.11 or newer. Run the following commands from the Kelvin root with assertions enabled. The programs are single-threaded. The fourth-order calculation is the longest step. To replay its four parts separately, use the option `--family` with `8`, `48`, `24` or `12`.

```sh
python3 -B investigations/interior/terminal.py
python3 -B investigations/interior/fourth.py
python3 -B investigations/interior/fourth.py --control
python3 -B investigations/interior/gauge.py
python3 -B investigations/interior/center.py
python3 -B investigations/interior/chord.py
```

The transcripts for the first five commands are [terminal](terminal.txt), [regular](fourth.txt), [signed control](differences.txt), [Hessian differences](gauge.txt) and [center](center.txt). The control compares the predicted signed second derivatives with independent differences of Hessians evaluated using only second-order graph formulas. All 132 tested entries overlap their predicted ranges. Reversing the signs makes 115 entries disjoint. This check is at selected points. The full run verifies 3,109 panels, including the straight axis and all three receivers on the free curve.

The [shared coefficient reader](../robin/check.py) verifies the pinned graph files, reconstructs the low modes by [rational calculations](../robin/modes.py) and streams outward dyadic intervals. The program also reads the coordinate knots and edge targets for compatibility. None of the new derivative or scalar-root checks uses the target signed intervals. The [original signed calculation](../robin/README.md) gives the file hashes, data provenance and conventions.

## The remaining distinction

The [spectral comparison](boundary.md) concerns a stationary solution within the specified material radius of these maps. Its hypotheses include the material charts, the prescribed pressure and volume conditions, regularity, symmetry and common traces. Its all-period conclusion also uses the [reconstruction](../rebuild/README.md) and the [directional proof](../../proofs/directions.md). The calculations here do not establish the nonlinear right inverse, existence of that solution, or global optimality in Kelvin's problem.
