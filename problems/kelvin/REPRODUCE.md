# Reproducing Kelvin Atlas

[Return to the investigation](README.md) · [AMS manuscripts and source ZIPs](paper/README.md) · [Verification record](reviews/README.md)

Run from a writable extraction of the research ZIP or from `problems/kelvin/`. Keep one copy pristine. Several discovery programs deliberately overwrite data in their working copy. The replay uses the distributed coefficients and does not run a solver.

## The strongest estimate here

Use Python 3.11 or newer, assertions enabled and a C++17 compiler with 128-bit integers. Run these commands from the project root.

```sh
python3 -B investigations/transportclock/verify.py
python3 -B investigations/transportclock/free.py
python3 -B investigations/transportclock/cost.py
python3 -B investigations/assignment/check.py
python3 -B investigations/layercheck/certify.py
python3 -B investigations/layercheck/certify.py --free
python3 -B investigations/transportclock/gain.py
```

The [table guide](investigations/transportclock/README.md) links the individual transcripts and the two search programs. The last command combines conservative decimal inputs. It does not execute its prerequisites. The first numerical proof yields **5.180205**. The [independent integration](investigations/layercheck/README.md) strengthens the conclusion to **5.180253**. The actual area factor is needed in both cases. For the earlier rule using a growing radius, run `python3 -B investigations/multiscore/quantile.py` and compare the [quantile transcript](investigations/multiscore/quantile.txt).

The [high-dimensional estimates](investigations/rays/README.md) have analytic proofs. The sampling diagnostic uses NumPy and is independent of the proofs. The joint replay and its saved timing below cover the original arithmetic groups. These newer calculations are run separately.

## Earlier unrestricted lower estimates

The following sequence is independent of the older joint replay. Use Python 3.11 or newer with assertions enabled and no third-party dependencies.

```sh
python3 -B investigations/gaussian/clock.py
python3 -B investigations/checkclock/verify.py
python3 -B investigations/offsets/check.py
python3 -B investigations/offsets/residual.py
python3 -B investigations/invariants/packing.py
python3 -B investigations/invariants/radial.py
python3 -B investigations/invariants/curvature.py
```

The first two check the [original score](investigations/gaussian/README.md) at nearby scales. The next two give [stronger scores](investigations/offsets/README.md), with lower endpoints 5.111022366888 and 5.111225676158. The last three establish the constants for the [geometric gain](investigations/invariants/README.md). Compare their concatenated output to [verification.txt](investigations/invariants/verification.txt). The paper proves how they combine to give a full perimeter density above 5.111525.

For the separate [cubic flux estimate](investigations/cubic/README.md) use the three scripts in that folder. The [exterior estimate](investigations/gaussian/outside.pdf) uses the heavy-label score with the cost of a single exterior included.

## Independent placement in each observation ball

The [local comparison](investigations/patchfields/README.md) uses the graded reference with the exact volume correction. Compare both reconstructions of the list of vectors and the radial calculation with their own transcripts. The radial calculation uses NumPy with bounded signed integer arithmetic.

~~~sh
python3 -B investigations/patchfields/verify.py 12 investigations/patchfields/fields12.xz
python3 -I -B investigations/patchfields/independent.py 12 investigations/patchfields/fields12.xz
./run investigations/roundwindow/radial.py
~~~

The [linear estimate for defects](investigations/orientation/README.md) is a separate mathematical argument. Its application to a smooth Weaire–Phelan reference requires the inputs listed there.

## Geometry and alternative arrangements

For the [new reference charts](investigations/interior/construction.md) the long computation is `python3 -B investigations/interior/fourth.py`. Use `--control` for a shorter signed derivative test and run `python3 -B investigations/interior/center.py` for the scalar branches and joins. These checks construct a reference under the specified rules. The stationary solution remains a separate input.

The [insertion comparison](investigations/partialsearch/README.md) covers four integer checks, a numerical search on 338,253 parameter choices, and a second calculation at seven selected parameter values. The [upper limit on the Gaussian ball score](investigations/adaptive/README.md) is checked by `python3 -B investigations/adaptive/ceiling.py`. This limit concerns the sampling argument.

See the [boundary comparison](investigations/interior/boundary.md) for the required coefficient files, compiler and sequence of replays. Run `python3 -B investigations/interior/terminal.py` to check the 399 panels at the ends of the edges against [terminal.txt](investigations/interior/terminal.txt). Run `python3 -B investigations/interior/gauge.py` to compare the regular-edge calculation against [gauge.txt](investigations/interior/gauge.txt). These still require the analytic assumptions of their papers.

The [dodecagon study](investigations/alternates/README.md) includes the archived curved partitions, a second integration and the lifted neighborhood counts. Separate replays cover [contact rigidity](investigations/contactnets/README.md), [the seven-point graph bound](investigations/graphdual/README.md) and [radial excision](investigations/geogap/README.md).

## Arithmetic replay

Use Python 3.11 or newer with assertions enabled and `PYTHONOPTIMIZE` unset. The reference run used CPython 3.14.7. For the smooth comparison also supply `c++` with C++17 and signed `__int128`, for example Apple Clang or GCC. Set `CXX` to an alternate compiler executable if needed. These checks use no network, external optimizer or numerical packages.

```sh
python3 -B verify.py --hashes
python3 -B verify.py
```

The first command verifies the [manifest](MANIFEST.sha256) for the individual files. The second replays the arithmetic. The recorded [joint run](results/replay.txt) took about 3½ hours under contention. The times of independent runs will vary. The checker stops on a failed assertion, process error or unexpected reference transcript. A pivot, diagnostic or output difference between platforms needs investigation before accepting a replay.

| Command after `python3 -B verify.py` | What runs |
| --- | --- |
| `--group data` | Simulation ledgers, sample windows, fitted cycle tests and rejection of intentionally damaged inputs |
| `--group bounds` | Contact and angular estimates plus the two curved constructions |
| `--group models` | Plane-faced and curved finite models, changes of lattice, assembly and layers |
| `--group smooth` | Primitive, doubled and axial comparisons followed by the full frequency calculation |
| `--group zone` | Only the additional outer and radial checks, assuming earlier inputs |

## Newer comparisons

The original joint run above uses the earlier partition. The following checks cover later results. Start with the [global tensor bound](investigations/stronger/tensor.pdf). Its short rational calculation needs only Python’s standard library. Then follow the [joint estimate](investigations/stronger/joint.pdf) and [wall-jump comparison](investigations/stronger/prices.pdf). The last gives the strongest lower bound of these three. The sampling tables above go further. Their checks verify numerical inequalities. The three analytic arguments are also needed. Compare the outputs with the [tensor](investigations/stronger/tensor.txt), [joint](investigations/stronger/joint.txt) and [wall-jump](investigations/stronger/prices.txt) transcripts.

```sh
python3 -B investigations/stronger/tensor.py
python3 -B investigations/stronger/joint.py
python3 -B investigations/stronger/prices.py
python3 -B checks/extended.py
```

The last command runs the graph, tilt, geometric and control checks, including the compiler test of the interval primitives. Use `python3 -B checks/extended.py --long` to include the five curved competitors, an independent check of four of them, the radial tilt computation and the 8,192-interval sweeps.

For the [exposed-cluster estimate](investigations/stronger/README.md) and [graded construction](investigations/refinement/README.md) with its fixed and moving curve comparisons, use the following commands. The two area checks read the same integers, then use different geometric and integration procedures.

```sh
mkdir -p .scratch/stronger
c++ -O2 -std=c++17 investigations/stronger/caps.cpp -o .scratch/stronger/caps
.scratch/stronger/caps
python3 -B investigations/stronger/endpoint.py --radial
python3 -B proofs/curved.py investigations/refinement/graded66.json 8
python3 -B investigations/refinement/audit.py
python3 -B investigations/refinement/dual.py
python3 -B investigations/refinement/junctions.py
python3 -B investigations/tubes/labels.py
python3 -B investigations/tubes/collapse.py
```

The last two commands test separate [neighborhoods without a bound on curve length](investigations/tubes/README.md). One tracks volume assigned to old chambers. The second allows arbitrary film interiors with a signed boundary condition.

For the [restricted search family](investigations/sparse/README.md), [pooling of periodic pieces](investigations/gap/README.md) and [combinatorial assembly rules](investigations/adjacency/README.md), run

```sh
python3 -B investigations/sparse/check.py
python3 -B investigations/gap/check.py
python3 -B investigations/adjacency/check.py
```

The [sparse examples](investigations/sparse/replay.txt) and [pooling examples](investigations/gap/results.txt) exercise small instances. Neither executes the general search at high accuracy. The [assembly replay](investigations/adjacency/replay.txt) compares digests for the eight-cell bundle. The accompanying note gives a separate entry-by-entry command with the upstream files.

For the conditional comparison start with the [signed edge calculation](investigations/robin/README.md), then [reconstruct the triangle bounds](investigations/rebuild/README.md) while withholding the original triangle and speed tables. These tests have separate inputs and can run independently.

```sh
python3 -B investigations/robin/check.py --all --speeds
python3 -B investigations/rebuild/replay.py --control --challenge \
  --surrogate references/s20v2_a15_rect48_y3reg_surrogate.json \
  --bulk references/c1_bulk_cert.json
```

To use the corrected junction coordinate instead, run `python3 -B investigations/interior/chord.py`. Its output should match the [signed coefficient transcript](investigations/interior/chord.txt) below the command line. The archived speed columns in the old coordinates are outside this check. See [the retained hypotheses](investigations/interior/README.md).

### Follow the earlier exact result

```sh
python3 -B proofs/curved.py results/fans64.json 8
```

The [reference transcript](results/curved64.txt) reports the volume correction, seam count, lower bounds on cone triple products and two integer numerators. Divide the endpoints by 4,000,000,000,000,000,000. This is full area, the sum over all cells divided by eight. [The proof](proofs/witness.md) explains why the corrected patches cover space. The displayed atlas mesh only approximates the exact patches.

The [second integration](checks/area.md) runs separately from the joint replay. Run `python3 -B checks/box_quadrature.py` and `python3 -B checks/area_independent.py` to test the known integrals and verify the degree-six surface with a moment rule whose arithmetic error is bounded rationally. See the [independent transcript](results/area-independent.txt) and [scalar Lean lemma](formal/Reciprocal.lean).

### Follow a conditional result

```sh
python3 -B proofs/grid_boxes.py
python3 -B verify.py --group smooth
```

Read [the source audit](references/jeong.md), [doubled comparison](proofs/double.md), [long waves](proofs/acoustic.md), [axial argument](proofs/axis.md), [outer cube](proofs/zone.md) and [resolved directions](proofs/directions.md) alongside these checks. In particular the outer output concatenates [local quantities](results/grid-local.txt) with [the node transcript](results/grid.txt). The [radial output](results/radial.txt) is an integer lower-matrix calculation. The [uniform estimate](proofs/strain_uniform.md), [change of topology](proofs/selection.md) and [affine extension](proofs/affine.md) are mathematical arguments. They are outside the arithmetic replay.

## Additional checks for the later results

The original joint replay predates the strengthened contact comparison, the finite-graph theorem and the later local calculations. Run the following checks as well. The recorded values are under [results](results). The geometric certificates in the last row of the list are consistency checks on external data.

```sh
python3 -B proofs/tilt.py
python3 -B proofs/cluster.py
python3 -B investigations/correlations/verify.py
python3 -B investigations/correlations/sharp.py
python3 -B investigations/defects/certify.py
python3 -B checks/bridge.py
python3 -B investigations/geometry/check.py
```

For the [cubic search](investigations/lattices/README.md), follow its [replay instructions](investigations/lattices/REPLAY.md). These include the rational 40-cell construction, the two interval proofs on the allowed tilts and the floating-point film comparisons. The latter record one rejected step.

The radial test reads [four arrays](proofs/shell.json) selected by a numerical search. It validates the entire interval of radii and both angular variables by integer bounds. The [finite-cluster calculation](proofs/cluster.py) assumes the rational radial integral from that run. Independent inspection of the underlying transport and density theorems is recorded in [the source check](investigations/sources/audit.md). For the [graph argument](investigations/correlations/README.md), the test includes a cubic grid and an A15 instance with 4,096 sites. This checks the finite examples, without computing a globally optimal graph at high resolution.

Four optional numerical checks use the packages in `requirements.txt`. Run `./run checks/star_diagnostic.py`, `./run checks/film_diagnostic.py`, `./run checks/incidence.py` and `./run investigations/defects/crosscheck.py`. These compare the coefficients in a skew repeat, integrate the quadratic films independently, reconstruct marked junctions and check 748 internal facets while rejecting ten damaged records.

## Discovery experiments

These sections require a separate working copy. Numerical candidates do not alter the area claim until the reconstructed input passes exact verification. Hardware, linear algebra libraries, timings, eigensolver choices and least-squares fits can change floating-point output. Use an environment with the optional packages in [requirements.txt](requirements.txt). The original discovery run used Python 3.12.16. The `run` wrapper selects single-threaded kernels, sets `PYTHONPATH` and keeps intermediate states in `.scratch`.

```sh
export KELVIN_PYTHON="$(command -v python3)"
./run src/film.py 1,1 2,1 3,1 4,1 4,2 4,4 6,2 6,3 6,4
./run src/emit.py 6 4 .scratch/rounded64.json
python3 -B src/weld.py .scratch/rounded64.json .scratch/new64.json
python3 -B proofs/curved.py .scratch/new64.json 8
```

A pair gives the polynomial degree and the number of subdivisions per fan edge. The 6,4 model has 4,416 patches. Rounding the controls separately can break a shared edge. The welding step makes common controls agree exactly, after which the verifier computes a symmetry-preserving volume correction.

To repeat the proposal stage for the radial loss estimate, use `./run src/shell_search.py .66 10 abce .scratch/profiles.json`. This numerical program selects four candidate profiles. The [integer verification](proofs/tilt.py) uses the archived profiles in `proofs/shell.json`. Changes to numerical optimization may produce different proposals.

To regenerate local model certificates, first create the 2,1 film state above. In the working copy run

```sh
./run src/flat.py
./run src/seed.py
python3 -B proofs/certificate.py
python3 -B proofs/strain.py
./run src/fit_transfers.py
./run src/qexport.py .scratch/t2.npz
python3 -B proofs/equilibrium.py
python3 -B proofs/quadratic.py
```

The wave and strip ledgers resume by key. For a fresh experiment, first move the corresponding ledgers into a backup directory within your working copy. The wave probe seed is 289. The first three commands use the relevant film states. The campaign can also use an alternate destination. The learning scripts expect `results/stacks.jsonl`.

```sh
./run src/spectrum.py 2 1 12 20
./run src/spectrum.py 4 1 8 8
./run src/spectrum.py 4 2
./run src/campaign.py
./run src/learn.py
./run src/quotient.py
./run src/binary.py
```

To see a conservative lower comparison fail at the axial phase, run `./run src/continuum_test.py .15 2` in a fresh working copy. Negative directions of that loose estimate say nothing decisive about the sign of the true second variation. See [the refined trace bound](proofs/double.md) for how the failure informed the next calculation. Exploratory scripts in `src` record the stages of the search. The separate `proofs` scripts decide the finite inequalities.

## Lean

[Layers.lean](formal/Layers.lean) proves conservation, signed chord inequalities, a mixed-deficit comparison and the conditional numerical conclusions using the first set of lower integrals. To verify both actual integer arrays, use the short Python replay at the end of that file with the pinned `lean` executable on the path. Compare the [complete table transcript](results/lean-layers.txt). The table proofs use kernel reduction and no axioms. The mathematical estimates for the integrals remain separate inputs.

From `formal/` run `lean -DwarningAsError=true Wall.lean` to check the sharp cubic wall coefficient in adapted coordinates, including failure for smaller constants. The [axiom report](results/lean-wall.txt) records the resulting dependencies.

The [formal directory](formal) pins Lean 4.35.0 and mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. With the pinned dependencies available, run `lake build` inside `formal`. See the recorded [basic](results/lean.txt) and [collective](results/lean-collective.txt) axiom lists. The [reciprocal lemma](results/lean-reciprocal.txt) checks one discarded integration approach. [Chords.lean](formal/Chords.lean) uses only the Lean distribution. From `formal/` run `lean -DwarningAsError=true Chords.lean` to check the six-chord implication and the classification of linear bounds on those seven points. Its [transcript](results/lean-chords.txt) records the axiom dependencies. The formal work covers individual algebraic implications. The geometry, regularity, external theorems and full numerical certification remain outside Lean.

## Atlas and cover

The offline atlas includes the data, typefaces, WebGL renderer and a CPU fallback. `python3 -B visual/build.py` rebuilds the HTML file. In a separate working copy regenerate the payloads first with `./run visual/prepare.py`, `python3 -B visual/layer_data.py` and `./run visual/long.py` if desired. Use the film states above. To refresh the graded geometry alone run `./run visual/prepare.py --geometry` with NumPy and SciPy. To rebuild the parallel and crossed controls use `python3 -B visual/crossings.py`. Then rebuild the HTML.

For the optional JavaScript checks, provide Node with `@napi-rs/canvas` 0.1.100. The wide cover and page contact sheets also use `sharp` 0.35.6. Resolve them locally with Node’s standard module lookup or `NODE_PATH`. The cover renders the actual triangulated model with a C++17 program. The tests run against the built HTML with a DOM adapter and CPU rendering. They do not test an end-user browser or GPU.

```sh
mkdir -p .scratch
python3 -B visual/build.py
node checks/atlas.cjs
node checks/render.cjs
node visual/share.cjs
```

Run `python3 -B visual/site.py` after building the offline version to create the static web version in `.scratch/atlas-site`. Only the HTML, cover and static-site marker are used on GitHub Pages. No network service is required for the offline file.

Run `python3 -B package.py` to build the two downloads from the explicit distribution list. The manifest covers individual files and the small atlas ZIP. It excludes itself and the enclosing research ZIP.

## Provenance

The [Jeong audit](references/jeong.md) identifies the pinned data and geometry assumptions. Jeong's original license notices are in `references` and the IBM Plex licenses in `visual/fonts`. The replay uses no Jeong implementation. [The verification record](reviews/README.md) distinguishes separate automated derivations from reruns of the same code. The project is an AI-assisted research draft.
