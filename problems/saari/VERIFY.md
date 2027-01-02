# Replaying the Saari results

Run commands from `problems/saari` unless a section says otherwise. Use Python 3.10 or newer with assertions enabled. The source checks produce their own values and fail on an unmet condition. Exit status zero establishes the specific checks in the selected group. The logical passage between checks in the [mathematical proof](notes/geometry/README.md) needs a separate review.

## A minimal independent experiment

~~~sh
python3 -B checks/jets/check.py
python3 -B checks/jets/crosscheck.py
python3 -B visualization/trajectory.py
~~~

These use only the standard library. The first encloses two exact roots, the second uses a separate dyadic implementation and the third regenerates the data in the viewer. The first 19 derivatives of inertia vanish in both examples. At order 20 the **Taylor coefficients** have opposite signs. For the increasing solution, check strict growth of inertia, strict decrease of the 1–3 distance and nonzero oriented volume for positive time through 2. Read the [proof of the enclosures](checks/jets/finite-jets.md) for the distinction between isolated roots, families and continuous-time integration.

## Lean 4

Use the [pinned project and replay instructions](lean/README.md). The ordinary build checks module boundaries. The final command puts the sources into one file and checks it again against Mathlib without importing compiled Saari modules. Compare the [axiom report](lean/axioms.txt). The report covers 30 project files and 91 declarations. Its three axioms are `propext`, `Classical.choice` and `Quot.sound`.

The finite derivative theorem gives existence of a cutoff. The value computed by [bounds.py](checks/contact/bounds.py) comes from the separate [multiplicity argument](notes/contact.md). The algebraic exclusions in the spatial four-body proposal are outside the Lean library.

## Fixed affine relations and complex forces

~~~sh
python3 -B notes/affine/check_lines.py
python3 -B notes/affine/check_five.py
python3 -B notes/affine/check_stress.py
python3 -B visualization/six.py
python3 -B paper/affine.py --check
~~~

The [first test](notes/affine/fixed-affine.md) checks 385 and 280 distinct intersection directions and all planes containing at least three of them. The [second](notes/affine/five.md) checks the algebraic obstructions for three specified five-body templates. The [third](notes/affine/spatial-forces.md) gives five ranks of 21, 17, 17, 17 and 17 at two mass choices over prime fields. These are exact algebraic calculations.

The [six-body test](notes/affine/six.md) certifies a positive solution of four linear mass equations, six pivots in the rank test, two Taylor coefficients, separation, the signs of two observables and all 66 records. The exact initial zeros are proved in the note. [Render and compare](visualization/README.md#predicting-the-fourth-body) the GIF separately. The final command checks the [paper and source archive](paper/README.md#reproduce-the-affine-relations-paper). The ordinary Lean build includes the [individual rank criterion](lean/Saari/AffineTest.lean). The generic classifications remain mathematical arguments for review.

## Four derivatives of every distance

The [Lean test](lean/Acceptance.lean) is named `Saari.Mechanics.Acceptance.four_distance_derivatives`. Its inputs include the Newtonian solution and the vanishing of the first four ordinary derivatives of every squared distance at one interior time. It gives a single angular velocity vector on the original time interval. It takes no assumption about scalar inertia.

To isolate this result, unpack [shape-source.zip](paper/shape-source.zip) and run these commands from the extracted `anc/lean` directory with elan and Lake. The archive has the 11 required Lean modules, the input file `Verify.lean` and pinned dependency metadata.

~~~sh
lake exe cache get
lake build Saari.DistanceDerivatives
lake env lean -DwarningAsError=true Verify.lean
~~~

For the [three-body example](notes/continuation/triangle.md), run the following from `problems/saari`. The first two commands also work in the extracted `anc` directory and use only standard Python. The renderer needs Pillow and Matplotlib. To regenerate the GIF in the archive directory, omit `--check`.

~~~sh
python3 -B notes/continuation/check_four.py
python3 -B visualization/three.py
python3 -B visualization/render_three.py --check
python3 -B paper/shape.py --check
~~~

The first program calculates the exact four-derivative example and tests the two coefficients in the proof for a tilted state. The second proves strict signs between frames and checks all 81 samples. The third compares all pixels and durations. The last compares the paper and its 21 archive entries with project sources. The [proof map](notes/continuation/README.md) separates the real-time criterion from the quantitative, complex and frequency arguments.

## The 32nd derivative

The [observation paper](paper/observation.pdf) includes exact checks of the two constructions, the local inverse and the transverse estimates. Begin with these standard-library calculations.

~~~sh
python3 -B checks/contact/resonance.py
python3 -B checks/contact/inclinations.py
python3 -B notes/check_observability.py
python3 -B notes/check_observability.py --prime 1000033 1 2 3 4 5
python3 -B notes/check_singular.py
python3 -B notes/check_transverse.py
python3 -B paper/observation.py --check
~~~

The first two tests check formulas in the limiting equations. The next two use rational states of the full problem to prove ranks at fixed and unknown masses. The central test compares the exact Taylor expansion at eight sets of initial data. The last mathematical test checks algebra on ordered lists, including 2,145 triples. The universal statements use the arguments in the paper.

The following longer runs certify actual Newtonian data. Each starts from the indicated [rational box](checks/contact/turning.md). The column $d$ gives the order of the first nonzero derivative and the sign refers to that derivative. The final column records the two square blocks of the observation Jacobian tested at fixed masses. The collinear calculations do not assert that rank.

| Input | $d$ | Sign | Ranks |
| --- | --- | --- | --- |
| [line6](checks/contact/line6.json) | 24 | negative | |
| [line6wide](checks/contact/line6wide.json) | 24 | negative | |
| [line7](checks/contact/line7.json) | 30 | positive | |
| [space6](checks/contact/space6.json) | 26 | positive | 13 and 14 |
| [space7](checks/contact/space7.json) | 32 | negative | 16 and 17 |

~~~sh
python3 -B checks/contact/turning.py line6
python3 -B checks/contact/turning.py line6wide
python3 -B checks/contact/turning.py line7
python3 -B checks/contact/turning.py space6
python3 -B checks/contact/turning.py space7
~~~

Wait for both Cartesian ranks on a spatial run. The first PASS covers only the interval root, separation, motion and first change. To split a large run use the three alternatives `--part jet`, `--part odd` and `--part even`. To repeat the search as well, add `--find` followed by a new output filename. This uses decimal iterations to propose a box and then checks it with integer intervals. It refuses to replace existing data. The [paper build guide](paper/README.md) describes a clean rebuild.

## Ordered masses and two exact rotations

The [paper](paper/hierarchy.pdf) has an [independent source bundle](paper/hierarchy-source.zip). Its [proof guide](notes/restricted/README.md) distinguishes the test-particle and positive-mass statements.

~~~sh
python3 -B notes/restricted/sites.py --search
python3 -B notes/check_collinear.py
python3 -B notes/restricted/check_restricted.py
python3 -B paper/hierarchy.py --check
~~~

Only the third command needs SymPy. The first regenerates the centers of two boxes and proves a unique zero of the fixed-direction rotating equations in each by integer interval bounds. It uses the torque identity to recover the last equation. The second checks 18 ordered mass lists by rational spectral enclosures. The third checks the algebra in the two spatial proofs, including two scalar equations about a moving center. The last checks the TeX and the nine members of the paper archive. For an independent clean PDF build see [the paper instructions](paper/README.md).

These two rotations have **exactly constant inertia**. The [animation tests](visualization/README.md) also check the forces on the rounded coordinates independently. The thresholds for the general ordered-mass results are qualitative, and the proofs are outside the Lean library apart from eight specific algebraic implications.

## Five and seven bodies with changing inertia

The [contact manuscript](paper/contact.pdf) has a separate bundle with the two data boxes, their interval checkers and the tests for the analytic arguments. From `problems/saari`, run

~~~sh
python3 -B checks/contact/zero.py
python3 -B checks/contact/encounter.py
python3 -B checks/contact/legendre.py
python3 -B notes/check_gradient.py
~~~

These use the Python standard library. The first two take longer because they enclose the full Jacobian by interval arithmetic. Read [the certificates](checks/contact/README.md) for their scope. The five-body test verifies the tube inequalities for the entire interval through 1/500 as well as the local derivatives and zero angular momentum. The seven-body test is local. The last two scripts check representative instances. Their all-body-count statements rely on the mathematical proofs.

## Four-body manuscript

The symbolic calculations require SymPy and its dependencies. The largest projection compiles C++17 programs using `c++` or the executable named by `CXX`. Use a writable temporary directory. The original exact runs used Python 3.14 and a SymPy build identifying itself as 1.15.0.dev. Different versions can change the order of output, timings and expression formatting.

~~~sh
python3 -B verify.py --list
python3 -B verify.py boundary curves projection
python3 -B notes/geometry/check_units.py
~~~

Read the [case map](notes/geometry/README.md) before interpreting the outputs. The first two calculation groups check formulas and eliminations at complex boundary points. The third reconstructs a degree-1,500 resultant using 205 primes, treats the exceptional fibers and tests separation of projected shapes by their normalized mass product. The [proof of the projection](notes/geometry/rank-separation.md) explains why the modular nonvanishing tests have implications in characteristic zero. The additional units check exercises the normalization of the two inner modes.

For a second calculation of parts of the largest projection, run the following in place of the projection group. It rebuilds the same input equations, adds determinant and pseudo-remainder checks and tests the slopes modulo a different prime. It does not independently derive the input equations from Newton’s law.

~~~sh
cd notes/geometry
python3 -B crosscheck_rank.py
~~~

The [source archive](paper/saari-four-source.zip) also permits a limited replay without a clone. Extract it, change into the extracted `anc` directory and run `python3 -B verify.py boundary curves projection`. The archive contains the calculations for the technical manuscript. The viewer, other experiments, Lean project and guide are available in the repository.

## Calculation groups in the original driver

From `problems/saari`, use `python3 -B verify.py` for the five standard groups, or `python3 -B verify.py all` for all six. The first run includes 41 commands and the second includes 52. The checks for the contact and ordered-mass papers above are separate. Each group can be run individually, including on a machine where the most expensive run must be deferred.

| Group | Commands | What to inspect |
| --- | ---: | --- |
| `mechanics` | 6 | Multiplicity bound, [longer shell](checks/shell/shell128.md), auxiliary identities and examples for cluster limits |
| `jets` | 5 | Isolated initial states, mass families, independent dyadic enclosures, rejection tests and viewer data |
| `boundary` | 13 | Higher-dimensional collision and infinity arguments, including paths, incidence and the null conic |
| `curves` | 16 | Leading coefficients, resonances, exceptional mass and repeated-length cases |
| `projection` | 1 | Five separation tests for the singular inner force |
| `comparisons` | 11 | Earlier specializations and alternative calculations, included for comparison |

A sampled identity test checks only the indicated inputs. A symbolic identity or an exact resultant has the scope justified by its hypotheses. Neither verifies omitted mathematical implications.

## Additional checks

- [Paper builds](paper/README.md) include an archive extraction, a clean TeX build and a comparison with the supplied PDF.
- [Viewer and film](visualization/README.md) describe the frame accuracy and rendering dependencies. A floating-point DOP853 integration is a diagnostic.
- [Discovery searches](checks/search/SEARCH.md) give the C++ and Python runs used to find candidates. The integer certificates use the stored boxes directly and have no dependency on the optimizer.
- `python3 -B check_links.py` checks local Markdown destinations and paired math delimiters in the project.
