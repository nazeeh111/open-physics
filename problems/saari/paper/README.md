# Papers on constant inertia

| Read | Contents |
| --- | --- |
| [Constant inertia in space](inertia.pdf) · 26 pages | An illustrated introduction, a Newtonian near miss, independent restrictions for arbitrary body counts and the four-body proof strategy. [Text](inertia.md) |
| [Which shapes can gravity deform affinely?](affine.pdf) · 29 pages | Generic templates from five bodies on, a one-point rank test and complex force cancellation. [LaTeX](affine.tex) · [Source, Lean and checks](affine-source.zip) · [Film](../visualization/six.gif) |
| [How slowly can a Newtonian system change shape?](shape.pdf) · 25 pages | A sharp test of rigid rotation at one instant, a three-body example and complex-time bounds. [LaTeX](shape.tex) · [Source, Lean and checks](shape-source.zip) · [Film](../visualization/three.gif) |
| [What the moment of inertia reveals about a Newtonian orbit](observation.pdf) · 34 pages | Generic local recovery, seven bodies with 31 zero derivatives, low-rank restrictions and bounds at a collinear instant. [LaTeX](observation.tex) · [Source and checks](observation-source.zip) · [Certificates](../checks/contact/turning.md) |
| [Constant inertia with successively smaller masses in space](hierarchy.pdf) · 46 pages | A proposed rigidity theorem with sharp counts, a velocity bound for arbitrary masses, and two exact rotating examples. [LaTeX](hierarchy.tex) · [Source and checks](hierarchy-source.zip) · [Proof guide](../notes/restricted/README.md) |
| [Long contact and force bounds for the Newtonian moment of inertia](contact.pdf) · 21 pages | Independent results for arbitrary body counts, certified five- and seven-body states and a Lean theorem for tight groups. [LaTeX](contact.tex) · [Source and calculations](contact-source.zip) |
| [Constant scalar inertia for four Newtonian bodies in space](saari-four.pdf) · 160 pages | The proposed proof for four arbitrary positive masses. [LaTeX](saari-four.tex) · [Source and 53 ancillary files](saari-four-source.zip) · [Proof map](../notes/geometry/README.md) |

The [verification guide](../VERIFY.md) separates exact checks, analytic steps and the statements that have Lean proofs. The general conjecture is open here for five or more bodies.

## Build the guide

Run the commands in this page from `problems/saari`. The guide uses ReportLab, Matplotlib and the certified frame data embedded in the standalone HTML viewer. [build.py](build.py) interprets the figure markers in the text and draws the charts directly from those data.

~~~sh
python3 -B paper/build.py
~~~

## Reproduce the affine relations paper

Run from `problems/saari`. [The builder](affine.py) draws the three opening frames from the interval-certified six-body example. The archive has 21 members, including standalone TeX, the numerical and geometric certificates, nine Lean modules, the pinned Lake files and the downstream theorem `affine_rank`.

~~~sh
python3 -B paper/affine.py --check
python3 -B paper/affine.py --clean
~~~

The first command compares the notes and the archive. The second also compiles in an empty directory and compares against the supplied PDF. Use pdfLaTeX and TeX Live 2026 for the byte comparison. To replay just this paper's formal result, extract the ZIP and run from `anc/lean`.

~~~sh
lake exe cache get
lake build Saari.AffineTest
lake env lean -DwarningAsError=true Verify.lean
~~~

The [verification guide](../VERIFY.md#fixed-affine-relations-and-complex-forces) lists the finite checks. The generic proofs for five or more bodies and the bound on complex forces are separate from the formal rank test.

## Reproduce the shape paper

[shape.py](shape.py) assembles the proofs and draws three frames of the verified motion. Its archive contains 21 members including the standalone LaTeX, the 11 Lean modules needed by the single-instant criterion and a verification file with its physical statement. The [replay instructions](../VERIFY.md#four-derivatives-of-every-distance) cover the formal result and the sharp example.

~~~sh
python3 -B paper/shape.py --check
python3 -B paper/shape.py --clean
~~~

The second command builds the supplied TeX from the archive in a temporary directory and compares the PDF byte for byte. Use TeX Live 2026 and pdfLaTeX for the comparison. To regenerate the edition, run `python3 -B paper/shape.py --build paper/.tex-build/shape`.

## Reproduce the observation paper

[observation.py](observation.py) assembles the proofs and diagram. The archive contains standalone LaTeX and 17 ancillary files. These include the selected Lean source and pinned dependency files. From the extracted `anc` directory the commands in the [replay guide](../VERIFY.md#the-32nd-derivative) for the mathematical checks work without other project files.

~~~sh
python3 -B paper/observation.py --check
python3 -B paper/observation.py --clean
~~~

The second command recompiles directly from the archive with pdfLaTeX and compares the bytes with the supplied PDF. Use TeX Live 2026 for this comparison. Regenerate with `python3 -B paper/observation.py --build paper/.tex-build/observation`.

## Reproduce the paper on ordered masses

[hierarchy.py](hierarchy.py) assembles the mathematical notes, computes the diagram from the two certified examples and builds a self-contained LaTeX file. The first command compares the nine archived files to their sources. The second builds directly from the archive and compares the PDF byte for byte. The recorded build uses TeX Live 2026 and pdfLaTeX with shell escape disabled.

~~~sh
python3 -B paper/hierarchy.py --check
python3 -B paper/hierarchy.py --clean
~~~

Regenerate the edition with `python3 -B paper/hierarchy.py --build paper/.tex-build/hierarchy`. From the archive’s `anc/notes/restricted` directory run `python3 -B sites.py --search` with standard Python. See the [replay guide](../VERIFY.md) for the coefficient calculations, spectral test and Lean scope.

## Reproduce the long-contact manuscript

[contact.py](contact.py) assembles the notes, generates a diagram from the certified five-body box and packages its own calculations. The first command compares sources and archive entries. The second rebuilds the PDF from the archive in a clean temporary directory using pdfLaTeX.

~~~sh
python3 -B paper/contact.py --check
python3 -B paper/contact.py --clean
~~~

To regenerate this edition run `python3 -B paper/contact.py --build paper/.tex-build/contact`. The two interval checkers in the extracted `anc/checks/contact` directory use only standard Python. Run `zero.py` for five bodies and `encounter.py` for seven. See [the certificate notes](../checks/contact/README.md) for the mathematics.

## Reproduce the four-body manuscript

[technical.py](technical.py) assembles the [mathematical notes](../notes/geometry/README.md) in proof order and produces self-contained TeX. To check the TeX against the notes without running a typesetter, use the first command. The second extracts the source bundle to a temporary directory and builds the manuscript there.

~~~sh
python3 -B paper/technical.py --check
python3 -B paper/check_archive.py
~~~

The archive check compares every input with the corresponding source and runs pdfLaTeX three times with shell escape disabled. It rejects missing glyphs, overfull boxes, unresolved references and LaTeX warnings. The clean build using TeX Live 2026 matched the supplied PDF byte for byte. Other font or TeX versions may produce different bytes. The fixed build date and omitted trailer identifier reduce variation between clean builds.

To regenerate the TeX, PDF and archive after editing the source notes, run the following with a writable directory for intermediate files.

~~~sh
python3 -B paper/technical.py --build paper/.tex-build
~~~

The archive is self-contained for the manuscript. Its `anc` directory holds the Python driver and the geometry calculations. For a replay there, explicitly select `boundary curves projection` as described in [VERIFY.md](../VERIFY.md).
