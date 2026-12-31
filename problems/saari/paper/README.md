# Two ways into the argument

| Read | Contents |
| --- | --- |
| [Constant inertia in space](inertia.pdf) · 26 pages | An illustrated introduction, a Newtonian near miss, independent restrictions for arbitrary body counts and the four-body proof strategy. [Text](inertia.md) |
| [Constant scalar inertia for four Newtonian bodies in space](saari-four.pdf) · 160 pages | The proposed proof for four arbitrary positive masses. [LaTeX](saari-four.tex) · [Source and 53 ancillary files](saari-four-source.zip) · [Proof map](../notes/geometry/README.md) |

The [verification guide](../VERIFY.md) separates exact checks, analytic steps and the statements that have Lean proofs. The general conjecture is open here for five or more bodies.

## Build the guide

Run the commands in this page from `problems/saari`. The guide uses ReportLab, Matplotlib and the certified frame data embedded in the standalone HTML viewer. [build.py](build.py) interprets the figure markers in the text and draws the charts directly from those data.

~~~sh
python3 -B paper/build.py
~~~

## Reproduce the long manuscript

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
