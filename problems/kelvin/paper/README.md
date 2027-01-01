# Manuscripts

These are conventional AMS LaTeX research drafts. Each source ZIP contains one top-level manuscript and exactly its local inputs. Extract a ZIP into its own empty directory and run pdfLaTeX on the named file three times. The references are included. No custom class, shell escape, network access, generated bibliography or external drawing package is needed.

| Manuscript | PDF | Standalone source | Entry point |
| --- | --- | --- | --- |
| Collective stability and finite bounds for Kelvin’s problem | [Paper](../output/pdf/Collective-stability.pdf) | [LaTeX](arxiv/kelvin.zip) | [kelvin.tex](tex/kelvin.tex) |
| Detailed proofs of the model and smooth comparisons | [Companion](../output/pdf/Proof-companion.pdf) | [LaTeX](arxiv/companion.zip) | [companion.tex](appendix/companion.tex) |
| An exact volume penalty for the Kelvin problem | [Paper](../investigations/profile/profile.pdf) | [LaTeX](arxiv/profile.zip) | [profile.tex](../investigations/profile/profile.tex) |
| A test for a gap between periodic and unrestricted Kelvin densities | [Note](../investigations/profile/alternatives.pdf) | [LaTeX](arxiv/alternatives.zip) | [alternatives.tex](../investigations/profile/alternatives.tex) |

From the research root, `python3 -B paper/build.py` generates the PDFs and ZIPs. The program compiles both the selected source files and a clean extraction of each ZIP and compares the resulting PDF bytes in the same environment. It accepts `PDFLATEX` as the path of the compiler. The local build used pdfTeX 1.40.29. A different TeX installation may change file hashes and pagination. The optional `python3 -B checks/book.py` requires `pypdf` and checks the delivered pages and correspondence of source ZIPs with the working tree.

The main paper proves the finite approximation and cluster equivalence and gives the area bounds. Its statements about the smooth equilibrium are conditional. Read the [source audit](../references/jeong.md) and the [additional geometric checks](../investigations/geometry/README.md) with the companion. The volume-penalty paper treats capped minimizers. Its completion to exact volumes can increase individual diameters without a uniform bound. The final note gives necessary conditions for a periodic gap and leaves that gap undecided.

The [arXiv source guidance](https://info.arxiv.org/help/submit_tex.html) informed the packaging. These manuscripts have not been submitted to arXiv. Preparing a source archive does not imply endorsement, acceptance, independent peer review or verification of the mathematics.
