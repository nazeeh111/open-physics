# Manuscripts

These are conventional AMS LaTeX research drafts. Each source ZIP contains one top-level manuscript and exactly its local inputs. Extract a ZIP into its own empty directory and run pdfLaTeX on the named file three times. The references are included. No custom class, shell escape, network access, generated bibliography or external drawing package is needed.

| Manuscript | PDF | Standalone source | Entry point |
| --- | --- | --- | --- |
| Collective stability and finite bounds for Kelvin’s problem | [Paper](../output/pdf/Collective-stability.pdf) | [LaTeX](arxiv/kelvin.zip) | [kelvin.tex](tex/kelvin.tex) |
| Detailed proofs of the model and smooth comparisons | [Companion](../output/pdf/Proof-companion.pdf) | [LaTeX](arxiv/companion.zip) | [companion.tex](appendix/companion.tex) |
| A tensor obstruction to spherical cells in Kelvin’s problem | [Paper](../investigations/stronger/tensor.pdf) | [LaTeX](arxiv/tensor.zip) | [tensor.tex](../investigations/stronger/tensor.tex) |
| A joint estimate for the tensor obstruction in Kelvin’s problem | [Paper](../investigations/stronger/joint.pdf) | [LaTeX](arxiv/joint.zip) | [joint.tex](../investigations/stronger/joint.tex) |
| Wall jumps and directional fluxes in Kelvin’s problem | [Paper](../investigations/stronger/prices.pdf) | [LaTeX](arxiv/prices.zip) | [prices.tex](../investigations/stronger/prices.tex) |
| Two neighbourhoods of a Kelvin partition without a length hypothesis | [Paper](../investigations/tubes/tubes.pdf) | [LaTeX](arxiv/tubes.zip) | [tubes.tex](../investigations/tubes/tubes.tex) |
| Boundary codes and separators for a finite Kelvin certificate | [Paper](../investigations/sparse/sparse.pdf) | [LaTeX](arxiv/sparse.zip) | [sparse.tex](../investigations/sparse/sparse.tex) |
| Hexagonal barrels force supercubic growth | [Paper](../investigations/adjacency/barrels.pdf) | [LaTeX](arxiv/barrels.zip) | [barrels.tex](../investigations/adjacency/barrels.tex) |
| A local test for A15 and bounds on dodecahedral contacts | [Paper](../investigations/adjacency/contacts.pdf) | [LaTeX](arxiv/contacts.zip) | [contacts.tex](../investigations/adjacency/contacts.tex) |
| Volume mixtures and finite bounds for the periodic Kelvin density | [Paper](../investigations/gap/gap.pdf) | [LaTeX](arxiv/gap.zip) | [gap.tex](../investigations/gap/gap.tex) |
| Volume correction after random rounding on periodic Kelvin graphs | [Paper](../investigations/gap/rate.pdf) | [LaTeX](arxiv/rate.zip) | [rate.tex](../investigations/gap/rate.tex) |
| A limitation of volume profiles in the periodic Kelvin comparison | [Paper](../investigations/gap/model.pdf) | [LaTeX](arxiv/model.zip) | [model.tex](../investigations/gap/model.tex) |
| Recovering the weld and controlling interior slopes in the Weaire–Phelan comparison | [Paper](../investigations/interior/interior.pdf) | [LaTeX](arxiv/interior.zip) | [interior.tex](../investigations/interior/interior.tex) |
| Paired wall estimates for Kelvin’s problem | [Paper](../investigations/stronger/paired.pdf) | [LaTeX](arxiv/paired.zip) | [paired.tex](../investigations/stronger/paired.tex) |
| A graded Kelvin partition and bounds from its triple curves | [Paper](../investigations/refinement/refinement.pdf) | [LaTeX](arxiv/refinement.zip) | [refinement.tex](../investigations/refinement/refinement.tex) |
| Signed edge terms in the Weaire–Phelan comparison | [Paper](../investigations/robin/robin.pdf) | [LaTeX](arxiv/robin.zip) | [robin.tex](../investigations/robin/robin.tex) |
| Chord probabilities and finite graph bounds for Kelvin’s problem | [Paper](../investigations/correlations/chords.pdf) | [LaTeX](arxiv/chords.zip) | [chords.tex](../investigations/correlations/chords.tex) |
| An exact volume penalty for the Kelvin problem | [Paper](../investigations/profile/profile.pdf) | [LaTeX](arxiv/profile.zip) | [profile.tex](../investigations/profile/profile.tex) |
| A test for a gap between periodic and unrestricted Kelvin densities | [Note](../investigations/profile/alternatives.pdf) | [LaTeX](arxiv/alternatives.zip) | [alternatives.tex](../investigations/profile/alternatives.tex) |
| Volume exchange and partial chambers in the Kelvin problem | [Paper](../investigations/profile/saturation.pdf) | [LaTeX](arxiv/saturation.zip) | [saturation.tex](../investigations/profile/saturation.tex) |
| Quadratic volume correction for periodic foams | [Paper](../investigations/profile/rounding.pdf) | [LaTeX](arxiv/rounding.zip) | [rounding.tex](../investigations/profile/rounding.tex) |
| Uniform pressure and volume estimates for Euclidean clusters | [Paper](../investigations/profile/uniform.pdf) | [LaTeX](arxiv/uniform.zip) | [uniform.tex](../investigations/profile/uniform.tex) |
| An exact two-sided penalty for periodic foams | [Paper](../investigations/profile/periodic.pdf) | [LaTeX](arxiv/periodic.zip) | [periodic.tex](../investigations/profile/periodic.tex) |
| A positive finite-range kernel for Kelvin’s problem | [Paper](../investigations/correlations/optimized/minimizers.pdf) | [LaTeX](arxiv/minimizers.zip) | [minimizers.tex](../investigations/correlations/optimized/minimizers.tex) |
| The linear rate for a positive Kelvin kernel | [Paper](../investigations/correlations/optimized/endpoint.pdf) | [LaTeX](arxiv/endpoint.zip) | [endpoint.tex](../investigations/correlations/optimized/endpoint.tex) |
| Two distances and an error certificate for Kelvin’s problem | [Paper](../investigations/sampling/sampling.pdf) | [LaTeX](arxiv/sampling.zip) | [sampling.tex](../investigations/sampling/sampling.tex) |

For the tightest area bounds here, see the [wall-jump estimate](../investigations/stronger/prices.pdf) for all partitions and the [graded construction](../investigations/refinement/refinement.pdf) for one explicit admissible foam. These improve the endpoints reported in the main article. The graded paper's lower estimates have additional constraints on junctions.

For the lower endpoint, read [the tensor argument](../investigations/stronger/tensor.pdf), [the joint estimate](../investigations/stronger/joint.pdf) and [the wall-jump estimate](../investigations/stronger/prices.pdf) in that order. The [two local comparisons](../investigations/tubes/tubes.pdf) concern neighborhoods of the explicit partition. Only one of them requires keeping the original film incidences.

For the finite search, start with [Two distances](../investigations/sampling/sampling.pdf). Its computable upper and lower formulas use the six-chord lemma and the rounding argument from [Chord probabilities](../investigations/correlations/chords.pdf). They also have a direct termination proof. The faster size estimate uses [the volume penalty](../investigations/profile/profile.pdf), [the positive kernel](../investigations/correlations/optimized/minimizers.pdf) and [the linear rate](../investigations/correlations/optimized/endpoint.pdf). The final section about cubes solves a discrete model at a particular mesh. [Boundary codes](../investigations/sparse/sparse.pdf) reduce the search time using the same endpoints. The [periodic graph papers](../investigations/gap/README.md) address the separate periodic infimum.

For periodicity, [the two-sided penalty](../investigations/profile/periodic.pdf) and [the capped problem](../investigations/profile/profile.pdf) concern two different infima. Neither result identifies the minimizer at unrestricted unit volumes. [The Euclidean cluster estimates](../investigations/profile/uniform.pdf) are valid in every dimension from two upwards.

From the research root, `python3 -B paper/build.py` generates the PDFs and ZIPs. The program compiles both the selected source files and a clean extraction of each ZIP and compares the resulting PDF bytes in the same environment. It accepts `PDFLATEX` as the path of the compiler. The local build used pdfTeX 1.40.29. A different TeX installation may change file hashes and pagination. The optional `python3 -B checks/book.py` requires `pypdf` and checks the delivered pages and correspondence of source ZIPs with the working tree.

The main paper proves the window approximation and the finite-cluster equivalence. Its numerical bounds are superseded by the papers identified above. Its statements about the smooth equilibrium are conditional. Read the [source audit](../references/jeong.md) and the [additional geometric checks](../investigations/geometry/README.md) with the companion. The volume-penalty paper treats capped minimizers. Its completion to exact volumes can increase individual diameters without a uniform bound. The volume-exchange notes give necessary conditions for a periodic gap and leave that gap undecided. The chord paper studies graph approximation and the obstruction to fitting ball overlaps together.

The [arXiv source guidance](https://info.arxiv.org/help/submit_tex.html) informed the packaging. These manuscripts have not been submitted to arXiv. Preparing a source archive does not imply endorsement, acceptance, independent peer review or verification of the mathematics.
