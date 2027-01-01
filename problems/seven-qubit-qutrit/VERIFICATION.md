# Verification record

The manuscript and the exact proof data travel together in [qutrit.tar.gz](paper/arxiv/qutrit.tar.gz). The [verification commands](checks/README.md) need no search cache. They abort on a failed check. Each checker uses the mathematical reduction specified in the [paper](paper/qutrit.pdf).

The [companion verification record](leakage/README.md#reproduction) covers a second paper and its six certificates. Its independent calculation checks all 2,880 lower coefficients and 166 upper coefficients. The original paper and the archive listed below are unchanged.

## Measurement bounds and their limits

The [eight-page article](measurements/measurements.pdf) and its [14-member archive](measurements/arxiv/measurements.tar.gz) were compared file by file. The extracted source compiled to the same PDF bytes twice. All eight pages, both figures, eight external references and 23 embedded fonts were checked. See the [commands](measurements/checks/README.md).

* The direct C++17 calculation covered all $2^{21}$ labelled graphs. A separate Python implementation built 1,044 permutation classes, weighted by automorphism counts. Both gave 1,351,132, 740,320 and 5,678 graphs for dimensions zero, one and two, plus 22 exceptions. Both checked the exceptional graph types.
* Integer and rational arithmetic checked the binary Sidon enumeration, all 210 six-edge graphs on five vertices, the four positive differences in the tail estimate, the enumerator identity and the Haar net inequalities. The extension to every local rotation is proved in the paper.

## Subspace tests and their limits

The [twelve-page supplement](flags/flags.pdf) and its [19-member archive](flags/arxiv/flags.tar.gz) were also compared file by file and rebuilt to identical PDF bytes. All pages, three diagrams, the table, six external references and 28 embedded fonts were checked. Run the [two bundled programs](flags/checks/README.md#coverage-and-verification).

* The verifier checked eleven physical inputs, including failed modular reduction, an inconclusive case and recovery from an eight-dimensional span. It rejected altered data and records. The command-line tests exercised inputs from a pipe and a file, resumption at index one and rejection of changed inputs.
* A separate calculation formed the 210 compressions on the recovered three-plane. The sole failure was Z on the leftmost qubit. The same program checked all 128 basis words against the 211 operators including identity and both pencil examples in exact arithmetic.
* The [Lean record](lean/README.md#three-linear-cuts) covers selected steps. All 694 registered declarations and eight new acceptance examples checked. The deliberately stronger lower bound seven failed. This does not certify the complete mathematical arguments in Lean.

The [handoff](HANDOFF.md) distinguishes these results from the numerical observations. The saved best frame was rescored for all 210 tests. Earlier degree-eight records were checked against the preserved checker and coefficient files. No new numerical start was counted.

## Reconstructing qutrit codes

The [paper](spaces/spaces.pdf) reconstructs all pair and full solutions in a given spin-invariant six-dimensional space. The mathematical procedure covers exterior nullity at most twelve. The [calculator](spaces/checks/README.md) guarantees a decision through ten and can settle some larger examples. The unrestricted problem remains open.

* The [22-file archive](spaces/arxiv/spaces.tar.gz) was extracted and compiled twice with identical PDF bytes. Visual inspection covered all 20 pages, eight figures and two tables. All 29 fonts are embedded. The PDF contains links to all 13 references.
* An [independent calculation](spaces/audit/identities.py) checks the 16,384 Pauli multipliers, four exact frames of real dimensions three through six, the spectrum on six computational vectors and the degree-four common divisor of 495 minors, 357 of them nonzero.
* The [controls](spaces/checks/controls.py) cover 16 input spaces and three spectral bounds. Both parsers reject ten malformed inputs. The [subspace](spaces/audit/verify.py) and [spectral](spaces/audit/gap.py) verifiers reject 50 changes to records or input bytes. One test retains a single bivector with four-dimensional spin-closed support. A separate example remains inconclusive in both programs.
* The [Lean module](lean/README.md#reconstructing-qutrit-codes) adds 22 theorems and eight applications. The acceptance run checked 675 declarations in 100 modules and reported only `propext`, `Classical.choice` and `Quot.sound`. A test with the opposite sign in the quartic identity was rejected. Lean coverage includes the rank-loss criterion and selected subsequent implications. It does not include the full reconstruction.

| Artifact | SHA256 |
| --- | --- |
| [Paper](spaces/spaces.pdf) | `0d35ab5d3cab6d6c3a31213c4f681096d92e608ff157d15670b20ab86d851b20` |
| [Source and checks](spaces/arxiv/spaces.tar.gz) | `a02b274a9d3ecce270c34cb6faa09cf4d0c87ce2ab9eea5ac3b120839b983c94` |

## Pair ranks and cuts

The [paper](cuts/cuts.pdf) gives two necessary conditions on any nonzero vector in the pair kernel. At least one pair has rank four. No choice of one row and one column supports all its amplitudes on a three-versus-four cut in any local product basis. The kernel could be zero. The existence of a code remains open.

* The [23-file archive](cuts/arxiv/cuts.tar.gz) was extracted and compiled. A second build reproduced all PDF bytes. Visual inspection covered all 22 pages, seven diagrams and two tables. All 29 fonts are embedded and all 13 references have links. Six project manuscripts are pinned to the same commit.
* [Integer elimination](cuts/checks/ranks.py) excluded all 285 finite cases. An independent [checker](cuts/audit/ranks.py) certified the 570 ranks using modular lower bounds and matching integer relations. The two records have SHA-256 `4bf84f916c61893a3d5c222f733a7323efa1ad3c1db92f49a887b3fd619057ca`. The [coefficient tests](cuts/audit/identities.py) cover all 64 three-site bracket entries, 192 four-site coefficients, 624 layer contributions and a four-term cancellation. A fixed-site example checks the need to restrict the row claims to active sites.
* The [span calculator](cuts/checks/span.py) and [independent verifier](cuts/audit/span.py) were tested on the entire ambient space, a 23-dimensional cut space, a moving example and a dense input after seven nonunitary local changes. The [controls](cuts/checks/controls.py) include altered certificates and malformed data. The two 128-by-three examples that each fail one Pauli equation are inconclusive under these separate tests of candidate missing vectors.
* The [Lean module](lean/README.md#pair-ranks-and-cuts) adds 13 theorems and six applications. The full acceptance run checked 653 declarations in 99 modules and reported only `propext`, `Classical.choice` and `Quot.sound`. It rejected the reversed sign in the quartic equation. The arbitrary-tensor reductions and full pair and cut theorems are outside the formal coverage.

| Artifact | SHA256 |
| --- | --- |
| [Paper](cuts/cuts.pdf) | `d2224e142d658c7e4c978f08d4494ffcc8333ec747911046bf3316aa5b0c2004` |
| [Source and checks](cuts/arxiv/cuts.tar.gz) | `bfcabf040489d5b4039047a60dc85aef56140f5535bf25edcb87924c2327246f` |

## Local fields and pair constraints

The [paper](fields/fields.pdf) proves a strict $1/40$ bound on the squared response after conditioning on a qubit. It also proves that a nonzero missing vector cannot have connected pair constraints and that a six-site component requires all six joining pairs to have rank four. The original code question remains open.

* The [source and checks](fields/arxiv/fields.tar.gz) contain 18 files. Rebuilding the extracted bundle reproduced all PDF bytes. Visual inspection covered all 15 pages, seven vector illustrations and one table. The PDF has 29 embedded fonts and 11 literature links.
* The two previously published inputs were checked against the cited revision. The [three-copy calculation](checks/three.py) again gave $A_2\le0.700711676$ and the [four axis inequalities](axes/checks/axes.py) passed.
* The [arithmetic checks](fields/audit/fields.py) verify the supporting line, all 361 ordered products on the 64 basis inputs, 630 contraction identities and ranks at two exceptional forms. The six-site rank increases from 57 to 58 on adjoining a collective raising field. Two product slices give neighborhood increments zero and one.
* The [graph test](fields/checks/graph.py) and [polynomial verifier](fields/audit/graph.py) agree on the 14 [controls](fields/checks/controls.py), including an eight-dimensional span with 330 sums. They rejected 74 faulty inputs or records. The programs also handled a 2,201-digit component under the standard decimal limit and checked a new complex basis of eight vectors with the distinguished site at position five, counting from zero. The two 128-by-three matrices failing exactly one error test remain inconclusive under this separate graph test.
* The [Lean module](lean/README.md#local-fields-and-pair-constraints) contributes 11 algebraic theorems and six independent applications. The full acceptance file checked 640 declarations across 98 modules, with only the three standard Lean axioms. The consumer rejected a threshold of $702/1000$ in place of $701/1000$. The operator and analytic reductions and the general graph theorem are outside the formal coverage.

| Artifact | SHA256 |
| --- | --- |
| [Paper](fields/fields.pdf) | `c0ee037a4703bd073b72d182fc526f24c47003d1732d36ad3a315b65f5696725` |
| [Source and checks](fields/arxiv/fields.tar.gz) | `fe7bd5d1e2de13b684a634cd1147a3cffe46337429508cfffd1588b8dbe84eb0` |

## Tensor border rank

The [paper](border/border.pdf) concerns the kernel of the pair operator. It proves a lower bound of four on the border rank of any nonzero missing direction. Its plane test applies to arbitrary complex combinations of the supplied generators. The existence of the seven-qubit code remains open.

* The [source bundle](border/arxiv/border.tar.gz) contains 18 members. Rebuilding from the extracted files reproduced the PDF byte for byte. All 16 pages were inspected, with seven vector illustrations, two tables, 26 embedded fonts and ten literature links.
* The [integer calculation](border/checks/limits.py) and [rational calculation](border/audit/ranks.py) agree on all 64 ordered records. They use different one-site matrices and test the seven exceptional containments by adjoining columns and deleting rows respectively. The seven printed rows agree with both. The ordered digest is `bc7cbea42b8827a322b12b93062c7dcb06a5159c3e0c69766e3b26575bb17ee4`.
* The [checker](border/checks/plane.py) and [independent verifier](border/audit/plane.py) agree on the examples of [pages 6 and 7](border/border.pdf#page=6). The rank-eight flattening has minor $-34,076,568$ on its first eight columns. The controls cover nonuniform complex entries, the common factor $(2+i)^{127}$, both weaker outputs and 39 rejections. The programs also agreed on a further triple with complex rational amplitudes. The verifier rejected a different input with the same displayed values.
* The [new Lean module](lean/README.md#tensor-border-rank) has 13 theorems and six independent applications. The acceptance run checked 629 declarations across 97 modules and found only the three standard Lean axioms. A mutation requiring the weighted square to be zero was rejected. Some analytic, operator and finite rank arguments remain outside Lean.

| Artifact | SHA256 |
| --- | --- |
| [Paper](border/border.pdf) | `f7730065bb9402f1af9d5325a4e13985f2ec8cb08a37fcc2b8ae371264ced474` |
| [Source and checks](border/arxiv/border.tar.gz) | `c1fbeefb3145bc4a434255a580f53c7fed0ab9cc52c4327b02c91ac4a84753e1` |

## Small spans of local errors

The [paper](reach/reach.pdf) characterizes equality in the minimum error-span bound for genuine states and classifies the three smallest possible dimensions on five qubits at order two. Its application excludes a two-versus-five product in the kernel of the seven-qubit pair operator. The question of existence remains open.

* The [18-member archive](reach/arxiv/reach.tar.gz) reproduced the PDF byte for byte. All 20 pages were inspected, including seven vector figures, one table and nine references. The PDF embeds 27 fonts.
* The [classification controls](reach/checks/controls.py) and [independent tensor expansion](reach/audit/verify.py) checked all 120 permutations of each of six representatives. They also exercised dense complex inputs, W states on 3 through 10 qubits and the projective coordinate. All 22 deliberate failures were rejected. With the original files supplied separately the command line verified equivalent and inequivalent comparisons and detected two mismatched sources.
* The [bilinear calculation](reach/audit/slices.py) compared the slice equations with all 106 Pauli tests on 1,024 coordinates. Both systems and their union have rank 106. Dropping the nine triple singletons gives rank 97 and changes the example on page 19 from nullity three to four. All 60 choices of representative and split have the predicted full nullity.
* The [identity checks](reach/audit/identities.py) cover 32,768 basis triples, all 1,024 five-site and 16,384 seven-site Pauli multipliers and the strict gap $167/6000$. The finite inclusion checks illustrate the general argument in the paper.
* The [16 additional Lean theorems](lean/README.md#small-spans-of-local-errors) have six typed applications in the acceptance file. All 616 declarations across 96 modules were checked with only the three standard axioms. A changed fourth-point coefficient failed the type check. Lean covers selected algebraic steps.

| Item | SHA-256 |
| --- | --- |
| [Paper](reach/reach.pdf) | `e3cf27902e8195d4ce34c58212bd12b60d7361332de60c1773762414583895d9` |
| [Source and checks](reach/arxiv/reach.tar.gz) | `1bc63def3e6d3bf054ecb195dd4f81f7ced8b00d230b080789b8da71501f9ec4` |

## Completing a codeword

The [17-page paper](fano/fano.pdf) classifies all possible second logical lines for a first word in the complex span of Teixeira's circle of codes. The exclusion for a third dimension extends to arbitrary invertible local filters. It leaves the existence question open outside the excluded families.

* The [20-member archive](fano/arxiv/fano.tar.gz) reproduced the PDF byte for byte. The checks below ran from the extracted archive. All 17 pages were inspected, including six vector figures, two numbered tables and the bibliography. The document embeds 27 fonts and has nine external literature targets.
* [Integer elimination](fano/checks/orbit.py) and [dual spaces](fano/audit/dual.py) agree on ranks 140, 940 and 382. All 36 target residuals vanish. The second method checks 816 and 912 pairings. The translated rank is 118. The Steane endpoint gives rank 120 and eight coordinate selectors.
* [Collective spin](fano/checks/collective.py) and the [independent weight calculation](fano/audit/spin.py) check the identities used for alignment. Three phase values give 630 exact zero compressions of two-column matrices. The [binary calculation](fano/audit/packed.py) confirms rank 7168 in a separate basis and matrix orientation for the unrelated four-column example.
* The [controls](fano/checks/controls.py) check the degree-four bound 628 and the six remaining directions. The [erasure verifier](fano/audit/witness.py) checks positive outputs, including a code with nonzero means. Twenty intentionally invalid cases were rejected. The [two one-test failures](checks/README.md) gave the same sole failing Pauli and all nine complex matrix entries in two implementations. A new permuted complex example with nonorthogonal inputs passed all 210 tests and all 21 erasures.
* The [13 new Lean theorems](lean/README.md#completing-a-codeword) have five independent applications in the acceptance file. All 600 declarations across 95 modules passed with only the three standard axioms. Substituting $1/7$ for the required probability $1/8$ failed the type check. The Lean portion covers selected algebraic steps.

| Item | SHA-256 |
| --- | --- |
| [Paper](fano/fano.pdf) | `8b750948d7f7242db74039fcb10efacdc593d3b273070698f0f7fe0556cb6f7b` |
| [Source and checks](fano/arxiv/fano.tar.gz) | `1bb2e36b2424bdbbfa9d78b6292fb57333dedb0e10027d7eed6b5f2bcb5ce450` |

## The pair spectrum

The [18-page paper](spectrum/spectrum.pdf) proves a rank and eigenvalue bound for the operator formed from a proposed code's pair means. It also restricts individual vectors in its kernel. It leaves the existence of a three-dimensional code open.

* Rebuilding the [17-member archive](spectrum/arxiv/spectrum.tar.gz) reproduced the PDF byte for byte. The programs ran from the extracted source. All 18 pages were inspected, including the four vector figures, two tables and bibliography. The PDF embeds 27 fonts and has 10 external reference targets.
* [Determinants](spectrum/checks/verify.py) and an independent [signed Pauli calculation](spectrum/audit/pauli.py) gave matching coefficient digests, equation ranks and residuals. The rank-two and rank-four inequalities used 88 and 102 directions, with zero residuals after integer elimination. The split used 135 directions and 304 supplied relations. The exact absolute remainder divided by the scale is below 0.00001. See the [verification guide](spectrum/checks/README.md).
* The [controls](spectrum/checks/controls.py) compare exchange conventions, test the spin and logical identities and recover the four support types. The two-column example passes every Pauli test. The three-column example fails 18 pair tests. The controls reject all 15 intentionally invalid inputs or operations.
* The [19 new Lean theorems](lean/README.md#pair-spectrum) address tensor dependence from the local slice equations and inequalities derived from the certificate bounds. Five examples in a separate file apply them. All 587 declarations across 94 modules passed the pinned acceptance check with only the three standard axioms. The finite calculations and remaining quantum arguments are separate.

| Item | SHA-256 |
| --- | --- |
| [Paper](spectrum/spectrum.pdf) | `209500174dd724ad5daa6c1fa5e6a8885bf6e5bd4769bffd5f26dacf5b2be31e` |
| [Source and checks](spectrum/arxiv/spectrum.tar.gz) | `32f8fd713d125e6f1f7978cc35b7d71bd5dce48d155f2889b1f0e42726e69682` |
| [rank2](spectrum/data/rank2.txt) | `e588c9b30a2abb34111488f556ea6ddf5b87d863bbd568b85e6b495e9f36d79c` |
| [rank4](spectrum/data/rank4.txt) | `7785b0b386beefd5b486ac1354e93d3f78dde00c73aadb0871c85ce0cbe2e2e0` |
| [triple](spectrum/data/triple.txt) | `00e1e4a015026f4bc9b902ff0cb553dffaa63237ec525f305604e830182e68ab` |

## Pair marginals and commuting Hamiltonians

The [16-page paper](marginals/marginals.pdf) proves a necessary condition on the joint realization of pair histograms. It gives an energy gap for commuting two-local Hamiltonians. Existence remains open.

* The [28-member archive](marginals/arxiv/marginals.tar.gz) reproduced the PDF byte for byte. All checks used the extracted files. After an interruption following the two-copy audit, a second extraction of the same archive supplied the five remaining three-copy tests. All 16 pages were inspected, including the five vector figures, both tables and the references. The PDF embeds 29 fonts and has 12 distinct external reference targets.
* The [integer reconstruction](marginals/checks/facets.py) and [separate sign calculation](marginals/audit/catalog.py) recovered 147 facets. Both checked the dimensions, all 128 signs per row and distinct orbit signatures. The published orbit count supplies completeness. For 140 cases the largest ratio of squared coefficient norm to squared constant was $41/24$.
* The [two-copy](marginals/checks/weighted.py) and [three-copy](marginals/checks/layers.py) programs compare exact integer sums and rational bounds. The [independent calculation](marginals/audit/independent.py) expands the full vectors and checks the six bounds separately. All 49,650 nonzero coefficient records agreed by digest.
* A mathematical review identified an extra sign in the draft's row 147. The data had three nonzero entries and the table printed four. The [table check](marginals/checks/printed.py) rejected the draft, then verified the corrected row, the other six factorizations, all five layer rows, the worked example and the weighted norm. A separate check rejected changes in each of the seven tuples. The proof also specifies that each leaf is paired with its attached center.
* [Examples](marginals/checks/examples.py) include a two-dimensional code with two fixed qubits that passes all 210 Pauli tests, and classical pair data on the boundary despite four positive entries on every pair.
* The [25 new Lean declarations](lean/README.md#pair-marginals-and-commuting-observables) cover the finite-law deduction and scalar bounds. Four typed examples use the results from a separate module. The build and acceptance run passed for 568 declarations with only the three standard axioms listed in the [Lean guide](lean/README.md). The quantum reductions and finite certificates are separate.

| Item | SHA-256 |
| --- | --- |
| [Paper](marginals/marginals.pdf) | `2f47fd296c3462ec17d897e8cf2eb25cb8cf478df69e7825860c8b29c63c0258` |
| [Source and checks](marginals/arxiv/marginals.tar.gz) | `a2c02d47eb2bdf054ebae103eee67186668902be81b8710dbbbe729d684eec69` |
| [Signed residual digests](marginals/data/residuals.txt) | `57698ff9dbcab28d032009c2428defe11e425a1e9073cdd50ffcaebb0d8eb583` |

## Pair correlations

The [13-page paper](correlations/correlations.pdf) proves a necessary relation between the first two Pauli weights of any proposed code. It includes all directions of the finite certificate. The existence question stays open.

* All 16 members of the [source archive](correlations/arxiv/correlations.tar.gz) matched the working files. A second extraction and compilation reproduced the PDF byte for byte. The 13 pages, three diagrams, table of directions, 13 reference links and embedded fonts were checked.
* The [rational reconstruction](correlations/checks/reconstruct.py) reads the printed table and uses no supplied multipliers to solve the system. It found rank 37 in 57 rows and a unique solution. All 36 test weights were positive. The remaining parameter lay strictly between 1389 and 1390. Clearing denominators matched the [integer certificate](correlations/checks/proof.json).
* The [integer checker](correlations/checks/verify.py) eliminated the three coefficient rows separately. The [other calculation](correlations/audit/pauli.py) used individual Pauli actions on bits and interpolated at three integers. Before elimination all $36\times3\times56=6048$ coefficients agreed. The two implementations use the same mathematical directions.
* Ten deliberate changes were rejected, including reversing a determinant sign, altering an integer coordinate, changing an integer weight by one and confusing a star with a zero. All 1260 cross terms in the overlap count gave the stated multiplicities. The [input checks](correlations/audit/contractions.py) compared the tensor formulas to direct Pauli traces on four states.
* The [26 new Lean declarations](lean/README.md#pair-correlations) cover scalar inequalities and the inference from a certificate. The physical reductions and the coefficient identity are separate.

| Item | SHA-256 |
| --- | --- |
| [Paper](correlations/correlations.pdf) | `85c982a626a3907a096188132ee16bbcfdfcf8285fd7b23f7007c43ad6451c40` |
| [Source and checks](correlations/arxiv/correlations.tar.gz) | `4b18eb0d0fe357e6bc84a29f1a31ed8da3e95d110d65741018d02924dcc8ce47` |
| [Integer certificate](correlations/checks/proof.json) | `380510d17a658c48bb9ee93ebf8e48c56ee4f6168aa0c92fa21c2da4f208eeb8` |

## Five outcomes for a pure code

The [15-page paper](outcomes/outcomes.pdf) assumes that all 210 single-site and two-site Pauli compressions are zero. It proves a lower bound for a measurement on one encoded state. The [reading guide](outcomes/README.md) gives the scope and a route through the figures.

* All 25 members of the [source archive](outcomes/arxiv/outcomes.tar.gz) matched their files. A separate extraction reproduced the same PDF. All pages were inspected. The four figure links, eleven reference links and embedded fonts were checked.
* The [uncached replay](outcomes/checks/README.md) covered all 2,097,152 labelled graphs, 106,411 support representatives and 106 amplitude cases on 81 supports. The independent rank checks certified 95,841 nullspaces over the complex numbers.
* The [separate calculation](outcomes/audit/verify_forms.py) used physical signed permutations and different polynomial arithmetic. It checked 7,046 cross equations, 631 block decompositions, 13 determinant factorizations, 48,154 equations on minors and 1,654 integer combinations. It also checked the three printed equations in the example on page 13. The two programs share the amplitude case split.
* Deliberately changing a Pauli sign or a witness weight, dropping an equation, repeating a pivot or using an out-of-date checkpoint led to rejection. An additional review checked the three exceptional cases directly in the original eight-column blocks and tested the Pauli phase convention.
* Lean added [23 declarations](lean/README.md#four-outcomes-in-a-pure-code). These formalize selected steps. The classification and finite proof use the accompanying derivations and programs.

| Item | SHA-256 |
| --- | --- |
| [Paper](outcomes/outcomes.pdf) | `f1df60fe425d4b28eb947ce34f79ab9a78ed1916af8f1fc9d99d64db8e5b75f7` |
| [Source with programs](outcomes/arxiv/outcomes.tar.gz) | `d817ebac5c68eb9fe71301cee48cde8f5fad5e97efbbf26e7440963fc6e17779` |
| [Full calculation report](outcomes/checks/README.md#expected-results) | `1707a3c30a50b60ff1236254454f298917ee9532ff9ea0378dd47e6dc22c14e3` |

## Five checks on one word

The [illustrated 25-page paper](nullity/nullity.pdf) proves the single-word restriction without a purity assumption. All 36 members of the [source archive](nullity/arxiv/nullity.tar.gz) matched their sources. Building from the extracted files reproduced the PDF byte for byte. Every page was inspected.

The 25 ancillary files are byte-identical to those in the [verified calculation](https://github.com/nazeeh111/open-physics/tree/1f99929ff5e56ca9f926190fa949aa35dabf0770/problems/seven-qubit-qutrit/nullity). The full solver and audit figures below are from that calculation. The new archive was also tested on groups 11, 20, 67, 87 and 88. The diagram checks reconstructed the three graph identifiers from their edges, the Pauli commutation rule on all 105 pairs and the counts in the last diagram from the case record.

* All 2,097,152 labelled graphs were screened. The 505,560 retained graphs belong to three orbits. All 8,001 transformations of check spaces were verified, covering 198 representatives. The sign and rank tests gave 770 patterns in 129 groups.
* A separate integer checker replayed all 155 systems, including repeated stages. The [record](nullity/checks/replay.json) contains summaries and digests only. The checker reconstructs the proof and does not trust the record.
* The [additional audit](nullity/audit/verify.py) matched 178,992 equation rows and 10,970 targets in 103 systems. Direct small matrices checked 45,271 product and 14,875 untouched-site coefficients. The four probability arguments use the printed derivations. The checker for their input data also rejected two missing fibres and one changed Pauli mask in local mutation tests.
* The [Lean coverage](lean/README.md#five-checks-on-one-word) includes 33 declarations for this paper. It covers selected steps. The full proof needs the paper and the [finite verification](nullity/checks/README.md).

| File | SHA-256 |
| --- | --- |
| [Paper](nullity/nullity.pdf) | `a04be9193ebedb53f3afa7951aa2f08598a6d3a79bc8da4941c0da1a4e077aac` |
| [Source and verification programs](nullity/arxiv/nullity.tar.gz) | `0f3996ec3d45bd88be30d5b87528247fe1eb211a9b051b6ff494da8d828d1ba7` |
| [Case record](nullity/checks/replay.json) | `34c3c836e544eb8da2af6db699a635bb977e06ccac64331f9b5f677b8f56a214` |

## Measurement support and stabilizer nullity

The [41-member package](sparse/arxiv/sparse.tar.gz) contains the LaTeX source and both verification paths. Its extracted manuscript compiled with pdfLaTeX and reproduced the [26-page PDF](sparse/sparse.pdf). Every page was inspected. The [verification guide](sparse/checks/README.md) gives exact commands and the distinction between the previous input theorems and the new calculations.

* The two support searches reduce sixteen outcomes to the same 31 lists. At seventeen outcomes the surviving lists in each search contain an adjacent pair that would have combined probability one eighth. For sixteen outcomes both phase checks cover 963 choices, and both companion tests close the 107 terminal systems. At eighteen outcomes all seven lists are covered by the transition tests and the 22 charts, thirteen excluded directly and nine using the two companion columns.
* On five checks, all 10,668 graph-label planes are accounted for. The two programs classify the 1,820 determinants by different expansions. Both reduce the remaining check spaces to six phase families. The physical verifier builds every basis vector, including the sign of the squared Pauli phase, before transporting the equations. Each test excludes all minors of the two columns.
* [Additional controls](sparse/checks/damage.py) reject thirteen invalid inputs or steps and compare all 21 pair vectors on eight multilinear tests. These results rely on purity and leave the unrestricted existence question open.

| File | SHA-256 |
| --- | --- |
| [Paper](sparse/sparse.pdf) | `ff37250a31e4c50a73581791218e7742f1ba71f062bf3391e0bab5de7e2636c6` |
| [Source and verification programs](sparse/arxiv/sparse.tar.gz) | `0350461b54755758cbc20b188623d5d1ea5ada3d6ba52d39b5239b723c6ebe31` |

## Product probabilities

The [source and proof programs](probability/arxiv/probability.tar.gz) contain 24 files. All members agreed with their sources. A fresh extraction compiled with pdfLaTeX reproduced the [17-page paper](probability/probability.pdf) byte for byte. Every page was inspected. The programs use Python integer and rational arithmetic and C++17. See the [verification guide](probability/checks/README.md).

* The two-copy calculations use 779 coordinates each. Both the [column counts](probability/checks/overlap.py) and the [four-slot reconstruction](probability/audit/slots.py) reproduced the same exact signed bounds. The three lists use 522, 784 and 549 identity rows and 1,342, 1,290 and 1,301 positive forms. A separate review evaluated all 3,371 matrix probes on complex projections.
* The fourth trace uses 589 coordinates, 756 primitive equations and 110 squares. The [first-edge calculation](probability/checks/fourth.cpp) and the [direct sum over 441 entries](probability/audit/expand.cpp) gave the same residual sum of 2,563,162,127,246,772,345,717. The resulting upper bound of 62.5 is incompatible with the two Rayleigh bounds.
* The two-phase example passed its norm and 210 scalar expectation checks. [Independent interpolation](probability/audit/grid.py) verified 3,024 two-site matrix entries and 189 kernel rows. [Controls](probability/audit/identities.py) checked 882 entries of the matrix identities, 168 transitions, all enumerator columns and the two-dimensional Steane code. The primary verifier rejected all 12 damaged inputs or invalid hypotheses.

| File | SHA-256 |
| --- | --- |
| [Paper](probability/probability.pdf) | `7412f4fcccf38995a8db7345b230b5aa57e4821de0755fbca452287b2bea1bce` |
| [Source and checks](probability/arxiv/probability.tar.gz) | `0954dfd2991c119624a28517468785b76f0d0d615665b58c5dfd56c9e4c3b81a` |

The estimates are necessary for a rank-three complex solution. They do not prove that every solution would have a large product probability.

## Classical distance in a codeword

The [15-file archive](separation/arxiv/separation.tar.gz) contains the manuscript, the support representatives and the two verification paths. Each file matched the corresponding source. Three passes of pdfLaTeX in a fresh extraction reproduced the [nine-page paper](separation/separation.pdf) byte for byte. Every rendered page was inspected. Both sets of programs ran from the archive using Python and Apple Clang 21. See the [instructions](separation/checks/README.md).

* At sizes one through fifteen, the primary calculation excluded 1,316 classes by dimension, eight by missing two-bit outcomes, four by isolated diagonal coordinates and one by the exceptional eight-point argument. The signed Pauli calculation excluded the same 1,329 classes. It used the basis change earlier and divided the first three counts into 1,321, five and two.
* An independent recursion counted 27,875,295 sets containing zero. Their numbers at every size agreed with the sum of the orbit sizes after requiring distinct representatives. Both an incomplete list and a duplicate orbit were rejected. An additional review checked 12,760 one-point extensions and the finite exclusions using a separate system of 336 two-site matrix units.
* At size sixteen, a separate check recovered all 30 perfect supports through zero. The programs checked all 84 oriented identities and tested 14 complex examples, seven of which involved cancellation. The Steane example passed the identity and all 210 errors. A weight-three operator exchanges its two basis words.

| Artifact | SHA-256 |
| --- | --- |
| [Paper](separation/separation.pdf) | `f592a14ae3edc60fe8628a103d4234dfd568cb3eb622e1e82f4a88ddea56804f` |
| [Source and checks](separation/arxiv/separation.tar.gz) | `df53ece4ccb2df968aed1b475b16e2fec76485efb4fb41be40529db40aace790` |

The upper bound of two requires a word with classical distance at least three in its support. The dimension of an unrestricted code is still bounded between two and three.

## Individual codewords

The [17-file source bundle](support/arxiv/support.tar.gz) was compared member by member with the sources. Three passes of pdfLaTeX in a fresh directory reproduced the [12-page PDF](support/support.pdf) byte for byte. All rendered pages were inspected. The [instructions](support/README.md#reproduction) cover the primary and independent checks.

* For support sizes eight through ten, the 32 integer searches visited 4,362,967 nodes and returned 68,805 lists. The sorted classes after the vector test and relabeling numbered 5, 79 and 2,816. Replaying every branch with bounds and signed overflow checks gave identical lists and statistics.
* The main elimination and the [signed Pauli replay](support/audit/direct.py) excluded the same 2,900 classes. Of these, 2,844 failed the dimension test, 55 failed a strict separation test and one required a ratio argument. The [controls](support/checks/negative.py) checked the Steane pair on the identity and all 210 Paulis and rejected 15 damaged inputs.
* In the pure case the saturated calculation checked 120 families of fourteen triples. With no saturated outcome, the [primary search](support/checks/pure.cpp) retained 35, 0, 1 and 3 distinct arrays before the transition tests at sizes twelve to fifteen. Its linear decisions at all 37,905 tested nodes and the 39 terminal transition decisions agreed with separate calculations. The [independent column enumeration](support/audit/columns.cpp) also gave zero survivors using different symmetry choices.
* The final typesetting and the addition of the independent column program left the eight original computational sources and inputs in the verified archive unchanged. The independent program was compiled from the final archive.

| Artifact | SHA-256 |
| --- | --- |
| [Paper](support/support.pdf) | `e4bc669d29b711aefd45a81c710f2307a90714ce064f55a6afb4448b7495e496` |
| [Source and checks](support/arxiv/support.tar.gz) | `73a6c83ef338991efd68648d29fe080383d24622d1ce93b059902e99def6b140` |

The result gives a lower bound on the number of nonzero entries in a single codeword. The existence of a three-plane satisfying the full system remains open.

## Transversal groups

The [source bundle](orders/arxiv/orders.tar.gz) has 19 members. Each was compared with the corresponding source or uncompressed table. Three passes of pdfLaTeX on the extracted files reproduced the [12-page PDF](orders/orders.pdf) byte for byte. Every rendered page was inspected. See the [commands](orders/README.md#reproduction).

The primary calculation checked nine exact two-copy identities and two strict three-copy inequalities. A C++17 calculation agreed on all 1,993 and 3,450 signed residual coefficients. The controls rejected 24 corrupted inputs. The [independent screen](orders/audit/charge_check.py) checked all 28 and 160 initial cases, including site counts, at orders three and four. It recomputed the surviving lists by rational arithmetic. After typesetting changes and the addition of the second screen, the original proof tables were byte-identical and the existing verification source files differed at most by an empty line at the end. The second screen ran from its extracted file.

| Artifact or signed coefficient list | SHA-256 |
| --- | --- |
| [Paper](orders/orders.pdf) | `0e8d6991ed6fcf9499d517f2529c1609c6e9e450ccb4469658932124b868fc7d` |
| [Source and certificates](orders/arxiv/orders.tar.gz) | `272b9adcb3e03ac344021ba46a78156b5e9cf87761103d1bce10390991778d4f` |
| Order three | `8153a0e851f28ccd1f5b3def9e2bc5f8676261fb3cf1d2b5e2c9782d623b93fe` |
| Order four | `032ad74b561ee06948e0f418360bde9505bc662c6134226348150a9e66bc9740` |

These are gate exclusions. A positive answer to the original problem would still require a physical isometry passing the 210 compression tests. No argument here assumes that any nonscalar product preserves the code.

## Single-error spectra and local symmetries

All 27 members of the [source bundle](axes/arxiv/axes.tar.gz) were checked against the distribution. Three passes of pdfLaTeX on the extracted source gave the 16-page [paper](axes/axes.pdf). Every rendered page was visually inspected. See [reproduction and input digests](axes/README.md#reproduction). Both file formats for the parity certificate decode to identical bytes. The reader rejects missing and ambiguous inputs.

Each of the four three-copy estimates uses 427 signed equation terms and 1,314 nonnegative terms. A [second expansion](axes/audit/compare.py) agreed on every one of the 1,133 coefficients in each estimate. Removing the largest equation contribution spoiled each inequality. [Small controls](axes/audit/controls.py) use actual matrix products, complex phases, a test of the odd-sign cut and all 462 ordered products for the two-error estimate.

The [Python check](axes/checks/five.py) and [C++ expansion](axes/audit/direct.cpp) agree on 50,479 equations in order and the signed output digest for 23,637 coordinates. They sum 20,034 directions in 1,646 blocks. The squared remainder divided by the squared trace multiplier is below 198. The proof needs a bound below 216 to keep three quarters of the strict margin. For the quantitative version the [restriction audit](axes/audit/restriction.py) checked the original functional and 434,472 terms of its lift to both parity sectors, then recovered only weights one and two by Walsh transform. The C++ run shares the Python test of the logical projections.

| File | SHA-256 |
| --- | --- |
| [Paper](axes/axes.pdf) | `eb89adb525c40a315940f990047261787c630f2b0c3938287192cc7e108ef6b9` |
| [Source and certificates](axes/arxiv/axes.tar.gz) | `454f1cbc5748c589af52b1a9d74f895b2fc83b16c6906c58073a3fbd483395c3` |

## Error spans and omitted Pauli tests

All 20 members of the [source bundle](extension/arxiv/extension.tar.gz) matched before compilation. The rebuilt [PDF](extension/extension.pdf) has 13 pages. Every page was visually inspected. The packaged integer calculations passed. The [negative controls](extension/checks/negative.py) rejected 40 changes. See the [reproduction commands](extension/README.md#reproduction) for the archive rebuild and comparison scripts.

The [first comparison](extension/crosscheck/compare.py) checks all 610 two-projector probes and 1,344 ordinary and spin-reversed transition rows. For the 124-dimensional bound, the [second comparison](extension/crosscheck/support_rows.py) reconstructs 305 equations and 1,025 positive probes. A [standalone audit](extension/crosscheck/direct.py) from independent review recomputes the aggregate from the data alone. Dropping the odd output equations of the swap, or reversing the two labels in each stacked block, loses the strict inequality. These are deliberate changes tested by the audit.

| File | SHA-256 |
| --- | --- |
| [Paper](extension/extension.pdf) | `cdc41264c59427910eb08befe0fafaa7519e768b4cbbd9649136265905cf84a2` |
| [Source and proofs](extension/arxiv/extension.tar.gz) | `7c31e83bd0e979a49b8bcfb869f9c7576a264b6e5e3248ca9201d7e56786409f` |

## Rebuilding the paper

All 153 archive members matched the source and certificate files. Three pdfLaTeX passes on the extracted files gave the 133-page PDF. The build script checks the log for missing characters, warnings and box diagnostics. All 133 rendered pages were visually inspected.

| File | SHA-256 |
| --- | --- |
| [Source](paper/arxiv/qutrit.tar.gz) | `237052cfb03d937a039085abc02f3f0d90b19687cd2ba752b4bd4df881958278` |
| [PDF](paper/qutrit.pdf) | `2e6af960cdc8c6c1a44a4a525ab0a746ce9edd59f688e2a48eee0169cde67d10` |

## Exact finite calculations

- Graph enumeration gives 1,044 isomorphism classes, 180 eligible classes, four representatives and 508 translate labels. The four line counts after reduction are 7, 13, 15 and 17. The numbers of integer elimination records are 230, 1,949, 514 and 2,711.
- The moment bounds use 162 positive forms in the unrestricted global calculation. The fixed-support certificates reconstruct inequalities on a distinguished pair, triple and complementary four sites. The check on three lost qubits also verifies the direction of rounding in the two recovery bounds.
- The quotient calculations use 877, 872, 334 and 439 moment variables for the four cases requiring integer certificates. The product-unitary support test covers 114,919 coefficient lists. The final order test treats 409 remaining spectra.
- For the cubic relations the mean Gram entries at disjoint, incident and equal pairs are $-6/35$, $9/70$ and $3/7$. The three incident certificates use 50, 253 and 130 positive probes. The logical two-plane certificates use 147 and 63. An independent reconstruction agreed on all five final integer numerators and denominators. Switching the two off-diagonal blocks made both two-plane bounds fail.
- The exclusion of a two-dimensional cubic span uses two polynomial greatest common divisors for the configuration with one path and one disjoint edge. With two paths, 203 positive tests and 715 equations give a constant less than $-2\cdot10^{70}$ with absolute remainder less than $6\cdot10^{64}$.
- For overlaps of one, two and three sites the integer combinations use 44, 138 and 106 tests and 266, 660 and 614 equations. Each of the five conditional spectral bounds uses 107 tests and 266 equations. An independent reconstruction used local swap matrices and enumerated 9,856 ordered Pauli pairs for the third moment. The three possible counts of sets at or below the thresholds in Corollary 17.2 are bounded above by 1, 2 and 5. A separate enumeration gave 56 families of size five at the level of the allowed intersections alone.
- The logical parity certificate has 153 positive tests and 825 equations. In the order used in the paper, the constant is $-10000000001551983952002135137295325749152$ and the sum of the other absolute coefficients is $13226560651764636075627387429700116$. An independent implementation reconstructed all 978 coefficients from the local Pauli matrices. Reversing the off-diagonal blocks lost the contradiction. An independent count over $4^7$ Pauli labels also checked the weight transforms for the Schmidt bounds.
- All 60 three-copy matrices of Section 19 are positive semidefinite, with rank sums 57, 47 and 46. For each of the two functionals in Section 20 the 2,339 integer numerators pass the alternating trace, all 7,890 low-support coefficient equations and all 64 products of weight sums. Each functional passes 918 exact matrix tests. In the order of equation (20.3) the unrestricted rank sums are 2,586, 2,288, 1,197, 2,128, 1,739 and 1,469. The pure rank sums are 2,224, 1,953, 969, 1,874, 1,633 and 1,377. The pure construction also has the prescribed slot zeros and zero shadow sums of weights zero and one. These checks certify truncated functionals. Neither supplies a physical encoder.
- The permutation enumeration gives 15, 50 and 60 generated groups of orders 60, 360 and 2,520 from the five-cycles, and 14 and 105 groups of orders 168 and 2,520 from the seven-cycles. For the two faithful six-site actions the four ranks modulo 421 are 16, 4, 4 and 16. For the seven-site actions all four ranks are 4. A separate calculation reconstructed the groups using projective lines and binary quotient spaces and obtained the same ranks modulo 211 and 631.
- All $7^3$ ordered triples of shift eigenvalue exponents fall into sixteen cases. Thirteen use the ordinary orbit bases. Three use one coordinate zero, with the omitted coordinate of weight three. The combined checks have 1,892 nonempty Hermitian blocks of orders at most 216 and 56,840 strictly positive pivots. A separate implementation used tensor products of the Pauli matrices and 224-bit complex ball arithmetic. For every test matrix $A$ it enclosed the residual of $A-10^{-12}I-CC^*$ entry by entry, with absolute row sums below $5\cdot10^{-13}$. The trial factor $C$ is only used in this independent check. The bundled script uses integer Schur complements with explicit error allowances.
- For a five-cycle the $5^5$ ordered tuples of fixed-site and logical exponents give 58 cases. Six exceed an eigenspace dimension. The two-copy verifier uses 35,034 nonempty blocks with 332,829 positive pivots to exclude 48 more. A separate calculation constructed Gram matrices with all 211 masks, including the identity, and used fraction-free integer elimination. Its individual data files match the corresponding records of the joined table byte for byte.
- The remaining four five-cycle spectra use the three-factor test. Across 4,780 mixed blocks there are 181,938 positive pivots, and across 3,875 symmetric blocks there are 61,842. The standard-library test and an accelerated elimination using truncation toward zero both passed. They share the construction of the matrices. Separate rational ladder calculations checked 2,764 elementary coefficients, 4,194 changes of coupling and 1,468 coefficients for exchanging the last factors. Independent tests reconstructed the exchange at 50,728 magnetic-index entries, all the block dimensions and 11,088 local detector components.
- The two marked-site spin estimates each use 968 variables, 147 tests and 820 equations. A different implementation used ordered Pauli labels and explicit phases, with the same exact results. The nine response bounds follow by matrix inversion and comparison at eight vertices.
- The five-site estimate on a logical two-plane uses 1,684 moments, 305 tests and 1,377 equations. The two implementations agreed on the final rational number above $0.9425$. Interchanging the indices on a stacked test destroys the sign.
- For four retained sites the second and third moments use 310 variables in general and 192 under purity. A separate calculation used all 65,536 ordered pairs of Pauli words on the retained sites to check the cubic row. The calculation for a hidden plane also tested the 75 additional zeros.
- Four response certificates for the full qutrit and two for a chosen logical qubit gave identical fractions in two calculations. For the qubit the two checks each use 4,608 Fourier and 1,368 alternating equations. Reversing the stacked blocks spoils both estimates.
- The three-qubit decoder inequality uses 19 moments. All 18 nonconstant coefficients cancel. Independent calculations using permutation traces and a dense local matrix expansion reproduced the same fraction between $1.4866$ and $1.4867$. Reversing the order of swap and partial transpose broke all 18 cancellations. A complex channel saturating the auxiliary spectral bound gave a squared weight-three norm of $31/36$ by three methods.
- The exclusion of a scalar product of seven Pauli axes uses 9,058 entries, 7,576 equations and 1,814 directions in 311 blocks. Two implementations of the signed tableau contraction gave the same cleared integer remainder. A separate enumeration of one entire block matched all 581 final coefficients. Flipping one sign changed 561.
- For weight four after two erasures, the incident estimate uses 50 tests and 122 equations and gives an upper bound below 3.928458. This is strictly below $55/14$. The three-neighbor calculation uses 386 tests and 7,750 equations. The auxiliary word test uses 274 tests and 3,265 equations. Independent calculations matched the integer sums.
- For six-site parity, 17,876 vector tests in 1,506 blocks and 32,879 equations give 21,873 weighted coefficients. The squared remainder divided by the squared trace multiplier lies strictly between 2,335 and 2,336, below the required 3,456. The signed expansion in a separate implementation and the primary computation agree on every final coefficient and weight. The primary replay saved the six logical forms separately to survive interruptions.
- For five-site parity with one missing outcome the certificate has 1,462 variables, 1,183 equations and 1,539 vectors in 399 blocks. The weighted squared remainder divided by the squared multiplier is below one. The proof needs only a bound below 27. An independent expansion in full Pauli matrices matched all coefficients. Replacing spin transpose by ordinary transpose in three forms changed all 1,462.
- The single-error cubic rank calculation eliminates 37 pivots with 18 positive tests and gives an upper bound below $-0.011$. The direct checker uses 16,110 intervals in the two scalar comparisons. A separate proof used Bernstein coefficients without those meshes. The alternate exact calculation reconstructed all 6,804 Pauli triples and the same final fraction. Reversing the Gram indices left nonzero coefficients.
- Two independent Pauli actions check the sign examples. The expected full-code failures are `IIIIIIX` and `IXXIIII`. The direct Gaussian-integer checker also accepts a two-column code with no failures. All 96 deliberate corruptions in [negative.py](checks/negative.py) were rejected.

The archive audit matched 91 unchanged ancillary dependencies to the previous verified bundle and checked the runner changes and 12 new files. The extracted erasure, neighbor, auxiliary word and spin rank tests were replayed in isolated standard-library interpreters. For the two parity calculations the script and data digests were matched to the primary and independent checks. No repeat optimization is needed.

## Independent checks and formal coverage

Separate reviews used fresh contexts to test the mathematical reductions and finite certificates. Among other cross-checks, an independent implementation enumerated all $4^7$ Pauli labels for the split identities. The four-copy review rebuilt the site contractions and used a different basis to check the six matrix families by integer congruences. A randomized evaluation provided an additional consistency check on saved intermediates. The exact replay in the archive computes the tensors directly and does not use that randomized check. These reviews were performed with AI assistance and carry no external peer-review status.

The [Lean acceptance file](lean/Acceptance.lean) checked 543 declarations with axioms confined to `propext`, `Classical.choice` and `Quot.sound`. The formal proofs include the weight-three and weight-four identities and the counts of sets satisfying the stated Pauli mass thresholds. Lean also checks the rank inequality for three columns and the interpolation for the four-site estimates, plus parts of the cubic span argument. The new symmetry lemmas cover a central commutator argument, compression between translates, the obstruction from a spanning family and both index rearrangements used for a cyclic shift. Lean also proves the winding obstruction for a family on a compact cylinder, the two-row determinant implication, a rounded elimination step, the Gram estimate on a kernel and extension of the real sign test to complex inputs. It checks the split response on physical operators and the nine bounds given the spin estimates. Further proofs cover scalar deductions for five-site tomography, the spectral tail estimate, the recovery inequalities and the weighted remainder contradiction. Further checks now include the marked erasure counts, spin saturation from the stated pairings, conditional isometries under five-site parity, the fourth-moment estimate, the polarized spin trace formula and scalar parts of the spin rank theorem. Twenty-three declarations address the paper on approximate compression. They include the centered projection formula, the weighted triangle estimate, the six patterns of long checks and the final scalar comparisons from numerical hypotheses. The error-span work also includes physical Pauli multiplication, a conditional rank bound, the algebra of the transposed swaps, the scalar spectral estimate and the integer margin given the stated aggregates. The spectral checks now include the scalar derivation of the 0.1 lower bound from the indicated data, the upper-end cubic test, the scalar comparison for the improved 124th eigenvalue estimate and the weighted inequalities for the parity certificate. The gate proofs add matrix compression and commutator identities, support calculations, a tensor norm estimate for distinct entries, strict residual bounds and conditional group consequences. The support modules check diagonal expectations, scalar and finite-sum inequalities, a complex elimination and consequences of pure-state saturation. For the Hamming argument, Lean checks the rank implication for orthogonal lists, slice calculations, the opposite biases and the final Bessel contradiction under the specified hypotheses. The exhaustive support searches remain outside Lean. The symmetry classification, spin decomposition and actual finite positivity calculations remain outside Lean. The Schmidt rank interpretation and the sharp-measurement argument use the paper proofs. The [coverage table](lean/README.md) identifies the parts of the argument that still depend on paper proofs and finite arithmetic.

## Search controls

The [recorded numerical search](search/observations.json) contains 96 stages. Loading them checked the saved data and skipped every completed optimization. The independent [score calculation](search/inspect_trace.py) recovered total squared defect 1.1042406163 for the saved best columns. This matrix fails the code conditions. No numerical residual or convergence report is used in the finite proofs.
