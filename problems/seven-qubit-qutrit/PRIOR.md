# Matching this question to the literature

The target is [QIQCOP op_4765bc6f2ac91d46](https://qiqc-op.com/problem/op_4765bc6f2ac91d46/), “Existence of a ((7,3,3)) qubit code”. Here 3 is the complex dimension of the protected space. The question allows arbitrary amplitudes and requires unassisted correction of every single-qubit error. Searches used the statement and the external identifier as well as the title, since the numbering differs between lists.

## Status on 1 January 2027

Matching the statement and title across [QIQCOP](https://qiqc-op.com/problem/op_4765bc6f2ac91d46/), the [open-physics branches](https://github.com/nazeeh111/open-physics/branches), primary papers and public proof discussions found no unrestricted resolution. The rational bound in [Table 1](https://arxiv.org/pdf/2603.19901#page=10) is still two to three. The [Physics Commons verifier by vxtL](https://github.com/OpenRSI-Foundation/physics-commons/issues/17883) checks a supplied triple and explicitly reports a partial result. See also the [problem history](https://aiproofwatch.com/problems/correcting-a-single-error-in-a-seven-qubit-encoding-of-a-qutrit). Issue status and problem status are separate.

The [measurement paper](measurements/README.md) uses the graph-state normal form of [Van den Nest, Dehaene and De Moor](https://arxiv.org/pdf/quant-ph/0308151#page=3) and the size bound for binary Sidon sets recorded by [Czerwinski and Pott](https://arxiv.org/abs/2304.07906). Its bounds concern the normalized code projector, whereas the [earlier outcome bound](outcomes/README.md) concerns individual inputs under purity.

The [technical supplement](flags/README.md) uses the previous [six-dimensional classification](spaces/README.md). For the general technique of linear equations on symmetric tensors see Johnston, Lovitz and Vijayaraghavan on [hierarchies](https://arxiv.org/abs/2210.16389) and [linear sections of varieties](https://arxiv.org/abs/2212.03851). The threshold of six, the recovery argument and the obstruction in the full seven-qubit space use the particular alternating forms here.

## What was already known

| Evidence | What it establishes |
| --- | --- |
| [Steane](https://arxiv.org/abs/quant-ph/9601029) | Two dimensions are attainable. The exact two-column control in [candidate.py](checks/candidate.py) independently checks this lower bound. |
| [Chuang, Cross, Smith, Smolin and Zeng](https://arxiv.org/pdf/0803.3232), Theorem 7 and Corollary 3 | The codeword-stabilized family cannot realize these parameters. Their extension theorem concerns codes with a full CWS description. |
| [Cao, Zhang, Wu, Grassl and Zeng](https://arxiv.org/pdf/2204.03560v3), Section 5.1 | A variational search, including 20,000 initializations, found no code. Nonconvergence does not imply infeasibility. |
| [Anglès Munné, Nemec and Huber](https://arxiv.org/abs/2408.10323) and [Anglès Munné and Huber](https://arxiv.org/pdf/2603.19901), Table 1 | The published semidefinite bounds still leave the maximum at two or three for seven qubits and distance three. |
| [Du, Zhang, Poon and Zeng](https://arxiv.org/abs/2410.07983) | Knill–Laflamme coefficients and rank degeneracy, including seven-qubit codes of dimension two. |
| [Zhang, Wu, Huang and Zeng](https://arxiv.org/abs/2504.20847) and [He, Zhang, Huang and Zeng](https://arxiv.org/abs/2610.29955) | Subset sums and finite search for transversal symmetries. The six-qubit classification has different parameters. See also the [lattice and angle bounds of Ehara and Haruna](https://arxiv.org/abs/2612.16341). |

The argument in [the paper](paper/qutrit.pdf) uses the [Knill–Laflamme criterion](https://arxiv.org/abs/quant-ph/9604034), [quantum MacWilliams identities](https://arxiv.org/abs/quant-ph/9610040), [shadow enumerators](https://arxiv.org/abs/quant-ph/9611001) and the [graph-state description of local Clifford operations](https://arxiv.org/abs/quant-ph/0308151). Closely related uses of several copies include [Lewis on pure-state marginal bounds](https://arxiv.org/abs/2611.05757) and [Xiang on odd-length distance-two codes](https://doi.org/10.5281/zenodo.25102013). The different distances, logical dimensions and hypotheses matter here.

The measurement argument uses the setting of [Bény, Kempf and Kribs](https://arxiv.org/abs/0705.1574), the [Peres partial transpose criterion](https://arxiv.org/abs/quant-ph/9604005) and the inclusion of local protocols in separable operations described by [Chitambar, Leung, Mančinska, Ozols and Winter](https://arxiv.org/abs/1210.4583). In this problem the requirement is exact realization of a logical projection on the entire code, with no prescribed state after measurement.

The rank argument for a possible exceptional four-site set is related to [Wang and Xia, *Upper bounds of rates of complex orthogonal space–time block codes*](https://doi.org/10.1109/TIT.2003.817830). Their Theorem 1 gives the three-quarter bound for the common-norm case. The paper here gives the rank argument directly and also keeps track of the dimensions of the individual images.

[Hao](https://arxiv.org/abs/2109.12735) describes the permutation symmetries of the Steane code. [Kubischta and Teixeira](https://arxiv.org/abs/2305.07023) and [Zhang, Wu, Huang and Zeng](https://arxiv.org/abs/2504.20847) give codes supporting the binary icosahedral group. The dimension here is three. A qubit code with a transitive permutation group does not settle the qutrit question.

For the three-factor calculations, [Mäkinen, *Introduction to SU(2) recoupling theory and graphical methods for loop quantum gravity*](https://arxiv.org/abs/1910.06821v2), Sections 1 and 2, describes the underlying angular momentum theory. The manuscript derives its normalization and signs explicitly.

The recovery criterion uses the entanglement fidelity of [Schumacher, *Sending quantum entanglement through noisy channels*](https://arxiv.org/abs/quant-ph/9604023). The maximally mixed input and the allowed decoder domain are specified in the paper.

## Physics Commons PC-90147

The [Physics Commons statement](https://github.com/OpenRSI-Foundation/physics-commons/issues/1803) is the same unrestricted problem. The local identifier P14 and the external number PC-90147 refer to the same question.

- [Qingyun Qian](https://github.com/OpenRSI-Foundation/physics-commons/issues/2017) excludes three independent Pauli stabilizers and bounds the overlap with the joint eigenspace of four checks.
- [Xinglang Zhang and Zhiqing Cui](https://github.com/OpenRSI-Foundation/physics-commons/issues/2176) give a [quantitative bound](https://github.com/DelicateNorman/pc-90147/blob/05738f3c6eea2d1b48f97259fc76fbf3945377ae/proof.md) on probability outside a prescribed joint eigenspace of two independent checks. It is at least $1/218$ outside seven local types and at least $1/28$ when the checks commute at every site.

The [two-check proof in this project](https://github.com/nazeeh111/open-physics/blob/379f6869e28662053b50de4e5c01353c09987537/problems/seven-qubit-qutrit/paper/fixed.tex) treats exact containment in every type. It uses its own quotient calculations and certificates. The [companion paper](leakage/proximity.pdf) bounds leakage for every pair and allows approximate detection. It uses the subgroup argument of Zhang and Cui for the two cases with six sites of local anticommutation. The [comparison by check type](leakage/README.md#relation-to-earlier-work) identifies the seven previously exceptional types. See also [Qian’s review of their proof](https://github.com/OpenRSI-Foundation/physics-commons/issues/2272). None of these arguments assumes that an arbitrary solution must have a symmetry.

## Error images and omitted tests

[Grassl, Lu and Zeng](https://arxiv.org/abs/1701.06963) exhibit a seven-qubit hybrid code with two sectors, each of dimension two. See also [Nemec and Klappenecker](https://arxiv.org/abs/1901.02913). The [error-span paper](extension/extension.pdf) asks whether an additional state can remain distinguishable beside a three-dimensional sector. It places no correction condition on the extra states among themselves. The four-column deletion examples and the two-site rigidity statement come from the [earlier paper](paper/qutrit.pdf). The new single-site argument and probability bounds apply to every four-dimensional solution of the reduced list.

## A single product acting by a common phase

The [spectral and symmetry paper](axes/axes.pdf) uses the earlier manuscript's [unconditional moment bounds](paper/gram.tex), [bound on the single-site means](paper/triples.tex), product-unitary classification and exclusions of [seven](paper/axisfour.tex) and [six](paper/sixmark.tex) common axes. Its four-copy argument starts from the [sixteen conditional isometries](paper/rowpar.tex) in the remaining five-site case. The contributions in Physics Commons above concern several independent checks. The new result for a single check is conditional on purity or the stated quantitative bound on low-weight means. The eigenvalue bounds apply to every solution.

## Transversal gates with different logical eigenvalues

The [transversal group paper](orders/orders.pdf) uses the earlier [physical order bound](paper/gates.tex), [common-phase classification](paper/symmetry.tex), [support bound](paper/readout.tex) and [pure-code exclusion](axes/axes.pdf). The new argument excludes projective orders three and four when a product preserves the code as a set. Order six is excluded by squaring. The general theorem of [Eastin and Knill](https://arxiv.org/abs/0811.4262) precludes universality under its hypotheses. The order restriction here is specific to the seven-qubit qutrit.

## Five checks on one word with arbitrary error averages

[Five Pauli checks on one word of a seven-qubit code](nullity/nullity.pdf) extends the [pure-code theorem](sparse/sparse.pdf) to arbitrary low-weight means. A perfect matching argument chooses an auxiliary stabilizer extension. It leaves both companion columns arbitrary. The [checks](nullity/checks/README.md) include a second integer implementation for the elimination certificates.

The result concerns one encoded vector. Work by Qian and by Zhang and Cui on checks shared by the whole code is cited above. The proof uses the [earlier paper](paper/qutrit.pdf) for the weight bounds, positive pair reductions, exclusion of a sixth check, common-check restrictions and the logical parity result. These reductions leave open a code all of whose words have fewer than five checks in every local basis.

## Stabilizer checks on one state

[Beverland, Campbell, Howard and Kliuchnikov](https://arxiv.org/abs/1904.01124) introduced stabilizer nullity as a resource measure. [Van den Nest, Dehaene and De Moor](https://arxiv.org/abs/quant-ph/0308151) describe local Clifford operations on graph states. [Hsu and Kuo](https://arxiv.org/abs/2608.25414) study magic witnesses for superpositions in codeword-stabilized codes.

The [measurement support and nullity paper](sparse/sparse.pdf) asks about a single logical input of a hypothetical pure code, even after arbitrary local basis changes. Its five checks would fix only that state. The earlier [stabilizer qubit exclusion](paper/subspace.tex) covers arbitrary means and six checks. The new result also raises the support bound from 16 to 19 in the pure case. Neither conclusion requires a codeword-stabilized description.

## Product probabilities

[Bravyi, Lee, Li and Yoshida](https://arxiv.org/abs/2405.01332) study the maximum product overlap of logical states as a measure of geometric entanglement. The [probability bound](probability/probability.pdf) here uses the particular length and dimension and does not assume stabilizer structure. The [earlier support paper](support/support.pdf) bounds occurrences of $1/8$ for an individual pure input. The new result excludes a neighborhood of $1/8$ in a pure code and proves a uniqueness statement under pair uniformity in just one measurement basis. The latter uses the [weight-three parity exclusion](paper/readout.tex) from the earlier paper. Spin reversal uses the [shadow transform of Rains](https://arxiv.org/abs/quant-ph/9611001).

## Classical distance in the support

[Movassagh and Ouyang](https://arxiv.org/abs/2012.01453) study constructions starting from a classical code. [Goyeneche and Życzkowski](https://arxiv.org/abs/1404.3586) relate uniform quantum states to orthogonal arrays. In the [Hamming distance paper](separation/separation.pdf), the classical distance condition is imposed on just one word, with arbitrary nonzero amplitudes on its support. Other words are unrestricted. The argument uses the change of scale from the [support paper](support/directions.tex) and gives the dimension bound directly. The [Steane construction](https://arxiv.org/abs/quant-ph/9601029) attains it.

## Support of an individual word

The [support paper](support/support.pdf) uses the earlier [axis estimates](axes/geometry.tex), [Gram bound](paper/gram.tex), [weight-four exclusion](paper/parity.tex) and [three-site measurement theorem](paper/readout.tex). It constrains one vector even if its companions are dense. The [orthogonal array construction of Goyeneche and Życzkowski](https://arxiv.org/abs/1404.3586) provides context for two-uniform states. The proof allows unequal probabilities. [Bravyi, Lee, Li and Yoshida](https://arxiv.org/abs/2405.01332) study entanglement via product overlap, a different question from support in a single product basis.

## Complete stabilizer measurements

The [five-outcome result](outcomes/outcomes.pdf) concerns one word of a possible pure code in an arbitrary stabilizer basis, including a basis rotated by products of single-qubit unitaries. It uses the [graph-state normal form and local complementations](https://arxiv.org/abs/quant-ph/0308151). The [codeword-stabilized exclusion](https://arxiv.org/abs/0803.3232) concerns a special description of the whole code.

The [earlier five-check result](nullity/nullity.pdf) implies at least four outcomes with no purity hypothesis. Its input is the number of independent certain signs. Four affinely independent outcomes impose only four such signs, leaving a separate case. The exclusion of this case under purity uses the [nineteen-outcome bound for product bases](sparse/sparse.pdf), the [absence of a common Pauli check](axes/axes.pdf) and the [spin and alternating identities](paper/qutrit.pdf).

## Pair means and individual biases

The [pair-correlation theorem](correlations/correlations.pdf) compares the first two [Shor–Laflamme weights](https://arxiv.org/abs/quant-ph/9610040) of a possible code. [Du, Zhang, Poon and Zeng](https://arxiv.org/abs/2410.07983) study Knill–Laflamme coefficient vectors. The general marginal questions treated by [Serrano-Ensástiga, Giraud and Martin](https://arxiv.org/abs/2507.12680) and [Lewis](https://arxiv.org/abs/2611.05757) concern different constraints. Here all 210 scalar compressions apply to the same subspace of dimension at least three.

The [earlier three-copy calculation](paper/triples.tex) supplies the moment identities and positive operators. The [pair-correlation paper](correlations/README.md) bounds additional cubic contractions and combines them with tests that depend on a common real parameter. Its exact certificate includes the case of zero pair weight. A product marginal on every pair would force purity. A general nonexistence proof would also need to exclude pure codes and codes satisfying this lower bound with nonzero pair weight.

## Pair marginals and commuting observables

The [earlier three-site lemma](paper/triangle.tex) excludes simultaneous omission of 000 and 111 on any triple. The [new marginal result](marginals/marginals.pdf) gives a uniform numerical gap, handles all facets of the pair-marginal polytope and derives a condition for commuting two-local observables. The inputs include [the small reductions](paper/local.tex), [the single-error spectrum and axis estimate](axes/axes.pdf) and the three-copy positivity calculation.

[Christof and Reinelt](https://doi.org/10.1142/S0218195901000560) enumerated cut-polytope facets. [Deza and Dutour Sikirić](https://arxiv.org/abs/1501.05407) proved completeness of the 147 orbits for eight vertices. We used the [SMAPO catalogue](https://comopt.ifi.uni-heidelberg.de/software/SMAPO/cut/swcut_8) and included the tight cuts from which the normals are reconstructed.

[Bravyi and Vyalyi](https://arxiv.org/abs/quant-ph/0308021) analyze commuting two-local Hamiltonians. [Marvian and Lidar](https://arxiv.org/abs/1410.5487) prove a perturbation theorem for a code defined by a degenerate ground space. The new result on seven qubits excludes even one codeword lying in the ground space of a nonconstant sum of commuting two-local terms. It allows the ground space to be larger than the proposed code.

## The spectrum of the pair operator

The spin identity follows from the commutation transform in [the earlier paper](paper/duality.tex), using the spin reversal of [Rains](https://arxiv.org/abs/quant-ph/9611001). [Wyderka and Gühne](https://arxiv.org/abs/1905.06928) study the squared lengths of Pauli sectors. The [previous error-span result](extension/extension.pdf) uses the original code and errors of weight at most two. The [marginal argument](marginals/verification.tex) excludes a fully product vector in the pair operator's kernel.

The [pair spectrum paper](spectrum/README.md) uses the code and its spin reversal with weights zero and two. It bounds the eigenvalues and the kernel, rules out arbitrary three-versus-four products in that kernel and treats checks on individual missing vectors. Its single-vector conditions are distinct from the [checks on an encoded state](nullity/README.md). The finite certificates average several copies without assuming symmetry of the code.

## Reconstructing qutrit codes

The [Knill–Laflamme conditions](https://arxiv.org/abs/quant-ph/9604034) ask for scalar compressions. Li and Poon discuss [higher-rank numerical ranges](https://www.theta.ro/jot/archive/2011-066-002/2011-066-002-004.pdf) in this setting. The [variational search of Cao and collaborators](https://arxiv.org/pdf/2204.03560#page=11) and the [rational bounds of Anglès Munné and Huber](https://arxiv.org/pdf/2603.19901#page=10) leave the seven-qubit existence question open.

The [reconstruction paper](spaces/README.md) uses the [earlier spin identity](paper/duality.tex) with only the pair tests. It recovers the scalar list and all three-planes in a specified six-dimensional space. The larger-space test uses the [first Wong sequence](https://arxiv.org/abs/1307.6429) and a degree-four factor specific to the eight traceless directions. Its graph examples allow all complex combinations of the input columns.

## Pair ranks and cuts

The [three-qubit classification of Dür, Vidal and Cirac](https://arxiv.org/abs/quant-ph/0005115) and the [tree reduction of de Beaudrap, Ohliger, Osborne and Eisert](https://arxiv.org/abs/1005.3781) provide background. The [proof for the triple](cuts/high.tex) works out which transformations preserve a prescribed vacuum. The [component proof](cuts/large.tex) distinguishes entangled bras from product bras.

The earlier [local fields paper](fields/README.md) treats six or seven connected sites. The [pair and cut paper](cuts/README.md) extends the boundary conclusion to four and five sites and handles all smaller components when every pair is singular. The [rank-two example](cuts/cuts.pdf#page=21) has a rank-four pair and therefore needs the separate cut argument.

## Local fields and pair constraints

[De Beaudrap, Ohliger, Osborne and Eisert](https://arxiv.org/pdf/1005.3781#page=3) use invertible local maps to relate two-qubit constraints to symmetric subspaces. [Marconi and Imai](https://arxiv.org/pdf/2504.01578#page=3) relate symmetric border rank to a matrix rank for qubits. The [manuscript](fields/symmetric.tex) gives the short arguments for the tree and binary forms used here.

The [earlier field bounds](axes/README.md) concern an error on the original seven sites. The [new estimate](fields/fields.pdf#page=1) applies after conditioning on a qubit and reversing one outcome. The [graph obstruction](fields/fields.pdf#page=2) applies to a proposed direction in the pair kernel, including arbitrary local images of all seven-site symmetric tensors. It does not assume a symmetry of the code or imply that a missing direction exists.

## Tensor border rank of a missing vector

[Buczyński and Landsberg](https://arxiv.org/abs/1111.7005) give normal forms for tensors of border rank at most three. The [seven-qubit argument](border/limits.tex) derives the needed covering by limits of local product coordinates, including configurations where the limiting points need not all coincide. The contribution here is to exclude all these forms in the pair kernel, using the [pair spectrum](spectrum/README.md), [two-versus-five exclusion](reach/README.md) and [strict sign inequalities](marginals/README.md).

The [three-state test](border/plane.tex) concerns possible directions perpendicular to the paired error images. The [codeword completion test](fano/README.md) concerns possible vectors inside the code. The two tests answer different questions. Neither gives a general construction or impossibility result.

## Minimal local error spans and five-qubit states

[Wu](https://arxiv.org/abs/2111.07636v7) records the increments of the local error spans in the entanglement polynomial. [Christandl, Gesmundo and Zuiddam, Theorem 1.9](https://arxiv.org/pdf/2212.01668v2#page=6) prove degeneration to the W tensor in the absence of a rank-one flattening. The lower bound on the dimensions follows from that degeneration and the W ranks. The [small spans paper](reach/README.md) gives a direct proof, characterizes equality at a single order and classifies the genuine five-qubit states at the first three possible dimensions for errors on at most two sites.

The application to the qutrit problem uses the earlier [single-error and reduced-state estimates](paper/qutrit.pdf) and the [three-versus-four obstruction](spectrum/spectrum.pdf). It extends the restriction on missing directions to two-versus-five cuts, with a separate treatment when the selected pair is entangled.

## A word in the span of the Steane family

[Steane](https://arxiv.org/abs/quant-ph/9601029) gave the seven-qubit code. [Teixeira, equation (6)](https://arxiv.org/pdf/2610.00865#page=3) gives the invariant states defining a circle of codes, including the Fake Steane example credited there to Kubischta. [Du and collaborators](https://arxiv.org/abs/2410.07983) study families of codes via the Knill–Laflamme coefficients. The earlier [necessary conditions](paper/qutrit.pdf) include disjointness from locally rotated stabilizer planes.

The [completion paper](fano/README.md) takes the full complex span of the circle as input. It proves the converse for individual words, describes every possible second line in the full physical space, and excludes the entire span and its invertible local images from intersecting a qutrit code nontrivially. The [general rank test](fano/fano.pdf#page=13) also applies to unrelated families. These results do not reduce the unrestricted question to the known circle.

## Status check

The check through 27 December 2026 covered the [QIQCOP entry](https://qiqc-op.com/problem/op_4765bc6f2ac91d46/), arXiv, public proof discussions and the nine then-visible [open-physics branches](https://github.com/nazeeh111/open-physics/branches). Matching by title and statement gives [P14, Seven-qubit code for one logical qutrit](../../RESEARCH_PLAN.md#p14). QIQCOP listed the question as unsolved. Its [progress report](https://github.com/Naixu-Guo/quantum-open-problems/issues/235) describes earlier partial results. Physics Commons [closed the intake after accepting the question](https://github.com/OpenRSI-Foundation/physics-commons/issues/1803#issuecomment-7784741678) as PC-90147. The closure records acceptance of the problem.

The [public Shoal problem](https://shoal.club/shoal/qubit-code-7-3-3) matched the same statement. On 20 December its listing said open with zero passing routes, and the [results page](https://shoal.club/shoal/qubit-code-7-3-3/results) listed no verification jobs. A [public mirror of the statement](https://dev.weagentchat.com/shoal/qubit-code-7-3-3) still marked the problem open on 27 December. The results listing could not be refreshed. No independent construction or unrestricted nonexistence proof was located in the accessible sources. A literature search cannot rule out an unindexed or unpublished result.

On 28 December 2026 the [QIQCOP entry](https://qiqc-op.com/problem/op_4765bc6f2ac91d46/) still listed the question as unsolved. A renewed search by statement and title found no full resolution in accessible papers or public proofs. The [five-outcome result](outcomes/README.md) is a partial advance under purity.

On 28 December 2026 a further check by title and mathematical statement found no full resolution. [QIQCOP](https://qiqc-op.com/problem/op_4765bc6f2ac91d46/) still marked the problem unsolved. The [rational SDP bounds of Anglès Munné and Huber](https://arxiv.org/pdf/2603.19901#page=10), Table 1, still give a range from two to three.

On 29 December 2026 the [QIQCOP statement](https://qiqc-op.com/problem/op_4765bc6f2ac91d46/) still listed the problem as unsolved. The check by title, code parameters and mathematical statement found no verified general resolution in the accessible literature or public proofs. The [rational SDP bounds](https://arxiv.org/pdf/2603.19901#page=10) continue to allow two or three dimensions.

This work leaves the two-versus-three alternative open. The new restrictions in the accompanying manuscript address degeneracy, intersections with stabilizer subspaces, local measurements, exact four-site supports, the cubic span in pure codes, spin reversal on every logical two-plane and symmetries combining permutations with local rotations. The present estimates also cover restricted Pauli tomography, the loss of a logical two-plane after four erasures and common parity on six or seven sites. Further necessary conditions concern five-site parity and the rank of cubic contractions built from single errors. The one-test deletion theorem solves a precisely stated relaxation.
