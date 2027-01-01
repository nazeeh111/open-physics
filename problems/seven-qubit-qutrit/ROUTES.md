# How the search narrowed the problem

For a normalized code projector $\rho=VV^\dagger/3$, write $r_E=\operatorname{tr}(\rho E)$ and

$$
 d(E)=\tfrac13\|V^\dagger E V-r_E I_3\|_{\mathrm F}^2 .
$$

The question is whether all 210 nonnegative defects can vanish at one isometry. Each exclusion below identifies a necessary property of such a simultaneous zero. See the [paper](paper/qutrit.pdf) for proofs and the [verification guide](checks/README.md) for exact checks.

## Which reductions are valid?

1. **Arbitrary encoders.** Low-weight Paulis span the operators on each pair of sites. A local unitary carries this span onto itself. Site permutations permute the spans. Changing logical basis just conjugates each compression. All three operations preserve the problem, including arbitrary complex phases and nonzero scalar expectations.
2. **Averaging.** A hypothetical encoder supplies positive forms on several copies. Averaging the forms over sites, axes or logical bases preserves positivity and the indicated linear identities. When a particular support is distinguished, only its stabilizer in the site permutation group is used. These averages do not force the encoder to be an invariant subspace. For the proof about polynomial refutations, the direction is reversed. An explicit truncated functional suffices to test any claimed identity at the stated degrees, including one without symmetry.
3. **Intersection with a stabilizer subspace.** Here an intersection is a hypothesis of the exclusion. Transform a stabilizer vector to a graph state, or a two-dimensional stabilizer subspace to a graph state and one translate. The other code vectors are arbitrary. In the second calculation the common vector is an arbitrary complex superposition on that line. After an arbitrary local change of basis the same exclusions hold. The [four-dimensional exclusion](nullity/README.md) starts from five checks on the chosen word. An auxiliary extension of the checks guides the choice of coordinates. Only the reference is constrained by the original five checks. There is no inference that every code has such a word.
4. **Symmetries of a proposed code.** When testing a particular product unitary one can diagonalize its factors independently. The affine support condition follows from independence of error images. A test of possible orders or simultaneous checks applies only to the stated symmetry. A subspace with trivial symmetry survives these arguments.

## What was eliminated?

- The three-copy inequalities exclude a singular single-error Gram matrix. In particular a code with nonzero scalar expectations could still have full error rank. The same method gives quantitative restrictions on each pair and each triple, and on every four-site support in the pure case.
- The graph calculation starts with 1,044 isomorphism classes on seven vertices. For the stabilizer-state test, 180 eligible classes reduce to four representatives. For the two-dimensional case the four graphs give 508 nonzero translate labels. The verifier checks the reduction to 52 lines and the coefficient identities used on them. The older codeword-stabilized exclusion alone would require a common description of the whole code.
- The two-check argument uses the commutation form on a quotient by two Pauli checks. Additional support and moment tests give the product-unitary restrictions. In particular averaging a proposed solution over a large transversal group could erase the very solutions one wishes to test.
- The spin-reversal calculation applies without purity. With zero expectations at weights one and two it implies orthogonality to the spin-reversed space and gives additional constraints on the weight sums. The lower bounds on incident pairs also apply with a logical two-plane fixed. The calculation keeps the plane projector and the remaining one-dimensional projector separate, using only site permutations which preserve the distinguished sites. In particular it does not replace all planes by an average plane. No contradiction follows from the displayed range for the weight-three sum.

## What changes after the final two tests?

The [measurement theorem](measurements/README.md) chooses a basis for analysis and lets the encoder remain arbitrary. Nonzero test translations with repeated differences must touch outcomes of combined probability at least one half on the normalized code projector. A separate [Haar argument](measurements/limit.tex) shows that these restrictions and the small-set bound can hold simultaneously for a noncode in every such basis.

Three cuts on the alternating kernel give an [exact bound and recovery rule](flags/README.md). A separate [simple-root argument](flags/pencil.tex) recovers the six-space from the linearization of the wedge equation at one forced root. It gives an alternative [decision through kernel dimension twelve](flags/simple.tex) without factoring polynomials into irreducibles. The exhaustive grid in that proof is not implemented.

The [all-degree obstruction](flags/flags.pdf#page=4) is the reason to stop increasing the degree of this tensor test. Each computational word belongs to the physical support of surviving tensors for every choice of three cuts. The [handoff](HANDOFF.md) identifies the missing condition linking these individual directions to one logical triple.

## Reconstructing qutrit codes

Start with the 189 pairs alone. A solution and its spin reversal [span six dimensions](spaces/geometry.tex). In a supplied six-dimensional space, a [cubic](spaces/cubic.tex) forces all pair averages. The [kernels of three forms and two sums](spaces/sphere.tex) then give a sphere on which the remaining conditions are homogeneous linear equations after the constant tests.

For a larger spin-invariant input, take the alternating forms from the identity and pairs. Their kernel on the exterior square must have dimension at least eight. The [one-covector argument](spaces/exterior.tex) decides the whole search through dimension ten of this kernel. The [quartic factor](spaces/quartic.tex) gives a decision through twelve. A [matrix pencil](spaces/pencil.tex) often works without factoring anything. The [spectral test](spaces/spectral.tex) gives a lower bound on error and a [bound on the probability outside a proposed space](spaces/distance.tex).

There is no symmetry assumption. A hypothetical code generates a successful six-dimensional space somewhere, and no fixed search region is known to contain it. The kernel has dimension 7,938 on the full input.

## Pair ranks and cuts

Use the [two restriction bounds](cuts/inputs.tex) on rows that annihilate the error images of one proposed missing vector. If an entire three-versus-four array were supported on a selected row and column, the [three-site skew forms](cuts/cut.tex) would force equations on the remaining four sites. The continuous normalizations leave [285 integer cases](cuts/finite.tex), with every rank certified from both sides.

If every pair had a vanishing outcome, entangled outcomes give symmetric coordinates on the corresponding connected components. Between distinct active components the product outcomes are unique up to scale. Their [directions](cuts/center.tex) yield a forbidden cut or a component with small exterior groups. The [last three center sizes](cuts/small.tex) handle repeated directions and the possible fixed bit explicitly. This symmetry reduction is applied to the proposed missing vector only.

A pair of [binary quadratic tests](cuts/span.tex) on opposite sides of a cut lets the product lines depend on the input. Closedness covers the exceptional combinations where a chosen minor vanishes. The entire pair kernel could be zero, so this route alone leaves the unrestricted existence problem open.

## Local fields and pair constraints

After measuring one qubit, spin reversal on the second outcome turns the single means into pair means on the original seven sites. For a complex field the [two squares and the commutator](fields/control.tex) all use the same budget of squared pair means. Centering the squared lengths at the seven sites gives a sufficiently sharp estimate for the [strict field bound](fields/scalar.tex).

For a possible missing vector, a spanning tree of entangled bras gives symmetric coordinates by solving one invertible two-by-two system per edge. The proof uses symmetry only on this vector. On [seven symmetric sites](fields/seven.tex) the alternating pairings lead to an impossible pencil of matrices. With [one fixed site](fields/six.tex) a nonzero local field would have rank at most one on the common space of the two conditional vectors. With [one product slice](fields/slice.tex) two shifted vectors would have to fit in a single line.

A [quartic test](fields/test.tex) covers every complex combination of the given generators even if the vanishing measurement on a pair changes with the combination. The graph need not contain a six-site tree. The lower bound after measurement gives no contradiction if the pair means vanish.

## Tensor border rank in the pair kernel

Three specified states give three row spaces of Pauli error evaluations. Each pair contributes one alternating relation. If the three relations span all dependencies, the [determinant argument](border/plane.tex) rules out a missing vector using all three coefficients. The argument for two nonzero coefficients forces both individual states to be missing. A separate dimension count limits each missing state's own even error span to 121.

For [three moving product terms](border/limits.tex), one must allow coefficients that grow as points come together. The proof separates the four limit forms. Invertible local maps preserve the ranks, containments and cuts used to handle the different cases. Orthogonality and the sign-polynomial inequalities are applied only in physical coordinates. The [two exact calculations](border/checks/README.md) check all 64 finite records, including the seven cases that need a test on the remaining six qubits.

A pure code would have pair operator equal to three times the identity. These exclusions on the kernel cannot settle that branch.

## Local error spans and the two-versus-five cut

The [minimum theorem](reach/minimum.tex) works in a local basis with zero ground amplitude and every single excitation present. The leading terms of raising operations give an inclusion matrix between adjacent layers. If the dimension is minimal, higher terms force the double coefficients to be sums of two one-site coefficients. At the middle layer a complex square sum need not be positive. Comparing all the subsets and using the five-site classification for the smallest remaining case handles this difficulty.

The [five-site classification](reach/reach.pdf#page=2) applies to arbitrary complex states. For each choice of a pair, the [four sets of slice equations](reach/pairs.tex) include the nine single letters on the remaining triple. The [counterexample on page 19](reach/reach.pdf#page=19) shows why all are needed. In rank four, the possible maps inject into a larger space of self-adjoint matrices. Polynomial closure is used only in the larger space.

For a missing product vector, the [entangled-pair case](reach/code.tex) makes a three-by-three scalar compression have rank at most two. After it vanishes, a correlation inequality leaves room for at most 32 dimensions where 34 would be necessary. The [two fixed bits case](reach/product.tex) uses the five-site classification. It tracks invertible changes for ranks, then imposes the compression identities in physical orthonormal bases. Neither branch assumes a permutation or local symmetry of the code.

## Completing a single codeword

Fix a word $x$. Any additional orthogonal word must be perpendicular to the identity, single-site and two-site Pauli images of $x$. In the [span of Teixeira's family](fano/fano.pdf#page=2), the images are closed under Fano-plane permutations because the first word is fixed. The other words have no assumed symmetry. The [rank calculation](fano/ranks.tex) proves that these images contain the full 118-dimensional orthogonal complement of the fixed space when both sectors are present, outside the Steane axes. It uses all 168 permutations, polynomial identities in two parameter cases, and separate endpoint checks.

The equality of pair measurements on two words forces three complex numbers to lie on [a line and a circle](fano/fano.pdf#page=10). At least two coincide. The first moments then force proportional spinors and the remaining scalar equations give the unit circle. This classifies companions in the original coordinates. For the [stronger exclusion of a third state](fano/incidence.tex), conjugation by invertible local matrices preserves each local operator space. The orthogonal complement of the image span moves by the inverse adjoint. This argument does not assume a nonunitary filter preserves the error-correction equations.

The [general test](fano/lift.tex) uses the dimension missed by a matrix of polynomial coefficients. A modular rank lower bound can prove an exclusion for all complex combinations of a supplied basis. An insufficient bound leaves a family unresolved. For a valid input code the forced contribution to the missed dimension is removed before testing extensions of the entire span. The [examples](fano/checks/README.md) distinguish these two uses.

## The pair operator and its possible kernel

The [spectral argument](spectrum/spectrum.pdf) averages tensor products of the normalized code projector and a second normalized projector. A two-dimensional spin-invariant subspace has scalar compressions for every even Pauli because the spin reversal squares to minus the identity. The rank-four calculation uses only the projection identity on the second state in the exchange equations. Neither calculation requires orthogonality between these projectors.

For a candidate kernel vector that factors between three sites and four sites, the [four-site slice equations](spectrum/partition.tex) first force a missing spin-invariant plane on the triple, except for cases handled by regrouping or a five-bit measurement. Only after that deduction does the split calculation impose orthogonality. The determinant sum on the triple links the two estimates on the other 18 pairs. The required product of squared lengths is at least 4 while its upper bound is strictly below 3.93.

The [Pauli-check proof](spectrum/checks.tex) compares axes by their commutation patterns with four proposed checks on a kernel vector. A weight bound forces a common pattern. Projection onto connected components of a binary support preserves the pair means here because every projected component belongs to the same spin plane. The resulting four types are treated without imposing any such symmetry on the code. Even full rank of the pair operator would leave the original question open.

## Measurements and commuting Hamiltonians

The [marginal paper](marginals/marginals.pdf) asks whether the low-order means can lie on a boundary of the polytope of classical pair data. The reference sign can occupy any of eight positions. This is a symmetry of the inequalities, so all placements are tested. Permutations of equal-weight sites, local basis changes and complex conjugation are applied to tensors from one hypothetical code. No permutation or reality restriction is placed on the subspace.

An energy estimate covers 140 of the 147 cut-facet orbits. The single-error Gram bound covers three more. Five exact tests on three copies and one weighted test on two copies bound the remaining probabilities, including the contributions outside the proposed support. In particular, a codeword cannot be supported on any two consecutive Hamming layers of two or more measured sites.

A [full-rank state](marginals/marginals.pdf#page=4) reproduces the expectation of every observable in a given commuting family of one- and two-qubit terms. It may depend on the family. Reproducing all 210 potentially noncommuting Pauli averages by one full-rank state would require a further argument. Such a state alone would still leave code existence unresolved.

## Correlations of pairs

For a code with nonzero single-site Pauli mean, the pair norm exceeds three times the sum of the squared single-site means. A pair norm of zero forces every single-site mean to vanish. That implication does not follow merely from the classical relationship between a joint distribution and its marginals.

The [proof](correlations/correlations.pdf) uses a parameter $t$ at least as large as the pair norm. It bounds contractions of the Pauli coefficients on one, two and three sites. In one contraction, two triples can change a site or share all three sites and change two axes. Controlling those contributions together gives a stronger bound than the two separate estimates.

The code supplies 56 averaged moments from three copies. Averaging is justified on the entire subspace, with the same image in each factor. A [list of 29 directions](correlations/directions.tex) and seven scalar tests determines the certificate. Substituting $t=10000 A_1/3333$ on the putative violating side makes the final expression negative, including at $A_2=0$. The [exact comparison](correlations/checks/README.md) uses independent Pauli and swap expansions. The proof imposes no symmetry or purity hypothesis.

## Four outcomes in an entangled basis

A word with four outcomes in a complete stabilizer basis would give either a binary plane or four affinely independent strings. The [five-check theorem](nullity/nullity.pdf) already excludes the plane for any code. The [five-outcome theorem](outcomes/outcomes.pdf) excludes the second possibility under purity. The assumption is on the chosen word. Neither companion is required to have small support.

The reduction to graphs uses local Cliffords and site permutations on the whole code. Translations and verified linear maps of the graph labels preserve supports and change phases which are still free variables. The search derives extra equations conditional on a companion coordinate being nonzero, then branches on the extra conditions. Computing only the generic ranks would miss exceptional values of the four complex amplitudes.

Two independent companions require a nonzero two-by-two minor. The [integer calculation](outcomes/checks/README.md) uses equations on the minors as well as restrictions on which blocks their rows can occupy. Purity is used in deriving the reference equations and in the alternating cubic identities. The test leaves open four outcomes at nonzero error averages, as well as larger supports at all averages.

## Product measurements

For a closest product vector, use it as the all-zero string and take its normalized projection as the first word. This word vanishes on weight one. The orthogonal plane vanishes at zero. [Averaging two products of matrix entries](probability/two.tex) gives an upper bound on the original maximum. Local phases and site permutations only group coefficients. The argument applies to arbitrary complex subspaces including those with a singular error Gram matrix.

Under purity, the second moment of the weight gives a first bound of $1/8$. To exclude even a neighborhood of equality, read the weight-four entries as coefficients on complementary triples. In the [resulting matrix on pairs](probability/layers.tex), the weight-six amplitudes of two companions force two eigenvalues above $1.99$. The weight-five amplitudes force two below $-1.99$. The second conclusion uses a lower bound on the plane's weight-five mass from the two-copy calculation, with all terms outside the exact support retained in the error estimate. The [fourth trace](probability/four.tex) is too small to permit all four eigenvalues.

This method does not require that a product probability in every code be near the bound. Finding a word with small product probabilities is insufficient for a construction. All 210 scalar compressions must hold simultaneously.

## Classical distance in one support

Disjoint balls around even one word's possible outcomes give a separate [sharp dimension bound](separation/separation.pdf). Their common radius is one, so at most sixteen centers fit. At smaller sizes the [linear tests](separation/small.tex) use the actual dimension of the span of the word and its seven one-bit projections. The argument simultaneously covers words whose Gram matrix is singular. The [programs](separation/checks/README.md) use bit translations and site permutations just to label supports.

At [sixteen centers](separation/hamming.tex) the balls partition the cube. The cross equations express every companion on each translated Hamming code as a sign times the reciprocal conjugate of the chosen word, multiplied by a function of at most one bit. Two-bit transitions compare products on complementary slices. Logarithms of the magnitudes then give a one-body observable whose means on the chosen word and any companion have opposite signs. Equality forces balance. This puts the plane of companions in the span of fifteen orthonormal images of a single unit vector, violating Bessel's inequality.

An arbitrary three-plane need not contain a vector supported on a binary code of minimum distance three. The unresolved case permits classical bit errors on different outcomes to produce the same string.

## One word in a local basis

Choose one normalized word and any product of local orthonormal bases. Its support must span the seven-dimensional real cube affinely, because the identity and seven diagonal signs have a positive definite Gram matrix. Applying the same eight operators to two perpendicular companion words gives sixteen independent vectors. This constrains the union of their supports.

For a word with at most ten entries, [quadratic averages on the cube](support/cube.tex) force four strings at mutual distance four. Translating one to zero and permuting the bits gives two possible starting configurations. The [remaining linear tests](support/directions.tex) leave only one support requiring a separate [ratio calculation](support/exception.tex). The changes of scale apply to homogeneous equations only.

In a pure code [two saturated outcomes](support/pure.tex) would let a three-qubit measurement pick out one logical line. The earlier sharp measurement obstruction rules that out. One saturated outcome leads to a covering problem. With none, each of the four cells on each pair must contain at least three strings. The [column checks](support/checks/README.md) allow unequal masses and use different representatives in the two enumerations.

The result applies in every product basis. There is no reduction of general encoders to ones containing a word with ten entries, or fifteen in the pure case.

## Logical and physical gate orders

A product of one-qubit gates preserving the three-plane has an induced logical unitary. The [earlier order bound](paper/gates.tex) concerns its action on all 128 dimensions. It allowed orders three, four and six. Squaring reduces six to three. The [new calculation](orders/spectra.tex) fixes a proposed gate, chooses local eigenbases, and tests the possible logical multiplicities. Averaging applies to the products of entries of a hypothetical projector. The projector itself need not be symmetric under the averaging group.

Independent screening on all physical strings leaves seven order-three and four order-four cases. Nine contradict [two-copy identities](orders/tests.tex). Two require [three-copy tests](orders/cubic.tex). In the order-three case a two-row compression fixes a diagonal entry in the other logical sector. In the order-four case the three logical eigenvalues are distinct, which lets one bound the total squared size of the averaged terms by 27. The [verifier](orders/README.md) uses exact integers for both contradictions.

An involution can still act on the qutrit with two distinct eigenvalues. No step forces any product except the identity to preserve a proposed code.

## Spectral bounds without a symmetry assumption

The [single-error calculation](axes/geometry.tex) takes a complex extreme eigenvector and rotates its phase until its real and imaginary parts are orthogonal. The real part selects one axis on each qubit. These axes depend on the putative encoder. The [moment inequalities](axes/moments.tex) hold for every choice, so no alignment of the code itself is required. A real-vector calculation alone can miss an eigenvalue of the complex matrix.

The fourth inequality keeps the couplings to the identity. With any choice of signs, a sum of seven commuting one-site Pauli axes has odd integer outcomes. Its second moment is at least one. Applying this to signs determined by a real eigenvector rules out a nearly flat spectrum of the six remaining eigenvalues. A [control](axes/audit/controls.py) satisfies the four moment inequalities but fails this odd-sign test. The interval for the single-error eigenvalues also tightens the [bound for all 211 translates](axes/odd.tex).

## Pointwise products on pure codes

The [four-copy calculation](axes/parity.tex) assumes a local product acts by one common phase. Only under this hypothesis does the earlier classification reduce the problem to a five-site parity. Applying a rank-one complement twice to the same marked outcome gives 385 further equations. The equations using purity are kept separate so their contribution can be [estimated for arbitrary means](axes/impurity.tex). An impure solution with squared low-weight means summing to more than $3\cdot10^{-11}$ could still have such a product. A solution of either kind could have trivial symmetry.

## Probability of a fixed pair of outcomes

The [second paper](leakage/proximity.pdf) asks how much of an arbitrary isometry can lie in the joint eigenspace of two independent commuting Pauli checks. Project onto each outcome, retaining its probability as a weight. A projected frame need not have rank three and its identity compression need not be scalar. Keeping the identity among the tests makes the energy comparison valid in those cases too.

The permutation and axis reductions classify the two checks. They impose no symmetry on the isometry. Further permutations of quotient Pauli labels preserve the eligible errors and are implemented by changes of basis inside a sector. Both the lower and upper calculations average the same weights. The [integer programs](leakage/README.md#reproduction) give $62\delta+77\varepsilon>1$, with $\delta$ the missed probability and $\varepsilon$ the largest $\sqrt{d(E)}$ of a weight-one or weight-two error in the same frame.

## Four sites and the cubic relations

For four sites $T$, sum $d(E)$ only over Paulis of support exactly $T$ to obtain $\delta_T$. An unordered pair of such sets has intersection size one, two or three. The average of the two defects is invariant under their exchange, so three separate integer certificates give bounds for the **sum** in all cases. These restrictions hold without a purity assumption.

| Defect threshold | Minimum number of four-site sets strictly above it |
| --- | --- |
| 0.0067 | 34 |
| 0.236 | 33 |
| 0.4019 | 30 |

If one defect vanishes, every even-weight Pauli on those four sites is detected. In a basis fixed by spin reversal these operators span the real symmetric matrices. An inequality for the three matrices of codeword coefficients bounds the rank of the spin-averaged marginal by twelve. Three-copy inequalities then bound its rank from below and separate its spectrum from that of a normalized projection. These conclusions allow nontrivial logical action on triples within the four sites.

In the pure case the 21 alternating pair contractions are sums of seven vectors. To rule out a two-dimensional span, the proof uses the lines through those sums and the graph of pairs whose sum vanishes. A square, a path with an edge and two paths are the only remaining cases. For the last one an extra rank-one state is determined by the seven vectors. Its relations to the code projector yield a separate integer certificate. Higher-dimensional spans remain possible under these arguments.

## A cyclic shift and the full symmetry group

The logical action of a seven-cycle may have three distinct eigenvalues. Sorting and taking powers gives sixteen triples of exponents modulo seven. The columns in the proof are arbitrary complex vectors in the corresponding eigenspaces. The checks use the errors on the three columns individually and the differences between their diagonal entries.

For thirteen triples a search for separating matrices led directly to certificates. For 013, 016 and 123 we chose a weight-three coordinate and removed it from the first column. A collective rotation guarantees such a zero by the winding argument in the paper. This step is specific to the chosen coordinate, and the list of exact sign tests covers every remaining amplitude. If a code has no transitive group action there is no reason for its columns to fall into these shift eigenspaces.

A different calculation concerns nonsolvable permutation groups. It considers possible lifts to joint permutations and local unitaries and uses independence of the error images. Character tests and a finite-field calculation rule out all the lifts. These calculations permit a different local correction for every permutation.

## Five-cycles with two fixed sites

A permutation of order five can rotate either of its fixed sites. Taking a suitable power removes the moving rotations up to a change of local frames. The two fixed rotations and the logical spectrum give 58 cases. The twelve vectors obtained by taking all fixed-pair coordinates of the three codewords must be independent. Six cases exceed the dimensions of the shift eigenspaces. Two-copy inequalities exclude another 48. Six use a coordinate choice justified by winding. With a repeated logical eigenvalue this can be applied to the determinant of a two-by-two matrix of coordinates.

For the remaining four cases the calculation uses all the coordinates. In a basis adapted to collective rotations of the moving sites, detection supplies linear constraints on products of two amplitudes and one conjugate amplitude. An integer witness gives a nonpositive form on those vectors. Exchanging the last indices in its matrix gives the same polynomial on products of three amplitudes. On the symmetric cube the rearranged form is strictly positive. The proof uses the spin decomposition to keep both calculations small enough for direct integer checks.

Cauchy's theorem now rules out factors of five and seven in the symmetry group order. This argument does not create a symmetry for an arbitrary subspace. In particular a group of order one meets the restriction.

## Reading a logical measurement

The measurement question concerns the probabilities on *every* logical input. If a triple could measure a nontrivial logical projection, the two outcome subspaces would have unique reduced states. These would be spin reversals of one another and would fill complementary four-dimensional subspaces. Positive partial transpose on two cuts would reduce the difference of the effects to a tensor with only weight-three terms. The same reduction follows directly for a pure code.

The resulting involution is a real linear combination of three products of equal Pauli axes in appropriate local bases. A rotation to one axis can entangle the three sites. The proof checks its effect on each scalar compression, including the terms meeting the triple in one site. This justifies the reduction only under the stated hypothesis. Separate rank-two and rank-one logical projectors then give an integer contradiction for the two parity classes. A joint measurement with entangled effects on an impure code is still possible as far as this argument goes. The proof does not exclude perfect discrimination of two specified words alone.

## Which statistics survive erasures?

With many preparations and a known encoder, distinct logical inputs can be distinguished by their Pauli expectations whenever the measurement map is injective. Measure either all Paulis of a fixed weight that meet a specified site or all those that avoid it. The nine nonempty choices above weight two give injective maps. To handle arbitrary traceless inputs the proof keeps a logical two-plane separate from its orthogonal line.

After erasing two sites, any two of the three remaining informative weights suffice for tomography. The proof uses orthogonality of the remaining supports for orthogonal logical eigenvectors. The most delicate comparison uses integer bounds on odd-weight expectations of a plane and on terms meeting the erased pair in one site.

For weight four alone, the even part on the retained five sites is the measured part of a traceless input. A missed direction must be the difference of two orthogonal pure states whose reductions are exchanged by spin reversal. All directions missed on the same set live on one logical plane. This gives a graph with the failed erased pairs as edges.

A marked-site upper bound below 3.928458 excludes four weak pairs at one site, since four would require at least $55/14$. To rule out three actual failures, compare a uniformly selected edge and its plane with the full state on the center, three marked neighbors and the remaining sites. The comparison allows different planes for the three edges. A nonzero spin pairing at the identity instead fixes a common plane and permits at most three failed pairs in the entire graph.

In a pure code, missing three directions on one set would give a fourth unit vector by spin reversal of the corresponding cubic. The ordinary and spin-reversed transition strengths on that vector saturate a channel identity. A three-copy calculation then gives a contradiction. This leaves only a possible one-dimensional kernel under purity. It too is excluded if the spin pairings at weight one vanish.

After erasing three sites, the second and third traces of the remaining four-site density matrix put a lower bound on the mass beyond its first eight eigenvalues in a pure code. A traceless Hermitian matrix in the measurement kernel would have to be singular. The small-matrix classification in the paper then leaves at most two missing real directions. For general encoders every four-site set detects at least three parameters. No three-site set can recover an entire logical qubit, even on a chosen two-dimensional subspace. Such recovery would force purity equalities that are inconsistent with a three-copy estimate.

## How well can the decoder work?

Pull the projection onto the initial maximally entangled state back through the adjoint of the decoder. The centered part of the joint state after the erasure has squared norm given by a sum of Pauli variances. Two calculations put a ceiling on their inner product.

- For a qutrit the two output purities on a balanced cut control both signals. For a qubit inside the code the calculation keeps the chosen plane and its orthogonal line separate. This gives two estimates without setting any low-order mean to zero.
- With three qubits retained, the centered joint state only has Pauli components of weight three. A separate three-copy calculation bounds the squared norm of that part of any qutrit decoder effect by $1.487$. In this calculation the partial trace is essential. Combining the two sides gives a qutrit fidelity below one half on every triple. With four qubits retained the scalar subtraction gives a ceiling of $0.934$ for the qutrit. In the pure case the earlier paired-spectrum estimate gives $0.850467$.

## Common parity on five, six or seven sites

A product of seven local Pauli axes acting as a common scalar can be put into standard form by basis changes. Independent phase and bit averages, complex conjugation and permutations then leave 9,058 four-copy entries. An integer certificate uses only those entries, the actual multiplicity of each and a bound on the full Frobenius norm. A separate implementation expanded signed tensor products and verified the same remainder. The parity condition is essential. Products acting nontrivially on the logical system are outside this exclusion.

For six sites the seventh qubit can remain entangled with the others. A basis of fourteen matrices describes the average on its four copies. A bound on the fourth moment of the overlap uses the first moment of the twirl. The resulting weighted remainder contradicts positivity, including for codes with nonzero scalar expectations.

Only weight five is left for a nonidentity product unitary acting by a common phase. On the sixteen even strings of five bits, the characters of weight at most two give the whole Fourier basis. Thus conditioning on such a string produces a scaled isometry to two qubits whenever its probability is nonzero. A Fourier bound first forces at least thirteen strings. A missing string can be moved to zero. The average then keeps that string fixed and uses the rank-one complements of the conditional isometries. An integer certificate rules out the missing string. All sixteen must occur. The argument for the sixteen outcomes alone leaves the symmetry possible. The four-copy test above excludes it under purity.

## Spin pairings with a single error

Treat the alternating three-by-three matrix of spin-reversed pairings on two distinct sites as a three-vector. For each fixed single error, use these vectors as coefficients of the errors on the other six sites. The 21 resulting cubics are in the error span. The earlier pair contractions in the pure case lie in its orthogonal complement.

If the new span had dimension at most fourteen, a projection onto fourteen error directions would have to capture the full off-site skew matrix. Bounding the part with zero logical partial trace and differentiating a trace identity give a linear inequality in three-copy moments. A certificate of the opposite strict sign excludes these ranks. Under purity the single-error frame is an isometry and a centered matrix estimate gives the stronger ranks in the paper. Even full rank here would allow a code in principle.

## The span of the error images

If an extra state remains distinguishable from a proposed code after a single error, every product of two single errors takes the code to a space orthogonal to it. The [error-span argument](extension/extension.pdf) keeps both the code projector and a test projector outside the code. It proves a strictly positive transition sum to every six-dimensional test space. To improve the dimension bound from 123 to 124, keep a third projector onto the single-error space. A missing five-plane would have zero transitions from the code under errors on two sites and from the single-error space under errors on one site. The sum of these two quantities, averaged over the five-plane, must exceed $1/20000$ by [a signed integer calculation](extension/checks/support.py). The calculation also tests individual vectors, where the bound depends on the squared low-weight means. Even if the error images fill the space, the code may still satisfy all detection equations.

A different extension would put the proposed code inside a four-dimensional solution of all but one test. Weighting the ordered eigenvectors of the missing compression by $3,4,4,3$ in the Pauli identity gives a positive middle gap for a missing single-qubit test. Retaining the marked Pauli axis and the ordinary and reversed transition matrices strengthens the estimate. For a missing pair the earlier equality argument gives the maximum possible gap. In both cases every three-dimensional restriction fails the omitted test.

## What failed to decide the question?

**Removing an equation.** Deleting any test admits four columns. A three-column subframe can be chosen to give exactly the prescribed failure. The two [sign](checks/one.txt) [tables](checks/two.txt) are useful as controls or initial points. The full checker rejects both.

**Searching numerically.** The [saved search](search/README.md) uses complex columns with 24 starts and four penalty stages. It checks loaded stages before resuming. In particular, running the same command on completed checkpoints contributes no new starts. The independent score for the recorded best columns remains positive. The score supplies neither a certified feasible point nor a lower bound over all encoders.

**Using a few copies.** The three-copy construction allows purity with the extra spin conditions. The four-copy calculation has two independent witnesses. In the pure one the spin-reversed pairings at weights zero and one vanish, the cubic equations hold with the stated multipliers and the weight-three sum equals $1/3$. This endpoint is a feature of the witness. No claim is made that a pure encoder would have to realize it. In the unrestricted problem the four-copy construction matches all eight specified weight sums and all 64 pairwise products. It therefore survives fixing the weight sums in the stated polynomial proof system. Testing only averages over logical contraction patterns is insufficient. During development several tentative points were discarded after checking off-diagonal terms between logical contraction patterns. The two four-copy constructions use the full matrix tests, including the cross terms. Integer checks cover the actual congruences, including kernel reconstruction, without deciding positivity by a floating-point threshold.

## What would settle it?

A positive result needs three orthonormal columns with all 210 exact scalar compressions. A negative result still has to treat general subspaces that avoid the excluded intersections. Even the pure case remains open. For nonzero low-weight expectations the Gram matrix must be nonsingular. A proof by polynomial identities in the original real and imaginary amplitudes would need to go beyond the stated degree bounds or introduce additional justified ingredients.

The [Lean development](lean/README.md) formalizes the full dimension alternative, the deletion problem and several operator arguments. The finite exclusions and the moment functionals also use the derivations in the paper and the standalone integer checkers. The [verification record](VERIFICATION.md) separates these kinds of evidence.
