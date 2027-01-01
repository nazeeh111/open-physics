# Can seven qubits protect one logical qutrit?

**Open · 1 January 2027.** Seven qubits can protect a logical qubit against one unknown error. Whether they can protect a qutrit remains undecided. No matrix here passes all 210 tests for three logical states. The current approaches have reached identifiable limits.

**[What survived scrutiny and when to reopen](HANDOFF.md)** · [Earlier work](PRIOR.md) · [Methods and failed approaches](ROUTES.md) · [Verification record](VERIFICATION.md) · [Lean coverage](lean/README.md)

| Start here | What the result establishes |
| --- | --- |
| [Repeated differences](measurements/README.md) · [PDF](measurements/measurements.pdf) · [Source and checks](measurements/arxiv/measurements.tar.gz) | For any possible code, at least half of the measurement probability lies on outcomes paired by a repeated low-weight Pauli translation. The bounds alone admit noncodes even in every allowed basis. |
| [Three linear cuts](flags/README.md) · [PDF](flags/flags.pdf) · [Source and programs](flags/arxiv/flags.tar.gz) | A way to exclude or reconstruct qutrits in proposed spans. An explicit obstruction survives every degree of this test on the full space. |
| [Where degeneracy enters](axes/README.md) · [Error spans](extension/README.md) | All 66 single-error images including identity must be independent. Error means may still be nonzero. Omitting any one of the 210 tests permits four dimensions. |

For a proposed matrix, use the [exact checker](checks/README.md#checking-a-proposed-encoder). To test all superpositions of supplied columns, start with the [span calculator and independent verifier](flags/checks/README.md). The [numerical search](search/README.md) has resumable evidence and no accepted code.

<details>
<summary>Previous papers, source bundles and illustrated reading guide</summary>

**Open.** The maximum protected dimension is two or three. The results here rule out rank degeneracy and several families of encoders. They also constrain what can be measured after erasures. The equations still have no certified solution or unrestricted contradiction.

[Paper](paper/qutrit.pdf) · [LaTeX](paper/qutrit.tex) · [Source archive with certificates](paper/arxiv/qutrit.tar.gz) · [Lean 4](lean/README.md) · [Exact checks](checks/README.md) · [Search](search/README.md) · [Prior work](PRIOR.md)

[Pauli checks for approximate qutrit encodings on seven qubits](leakage/proximity.pdf) · [LaTeX](leakage/proximity.tex) · [Source archive with certificates](leakage/arxiv/proximity.tar.gz) · [Reproduction and second calculation](leakage/README.md)

[Error spans and omitted Pauli tests for a qutrit in seven qubits](extension/extension.pdf) · [LaTeX](extension/extension.tex) · [Source archive with certificates](extension/arxiv/extension.tar.gz) · [Exact checks and reproduction](extension/README.md)

[Single-error spectra and local symmetries of a qutrit in seven qubits](axes/axes.pdf) · [LaTeX](axes/axes.tex) · [Source archive with certificates](axes/arxiv/axes.tar.gz) · [Reproduction and independent checks](axes/README.md)

[Transversal groups of a qutrit in seven qubits](orders/orders.pdf) · [LaTeX](orders/orders.tex) · [Source archive with certificates](orders/arxiv/orders.tar.gz) · [Reproduction and independent checks](orders/README.md)

[Support of individual words in a seven-qubit qutrit code](support/support.pdf) · [LaTeX](support/support.tex) · [Source archive with verification programs](support/arxiv/support.tar.gz) · [Reproduction and independent checks](support/README.md)

[Hamming distance in the support of a seven-qubit codeword](separation/separation.pdf) · [LaTeX](separation/separation.tex) · [Source and verification programs](separation/arxiv/separation.tar.gz) · [Reproduction and independent checks](separation/README.md)

[Product probabilities in a seven-qubit qutrit code](probability/probability.pdf) · [LaTeX](probability/probability.tex) · [Source and verification programs](probability/arxiv/probability.tar.gz) · [Reproduction and independent checks](probability/README.md)

[Measurement support and stabilizer nullity of seven-qubit codewords](sparse/sparse.pdf) · [LaTeX](sparse/sparse.tex) · [Source and verification programs](sparse/arxiv/sparse.tar.gz) · [Plain-language guide](sparse/README.md)

[Five Pauli checks on one word of a seven-qubit code](nullity/nullity.pdf) · [LaTeX](nullity/nullity.tex) · [Source and verification programs](nullity/arxiv/nullity.tar.gz) · [Plain-language guide](nullity/README.md) · [Illustrated overview for offline reading](nullity/illustrated.html)

[Stabilizer measurements on pure seven-qubit qutrit codes require at least five outcomes](outcomes/outcomes.pdf) · [LaTeX](outcomes/outcomes.tex) · [Source and verification programs](outcomes/arxiv/outcomes.tar.gz) · [Illustrated guide](outcomes/README.md)

[Pair correlations required to encode a qutrit in seven qubits](correlations/correlations.pdf) · [LaTeX](correlations/correlations.tex) · [Source with exact checks](correlations/arxiv/correlations.tar.gz) · [Illustrated guide](correlations/README.md)

[Pair marginals and commuting Hamiltonians for a qutrit in seven qubits](marginals/marginals.pdf) · [LaTeX](marginals/marginals.tex) · [Source and exact checks](marginals/arxiv/marginals.tar.gz) · [Illustrated guide](marginals/README.md)

[The pair spectrum of a qutrit code on seven qubits](spectrum/spectrum.pdf) · [LaTeX](spectrum/spectrum.tex) · [Source and exact checks](spectrum/arxiv/spectrum.tar.gz) · [Illustrated guide](spectrum/README.md)

[Completing a codeword in the span of the Steane family](fano/fano.pdf) · [LaTeX](fano/fano.tex) · [Source and exact checks](fano/arxiv/fano.tar.gz) · [Illustrated guide](fano/README.md)

[Small spans of local errors and a seven-qubit obstruction](reach/reach.pdf) · [LaTeX](reach/reach.tex) · [Source and exact checks](reach/arxiv/reach.tar.gz) · [Illustrated guide](reach/README.md)

[Tensor border rank in the pair kernel of a seven-qubit code](border/border.pdf) · [LaTeX](border/border.tex) · [Source and exact checks](border/arxiv/border.tar.gz) · [Illustrated guide](border/README.md)

[Local fields and pair constraints for a qutrit in seven qubits](fields/fields.pdf) · [LaTeX](fields/fields.tex) · [Source and exact checks](fields/arxiv/fields.tar.gz) · [Illustrated guide](fields/README.md)

[A full-rank pair in the error kernel of a seven-qubit code](cuts/cuts.pdf) · [LaTeX](cuts/cuts.tex) · [Source and checks](cuts/arxiv/cuts.tar.gz) · [Illustrated guide](cuts/README.md)

[Reconstructing qutrit codes in seven-qubit subspaces](spaces/spaces.pdf) · [LaTeX](spaces/spaces.tex) · [Source and checks](spaces/arxiv/spaces.tar.gz) · [Test a space](spaces/checks/README.md)

## A quick way into the results

Start with the [illustrated reading guide](nullity/README.md#a-short-route-through-the-paper) for a restriction that applies to **each** encoded state. The question is whether three states can meet all 210 error tests at once. [Page 2](nullity/nullity.pdf#page=2) shows those tests as a single three-by-three matrix. [Page 24](nullity/nullity.pdf#page=24) explains the remaining gap.

For a pure code, [Figure 1](outcomes/outcomes.pdf#page=2) shows what changes when the measurement basis is entangled. The [worked example](outcomes/outcomes.pdf#page=13) shows how three equations force a two-by-two determinant to vanish.

The [correlation plot](correlations/correlations.pdf#page=2) applies even when the error averages are nonzero. It shows why independent statistics on every pair would force all 210 averages to vanish.

The [three-bit example](marginals/marginals.pdf#page=2) explains how positive probabilities on every pair can still rule out an entire string. The [marginal theorem](marginals/README.md) excludes that obstruction in every choice of local measurement bases.

The [eigenvalue diagram](spectrum/spectrum.pdf#page=2) shows how many directions can be missed after combining the code with its spin reversal and applying all two-site Pauli errors to both. The [two sides of a cut](spectrum/spectrum.pdf#page=5) explain why a missing direction cannot be the product of a triple and a four-qubit state.

To [test your own words](fano/checks/README.md), give the program exact amplitudes. It checks every low-weight Pauli and can sometimes find an additional logical state or rule out all superpositions at once. A separate verifier checks proposed constructions by erasing qubits.

For the link with entanglement, see [how errors reach 26 of 32 dimensions](reach/reach.pdf#page=2) from a five-qubit W state. The [classifier](reach/checks/README.md) finds explicit invertible one-qubit matrices for all genuine five-qubit states reaching at most 28 dimensions. The independent verifier checks every amplitude.

[Three edge differences](border/border.pdf#page=5) reduce a question about every complex combination of three states to a determinant. The [worked examples](border/border.pdf#page=7) include a plane containing a state of matrix rank eight across three versus four qubits.

[The pair graph](fields/fields.pdf#page=2) turns a forbidden measurement on two sites into an edge. The [worked example](fields/fields.pdf#page=13) uses 35 sums to test a continuum of vectors with no single forbidden measurement common to a particular pair.

[The two arrays](cuts/cuts.pdf#page=2) show what changing a row label from two bits to three reveals about a missing state. The [moving example](cuts/cuts.pdf#page=21) needs a different product line for each member of a complex family.

[Figure 1](spaces/spaces.pdf#page=2) represents a whole qutrit by one point on a sphere. [Two eight-dimensional examples](spaces/README.md#two-searches-that-begin-the-same-way) show why the same first three steps can lead to different conclusions.

</details>

## The problem

[QIQCOP op_4765bc6f2ac91d46](https://qiqc-op.com/problem/op_4765bc6f2ac91d46/) is [P14](../../RESEARCH_PLAN.md#p14) here. It asks whether an arbitrary error on one unknown qubit can be corrected without assistance on a three-dimensional subspace. The target over the complex numbers is

$$
 V\in\mathbb C^{128\times 3},\qquad V^\dagger V=I_3,\qquad
 V^\dagger E V=\frac{\operatorname{tr}(V^\dagger E V)}3 I_3 .
$$

The last equality is required for all 21 weight-one and 189 weight-two Paulis. The scalar may depend on the Pauli. No assumption about reality, purity, stabilizers or permutation symmetry is part of the problem.

## Can a failed encoder be repaired inside its span?

Take the three columns and add their spin reversals. The [reconstruction theorem](spaces/spaces.pdf#page=1) tests every complex three-plane in that enlarged space, including those with nonzero Pauli means. In six dimensions the pair tests leave no solution, two spin partners or a great circle. The 21 single-site tests preserve those alternatives. Returning to the original span can also leave one point.

The [calculator](spaces/checks/README.md) accepts dense or sparse exact columns. It can reduce larger spaces, prove exclusions and bound how far an exact code must extend outside a proposed space. The [reading guide](spaces/README.md) gives the exact limits. Here the leftmost Pauli letter acts on the leftmost bit. Reverse the letters when comparing with the two sign tables below.

## How entangled must a missing state be?

Start with a hypothetical code and its spin reversal. Include both original spaces and their images under every weight-two Pauli. A nonzero vector orthogonal to the entire span must have [at least one rank-four pair](cuts/cuts.pdf#page=1). On any partition into three and four sites, write the 128 amplitudes as an eight-by-sixteen array. In every local basis, any choice of one row and one column [misses a nonzero amplitude](cuts/cuts.pdf#page=2).

The [span calculator](cuts/checks/README.md) checks the polynomial conditions on all complex combinations of supplied generators. The error images could still fill all 128 dimensions, leaving no vector to test.

## What survives a measurement on one qubit?

Keep the two unnormalized vectors on the remaining six sites. Spin-reverse the second by conjugating it and applying $Y$ at every site. Apply the same linear combination of the identity and the eighteen single-site errors to both. If the squared magnitudes of its coefficients sum to one, the [combined squared response](fields/fields.pdf#page=1) is strictly greater than $1/40$. This holds in every measurement basis, for every logical input.

A second result concerns directions perpendicular to the code, its spin reversal and all their weight-two Pauli images. Join two sites if a nonzero entangled measurement bra there kills a proposed direction. The graph of any nonzero missing direction must be disconnected. If six vertices are connected, all six pairs to the remaining site must have rank four. The [graph calculator](fields/checks/README.md) tests complex spans with exact arithmetic. A zero-dimensional kernel remains possible.

## Could a missing direction be a limit of simple sums?

Take the code, its spin reversal and the images of both under all Pauli errors of weight two. A missing direction is a vector perpendicular to this combined span. Every nonzero missing direction would have [tensor border rank at least four](border/border.pdf#page=2). This even rules out approximations by three product terms with unbounded coefficients. The proof treats all four possible ways three product states can converge.

For [three specified states](border/checks/README.md), a test of their simultaneous error images can rule out every nonzero complex superposition. The calculation also works with entangled generators. A failed rank test is inconclusive. These are restrictions on a possible kernel. The kernel could still be zero.

## How much can the errors miss?

On a genuinely entangled state of $n$ qubits, reaching the fewest possible dimensions with errors on at most $t$ sites characterizes the [W state up to invertible local maps](reach/reach.pdf#page=1). One value of $t$ between $1$ and $n-2$ suffices. The [five-qubit classification](reach/README.md) includes a family determined by four points on the projective line.

In the seven-qubit question, combine a proposed code and its spin reversal and add all the weight-two Pauli images of both. The [new cut theorem](reach/reach.pdf#page=3) proves that no missing vector can factor between two sites and five sites. The earlier result already ruled out products across three and four. The enlarged span might still have no missing vectors at all.

## Can a known word be the start of a new code?

In the four-dimensional complex span of the [Steane family](fano/README.md), the words admitting a second protected state are exactly those on the known circle of code spaces. For most starting words on that circle there is just one possible second line. On six exceptional lines there can be infinitely many choices. The [worked example](fano/fano.pdf#page=12) shows how changing the phase of one amplitude changes the second state.

No third state can be added, even when the other states are sought in the full 128-dimensional space. More generally a three-dimensional code cannot contain a single nonzero word obtained from this span by applying arbitrary invertible matrices to individual qubits. A putative code could still avoid all these words.

## What can the pair operator miss?

From the common Pauli means of weight two form $H=3I+\sum_E r_E E$. Its range is exactly the span of the code and its spin reversal together with the images of both under the 189 weight-two Paulis. The third smallest eigenvalue exceeds $1/16$. Thus the span has dimension 126 or 128.

If there is a missing plane, every unit vector in it has squared pair correlations summing to more than 15.46. None factors between any three sites and the other four. None satisfies four independent commuting Pauli checks, or even three on disjoint pairs, in any choice of local axes. These claims concern [vectors orthogonal to the span](spectrum/README.md), distinct from codewords. For a pure code the operator would simply be $3I$.

## Could the pair histograms force a missing string?

**No.** Keep the 21 two-bit histograms from a local measurement. There would be a joint probability distribution with precisely those histograms and probability at least $1/32\,000\,000\,000$ for each seven-bit string. This compatible distribution can differ from the observed distribution. A chosen state can have zero probability on a chosen string.

More generally, for each commuting family of one- and two-qubit observables, a single positive definite state realizes all the measured means. No codeword could lie in the lowest or highest energy space of a nonconstant sum of such terms. See the [proof and interaction graph](marginals/marginals.pdf#page=3), [integer bounds](marginals/marginals.pdf#page=11) and [verification guide](marginals/checks/README.md).

## How large must the pair correlations be?

Let $A_1$ be the sum of the squares of the 21 single-qubit Pauli expectations, and $A_2$ the corresponding sum for the 189 pairs of axes at distinct sites. Every unit codeword has the same two lists. The [correlation bound](correlations/correlations.pdf#page=1) gives

$$
\sqrt{A_2}\ \ge\ \frac{10000}{3333}A_1 .
$$

A product of the single-qubit marginals on every pair would give $\sqrt{A_2}\le\sqrt{3/7}\,A_1$. Both can hold only when $A_1=A_2=0$. The [proof](correlations/README.md) permits arbitrary complex subspaces and prints all 36 directions needed to reconstruct its rational certificate. It leaves the pure case and part of the impure case open.

## What would a single error do?

The 66 columns of $E_i V$, for the identity and 21 single-site Paulis, have Gram matrix $G\otimes I_3$ where $G_{ij}=\mathrm{tr}(VV^\dagger E_i E_j)/3$. The [spectral theorem](axes/axes.pdf) gives

$$
  0.1 I_{22}\prec G\prec 1.87 I_{22}.
$$

The theorem covers arbitrary complex encoders, including the possibility that the error images start out dependent. The lower bound rules out that dependence. The proof of both bounds uses the imaginary entries of $G$.

The same paper shows that a product of local unitaries acting by a common phase on the code must be scalar on the entire space if the sum of squared low-weight means is at most $3\cdot 10^{-11}$. This holds in particular for a pure code, where all 210 means vanish. The action on the three-dimensional logical space can also be constrained.

## How probable could a single outcome be?

Choose any unit codeword and measure each qubit in any local orthonormal basis. Every bit string must have probability **strictly below 0.167729**. For a pure code the bound improves to $1/8-10^{-9}$, again strict. If only the measured pairs are uniform in one basis, at most one string in that basis could attain $1/8$, even when the input is chosen separately for each string.

The [product probability paper](probability/probability.pdf) gives a family of individual states attaining $1/8$ with maximally mixed pairs. They cannot be part of such an encoder. The contradiction uses both orthogonal companion directions and an exact bound on a fourth trace.

## Could the outcomes of one word correct a classical bit flip?

**No, for a qutrit.** Choose any nonzero encoded word and any product of local orthonormal bases. Two distinct bit strings of positive probability must agree on at least five of the seven sites. Otherwise disjoint single-error balls would force the quantum dimension to be at most two. The Steane code reaches two, even with one word supported on the full sixteen-point Hamming code.

The [proof](separation/separation.pdf) does not impose a common support or a stabilizer structure. It treats singular Gram matrices directly. The last step for the Hamming code allows unequal amplitudes and needs no assumption that the code is pure.

## How many outcomes could one state have?

A measurement of seven qubits returns a seven-bit string. There are 128 strings. Even if the input and all seven measurement bases are chosen to make as many probabilities as possible vanish, **at least 11 strings** must remain possible. In a pure code, **at least 19** must remain possible. Purity means that every pair of qubits is completely mixed on every input.

For example, three independent parity equations on the measured bits would leave only 16 possibilities. That rules out even one such state in a pure code. The [proof](sparse/sparse.pdf) also treats checks that use different axes at the same site.

See the [general support bound](support/support.pdf), the [guide to the stronger pure-code results](sparse/README.md) and the [two verification programs](sparse/checks/README.md).

## How many checks can have certain answers on one input?

**At most four independent Pauli checks.** Five would restrict a state to four dimensions. The [five-check paper](nullity/nullity.pdf) rules out even one encoded state in any such space. The other two logical directions may range over the full space of 128 dimensions. The result applies to arbitrary complex codes and to all choices of local axes, even when some of the 210 error averages are nonzero.

This also limits measurements in an entangled basis. Measure seven commuting, independent Pauli checks. At least four strings of answers must remain possible on every input. If there are exactly four, their bitwise exclusive-or must be nonzero. See the [guide](nullity/README.md) for why this leaves the existence question open.

**In a pure code at least five strings must remain possible.** The [five-outcome paper](outcomes/outcomes.pdf) rules out the last four-string configuration. The proof tests whether a state with these four outcomes can be accompanied by two more independent columns. It allows an entangled stabilizer basis, arbitrary local rotations and arbitrary complex amplitudes. The [guide](outcomes/README.md) compares the four bounds for separate and joint measurements. The case of four outcomes with nonzero local Pauli averages remains open.

## Which products of one-qubit gates could preserve the code?

The [transversal group theorem](orders/orders.pdf) rules out physical projective orders three, four and six. Every preserving product would square to a scalar on the full space. A single choice of local bases turns the whole group into commuting Pauli words up to phase. There would be at most **eight physical classes** and **four logical classes**. In a pure code the action would be faithful, leaving at most four physical classes.

These statements assume neither a stabilizer construction nor vanishing low-weight means. They do not require a nontrivial symmetry to exist. Allowing permutations as well gives a separate bound of 576 on the order of the full group modulo global phase.

## How much space would the errors occupy?

The [error-span paper](extension/extension.pdf) proves that the identity and all 210 errors applied to the three columns would span **at least 124 of the 128 dimensions**. The proof retains the projector onto the 66 single-error images. The [new Gram bounds](axes/odd.tex) imply that at least 124 eigenvalues of the sum of the 211 image projectors exceed $4\cdot10^{-8}$, improving the earlier threshold $10^{-11}$. The images fill the entire space if the sum of squared low-weight means of the normalized projector is at most $17/2500$. This includes pure codes. In that case no additional state could remain distinguishable from the code after an arbitrary single-qubit error.

Removing any one test permits dimension four. On every three-plane in any such four-dimensional solution, the omitted compression is more than $651/1000$ from the scalars in operator norm for a single-site omission, and exactly one away for a pair. Thus no restriction to three columns restores the last equation. A general qutrit code need not have a four-dimensional extension.

## How close could a code come to a stabilizer subspace?

On the maximally mixed logical input, every stabilizer subspace of dimension at most 32 would have probability **strictly below $61/62$**. The bound holds after arbitrary local changes of basis. The [companion paper](leakage/proximity.pdf) includes approximate encoders. For any specified joint outcome of two independent commuting Pauli checks it proves

$$
62\delta+77\varepsilon>1.
$$

Here $\delta$ is the probability of missing the specified outcome and $\varepsilon$ is the largest Frobenius norm of a traceless compression in the displayed equations, divided by $\sqrt3$. The tests use the axes of the checks. At zero error this choice of axes is immaterial. The argument covers all check types, including the seven exceptions in [Zhang and Cui](https://github.com/OpenRSI-Foundation/physics-commons/issues/2176). No hypothesis forces an arbitrary solution to concentrate in one of these subspaces.

## Further results in the main paper

| Question | Conclusion |
| --- | --- |
| Can the 66 error images be dependent? | No. For the identity and all single-qubit Paulis the error Gram matrix is strictly greater than $10^{-4}I_{22}$. The image vectors are independent even for any other distinct Pauli family whose pairwise products have weight at most two. |
| Could a single codeword come from a stabilizer construction? | No nonzero codeword can lie in a [stabilizer subspace of dimension four or less](nullity/README.md), even after arbitrary local basis changes. The stabilizer subspace can have any distance. |
| How many sites are needed for recovery? | Any five suffice. No four suffice. With four sites retained, entanglement fidelity is below $0.934$, or below $0.850467$ under purity. With three retained, the bounds are $0.498$ and $0.455$. Every two-site marginal of every codeword has least eigenvalue greater than $0.013$. |
| Could three qubits recover a qubit within the qutrit? | Every decoder on a triple has entanglement fidelity below $0.928$ on each logical two-plane. On the complementary four sites some Pauli distinguishes two orthogonal inputs in that plane by a difference in means above $0.114$. |
| Can measurements on five sites identify the state? | Yes, given the encoder and repeated preparations. Any two of the weights three, four and five suffice on every five-site set. For a unit traceless logical variation the squared response exceeds $1/100$. |
| When do weight-four measurements alone suffice? | On at least 14 of the 21 five-site sets, including at least four of the six erasures through any given qubit. At least 11 sets have squared response greater than $1/14$ in every unit traceless direction. Each set reveals 5, 7 or 8 real parameters. Under purity each reveals at least 7 and at least 15 sets reveal all 8. |
| What if only four sites remain? | At least three independent real parameters are observable on every set, or at least six in a pure code. The normalized projector has reduced rank at least seven on every set, at least nine in the pure case. |
| Can one restrict measurements by a chosen site? | Yes. At each weight from three to seven, the Paulis meeting a specified site suffice for tomography. So do those avoiding it at each weight from three to six. |
| Which four-site sets carry information at exact weight four? | On at least 34 of the 35 sets, some Pauli supported on the whole set has nonscalar compression. If one set is exceptional, its spin-averaged marginal has rank between eight and twelve, with unequal nonzero eigenvalues. |
| Could the symmetry group treat all seven sites equivalently? | No. Even with arbitrary local corrections, the permutations must act intransitively. The full physical symmetry group modulo phase is finite and solvable. Its only possible prime divisors are 2 and 3. The permutation image has order dividing 144, so it admits no cycle of length five or seven. |
| How much transversal symmetry could survive? | Modulo global phase, at most one nonidentity product of local unitaries acts as a scalar on the code. It must be an involution acting on exactly five sites. After aligning these axes, all 16 allowed five-bit outcomes must occur. Each leaves an isometry to the other two qubits up to scale. Each physically nonscalar product unitary preserving the subspace needs at least four nonscalar factors. The earlier list of possible orders is narrowed to $\{1,2\}$ in the [transversal group paper](orders/orders.pdf). |
| What can three qubits measure exactly? | At most one nontrivial binary projective measurement up to exchanging the outcomes. It would require a joint effect with negative partial transpose on at least two cuts. No local protocol with classical communication can implement it. In a pure code no triple can implement it at all. |
| How entangled would the encoding have to be? | Every word has Schmidt rank at least seven across some three-versus-four split. With the logical index kept on the side of three qubits, the encoding tensor has Schmidt rank at least thirteen on at least two splits. |
| What would purity force? | The code would be orthogonal to its spin reversal. The weight-three mass $A_3$ of the normalized projector would satisfy $0.049839<A_3\le1/3$. |
| How spread out are the spin-reversed transitions? | At every physical site the pairings span all three alternating forms on the code. The sum of squared pairings there exceeds $0.015528$ on every orthonormal logical pair. At least 11 physical pairs contribute, at least 17 under purity. |
| What do the pure cubic relations give on pairs? | Each of the 21 pair contractions has the form $W_{ij}=w_i+w_j$. The seven vectors sum to zero, have total squared norm $9/5$ and span a complex space of dimension at least three orthogonal to every single-error image. |
| How large is the span of the single-error contractions? | The 21 vectors obtained by applying single errors with coefficients from the spin-reversed pairings span at least 15 complex dimensions. In a pure code they span at least 16, or at least 18 when $A_3>14/45$. |
| Can one test be removed? | For **each** of the 210 possible omissions the largest dimension becomes exactly **four**. A three-column example also passes exactly the remaining 209 tests. |
| Can a short sum-of-squares certificate decide nonexistence? | There is no refutation through degree eight in the real and imaginary amplitudes for the scalar-compression equations. This remains true with the eight weight equations fixed to the specific rational values in the paper. A second degree-eight obstruction holds even with purity, the specified spin and weight equations, and the cubic pair relations. |

Fidelity is the probability of passing a maximally entangled projection test after encoding one half of the pair, erasing the missing sites and decoding. Theorem 30.1 uses a bound on arbitrary channels from three qubits to a qutrit. For four retained sites under purity, the separate spectral estimate in Corollary 7.2 gives the stronger value quoted above.

The implications for a full encoder are conditional on its existence. The one-test deletion theorem and the limitations of the indicated polynomial proof systems hold unconditionally.

## Exact tests

Use Python 3.11 or newer. The calculations on support, classical distance, product probabilities and stabilizer nullity also use C++17 with signed and unsigned 128-bit integers, population counts and trailing zero counts. The checks use integers and rational arithmetic, with no optimizer or network access. From this directory run

```sh
python3 -I -B checks/run.py
python3 -I -B checks/negative.py
python3 -I -B leakage/checks/run.py
python3 -I -B extension/checks/run.py
python3 -I -B axes/checks/run.py
python3 -I -B orders/checks/run.py
python3 -I -B support/checks/run.py
python3 -I -B support/checks/negative.py
python3 -I -B separation/checks/run.py
python3 -I -B separation/checks/verify.py
python3 -I -B probability/checks/run.py
python3 -I -B probability/checks/verify.py
python3 -IB sparse/checks/run.py
python3 -IB sparse/checks/verify.py
python3 -IB sparse/checks/eighteen.py
python3 -IB sparse/audit/extra.py
python3 -IB sparse/checks/equator.py
python3 -IB sparse/audit/exterior.py
python3 -IB sparse/checks/damage.py
python3 -IB nullity/checks/run.py
python3 -IB nullity/audit/verify.py
python3 -I -B checks/paper.py --replay
```

The last command rebuilds the main paper and also needs pdfLaTeX. It unpacks the source bundle in a temporary directory, checks every member, compiles the paper and runs the proofs from the extracted files. See the [verification instructions](checks/README.md) for individual checks and the [Lean instructions](lean/README.md) for formal coverage.

Separate rebuilds and independent calculations are available for [Pauli checks](leakage/README.md#reproduction), [error spans](extension/README.md#reproduction), [spectra and symmetries](axes/README.md#reproduction), [transversal groups](orders/README.md#reproduction), [individual codewords](support/README.md#reproduction), [classical distance](separation/README.md#reproduction), [product probabilities](probability/README.md#reproduction), [pure-code support and nullity](sparse/README.md#reproduction), [five checks on one word](nullity/README.md#reproduction), [stabilizer measurements](outcomes/README.md#reproduction), [pair correlations](correlations/README.md#reproduction), [pair marginals](marginals/README.md#reproduction), [the pair spectrum](spectrum/README.md#reproduction), [codeword completion](fano/README.md#reproduction), [small local error spans](reach/README.md#reproduction), [tensor border rank](border/README.md#reproduction), [local fields and pair constraints](fields/README.md#reproduction), [pair ranks and cuts](cuts/README.md#verify-and-rebuild) and [reconstructing qutrit codes](spaces/README.md#verify-and-rebuild).

[One missing single-site test](checks/one.txt) and [one missing pair test](checks/two.txt) are explicit $128\times 3$ sign tables. Divide by $\sqrt{128}$. They are negative controls for the full problem. The required failures are `IIIIIIX` and `IXXIIII` respectively. The leftmost letter acts on bit zero of a row number. The [direct checker](checks/candidate.py) also accepts a new matrix in the documented Gaussian-integer format.

## Remaining gap

A subspace could avoid every excluded intersection and have only the identity as a physical symmetry modulo phase. Rank degeneracy is impossible, but a nonsingular error Gram matrix can still have nonzero off-diagonal entries. The pure case and the case of nonzero low-weight expectations both remain open. A positive truncated moment functional need not arise from any matrix $V$. Only a verified solution of all the equations or an argument excluding every remaining complex subspace would distinguish the two possible dimensions.

[Methods and failed approaches](ROUTES.md) describe the scope of the searches and where the argument stops. The manuscript credits the prior authors and the use of OpenAI Codex in derivation, computation, independent verification, formalization and writing. The paper and scripts are research materials. No peer review or external acceptance is claimed.
