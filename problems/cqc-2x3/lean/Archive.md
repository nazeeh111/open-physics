# From the recorded trials to the entropy inequality

The [combined table test](Table.md) instantiates the two numerical checks at all 1,753 addresses. The implications in this page apply to general choices of witnesses as well.

[Statement in bits](certificates/CQC/ArchiveConclusion.lean) · [Certificate formulation](certificates/CQC/ArchiveWitness.lean) · [Dependencies](certificates/archive-axioms.txt) · [Combined replay](certificates/archive_replay.py)

## Exact scope of the deduction

The main application in this directory takes a positive semidefinite complex matrix of order six and trace one, and two unitary bases on each side. The two local squared overlaps are $1/2$ and $1/3$. Its [information functions](Support.md) sum over strictly positive cells or eigenvalues, with multiplicity. Thus a vanishing marginal probability never occurs in a logarithmic denominator.

The [general implication](certificates/CQC/ArchiveConclusion.lean) has three mathematical inputs in addition to the state and bases. The [final application](PhysicalReplay.md) supplies the first and reduces the other two to a single calculation with fixed inputs.

| Input | Required statement |
|---|---|
| `AtomTests` | The two families of [fixed qutrit comparisons](RectCatalog.md) hold for all their labels. |
| `MatrixTests` | At every admissible point of every recorded entry, both [compressed matrix forms](MatrixReduction.md) are positive semidefinite. |
| `DiskTests` | Each required [disk support inequality](DiskChecks.md) holds at every such point. |

Here a point has interpolation parameters $u,v\in[0,1]$, ordered absolute qubit means $0<x\le z$ and $x^2+z^2<1$. The predicates quantify only over the actual [itinerary](RecordedProof.md). The [103-module calculation](RectangleChecks.md) has already supplied the geometry, record restrictions, signed moment matrices, scalar costs and the pivot and deletion conditions. The [regional proof](Regions.md) supplies the two cap endpoint tests, the ten square comparisons and the limiting arguments.

Write $G_2$ for the quantum mutual information minus the sum of the two measured mutual informations in bits. The classification theorem gives the original inequality, the equality criterion in the [paper](../paper/cover.pdf), and $(\ln 2)G_2\ge 10^{-14}V$ for the [variance reserve](CQC/CoverBasis.lean). The relative theorem gives $G_2\ge s I_2(A:B)/(1+s)$ with $s=10^{-14}x^2(1-z^2)$. Both apply to mixed and singular states. Checking a theorem with the three inputs in its type leaves each of them to be supplied at the point of application.

## One numerical obligation for the two uniform tests

For a given entry the [witness](CQC/RectangleWitness.lean) consists of a [matrix subdivision](MatrixChecks.md) and a disk certificate. The disk proof can use a typed tree, a validated text input or a collection of vertical intervals. The two subdivisions can be different. In each one every child of a split has to pass. A lookup returns either a pair of certificates or no result. The verified predicate checks the result for each entry of each visit. A missing entry makes it false, even if all other tests succeed. No property of the code producing the lookup is assumed.

`checked_itinerary` converts a proof of the Boolean test on the concrete itinerary to the tile hypotheses. `Support.from_witnesses` uses that proof and the fixed comparisons to give the inequality with explicit measurement and spectral sums. These are implications. The witness file does not itself provide a passing lookup for the entire archive. For a calculation confined to [one rectangle](ClosedEntry.md), only that entry and the fixed comparisons are needed.

## From 5,421 visits to 1,753 tests

Some entries occur up to thirteen times in the itinerary. The [index generator](certificates/visit_index.py) puts the 26 files in lexical order and uses the row order inside each file. It gives each entry an address of type `Fin 1753`. Two independent checks in Lean justify using those addresses.

1. Expanding the addresses of a row gives precisely that row of the original itinerary. The equality is one of ordered lists and includes every repetition.
2. An address $i$ contributes the integer $2^i$. The bitwise OR of all these integers is $2^{1753}-1$. The [bit lemma](CQC/VisitIndex.lean) proves that bit $i$ is set exactly when $i$ occurs in the list. The count of visits alone could not rule out an omitted address.

The generated theorem `Index.exactly` proves the following equivalence for *any* predicate $P$ of an entry, where $e_i$ is the entry at address $i$.

$$
   \left(\forall i<1753,\ P(e_i)\right)
   \quad\Longleftrightarrow\quad
   \left(\forall s\in\mathrm{itinerary},\ \forall r\in s.\mathrm{entries},\ P(r)\right).
$$

The [application](certificates/CQC/IndexedCheck.lean) specializes this equivalence to both uniform estimates. A proposed plan assigns a pair of certificates, or an explicit missing value, to each of the 1,753 indices. `Index.missing` proves rejection if even one value is missing. `Support.by_index` requires a successful plan and the fixed comparisons. The [examples](IndexExamples.lean) include an empty index, repeated addresses, and two lists of equal length of which only one covers every index.

## Reproduce the implications

Use the pinned Lean 4.19.0 toolchain and Python 3.10 or newer from this directory. The first two commands cover the dependencies of the [cap and square](Regions.md) and the positive-support formulas. The next two include the recorded data and the numerical checkers.

~~~sh
lake build CQC.GramLift CQC.WeylRecords CQC.WeylSquareCheck
lake build CQC.TileTarget CQC.CapClassification CQC.ClosedSmall CQC.ExplicitBits
lake build CQC.TileLeaves CQC.CornerResidual CQC.FifthRest CQC.LastTests CQC.MatrixEntry
lake build CQC.RectangleWitness CQC.VisitIndex
out=$(mktemp -d)
lake env lean -DwarningAsError=true IndexExamples.lean > "$out/index.txt"
cmp index-examples-axioms.txt "$out/index.txt"
lake env lean -s131072 -DwarningAsError=true WitnessAcceptance.lean > "$out/witness.txt"
cmp witness-axioms.txt "$out/witness.txt"
lake env python3 -IB certificates/archive_replay.py "$out/joint"
~~~

The driver regenerates and checks 369 modules in dependency order. It compares the actual Lean output with the archived dependency reports for 550 declarations. This is a long calculation. To regenerate only the inputs, run the driver with `--generate-only` in a separate new directory. That option does not compile any proofs. The [finite verification in the paper](../checks/cover/README.md) is a separate calculation.

Nazeeh Abdul-Hadi directed the investigation. OpenAI Codex combined the coordinated work on the all-rank entropy reduction and supporting inequalities, the finite comparisons and geometric cover, and the two interval checkers. [Prior work and review status](../PRIOR.md) are recorded separately.
