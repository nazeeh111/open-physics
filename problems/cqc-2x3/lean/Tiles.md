# From the fixed comparison catalogue to all ranks

[Theorem](CQC/TileTarget.lean) · [Paper](../paper/cover.pdf) · [Tests](TileAcceptance.lean) · [Axiom report](tile-axioms.txt)

## Precisely what is proved

The theorem `CQC.Cover.Application.all_from_catalogue` is a **conditional** theorem about two actual Born tables and spectral entropies in bits. Its physical arguments are just a pair of complementary projective settings and a positive semidefinite trace-one matrix on the qubit–qutrit system. Its conclusion combines the quantitative defect bound, the requested inequality and the exact equality classification. The proof of the relative estimate uses the same comparison inputs. The [boundary argument](Cover.md) includes singular joint and marginal states.

The comparison arguments are independent of the particular state in the conclusion.

| Argument | Statement | Verification route |
| --- | --- | --- |
| Small square | Ten fixed polynomials indexed by $0\le j\le i<4$ | [All ten proofs](SquareProof.md) use the [signed reduction](SmallSquare.md) and [normalization](SquareTrace.md) |
| Cap | Two fixed polynomials at $0$ and $1/20$ | [Both endpoint proofs](CapProof.md) are supplied by the regenerated modules |
| Atom tests | [44 bounded and 33 unrestricted comparisons](RectCatalog.md) | [All 77 proofs](FixedComparisons.md) apply the [signed matrix and coefficient rules](Rectangles.md) |
| Tile conditions | At every admissible point of each tile, real data pass at least one of the three local tests | [Scalar certificate](CQC/AssembleCertificate.lean), [disk support](Disk.md) and [contact estimates](Contact.md) |

The table distinguishes the premises of this reusable theorem from proofs of particular premises supplied in separate files. In particular, `TileConditions` is a statement about a continuum of real points. Covering the region by finitely many tiles does not itself verify those conditions. Each local test includes the weights, scalar identities, moment matrices, two quadratic forms and support on the open disk. The [dyadic interval rules](Grid.md) include a signed moment example. The [joint application](Regions.md) supplies both the small-square and cap inputs. It still requires the fixed atom proofs and the local conditions uniformly on the tiles. The paper's [separate arithmetic verification](../checks/cover/README.md) is outside the Lean kernel.

## Why the coefficient tests suffice

Let $U,V$ be the two centered qutrit scores, let $X=U\circ V$ denote their Jordan product, and form the tuple

$$
Z=(U,V,U^2,V^2,X,U\circ X,V\circ X).
$$

A row $b$ represents $\sum b_iZ_i$. [AssembleForms](CQC/AssembleForms.lean) proves that the symmetric coefficient matrix $(bd^\top+db^\top)/2$ represents the pairing of rows $b,d$ for both the arithmetic and the Simpson forms. [AssembleScores](CQC/AssembleScores.lean) converts the degree-four spectral polynomial and the localizing term to these pairings. [AssembleLayout](CQC/AssembleLayout.lean) gives both orders and both changes of units on the same tuple. The odd lift uses no fourth-degree feature because the last diagonal entry of its three-by-three coefficient matrix is zero. [AssembleMoments](CQC/AssembleMoments.lean) proves the lift entry by entry.

[AssemblePlan](CQC/AssemblePlan.lean) now evaluates the trial row and the initial trace expression of the [signed trial](Trials.md) exactly. The support polynomial is normalized by $Z_0^2$ and the mixed polynomial by $Z_0$, where $Z_0$ denotes the second positive qubit mean for that trial order.

* In the [bounded system](CQC/AssembleBounded.lean) both columns and both coefficient matrices are constructed explicitly. Reversing the order exchanges both the quadratic and the cubic coordinates.
* In the [unrestricted system](CQC/AssembleUnrestricted.lean) the first score is divided by the smaller qubit mean $x>0$. The column identities separate the leading term $hV$, the remainder multiplied by $x^2$ and the reverse column multiplied by $x$. The expansion of the upper terms uses a separate positive pivot.
* The [tail system](CQC/AssembleTail.lean) keeps the reverse column and pays for the other order using the single-coordinate bound. [AssembleScaled](CQC/AssembleScaled.lean) proves the rescaled row and quadratic identities used in both of the last two systems.

For a bounded atom the two orientation weights are nonnegative. For an unrestricted atom the three weights $(a,b,d)$ satisfy $a,d\ge0$ and $b^2\le ad$. This permits $b<0$ and permits $a=0$. [AssembleAtoms](CQC/AssembleAtoms.lean) derives the varying coefficient inequalities from the fixed ones. [TilePivots](CQC/TilePivots.lean) proves both inequalities for each rounded pivot. [TileLabels](CQC/TileLabels.lean) identifies every resulting atom proposition with the corresponding catalogue statement. The [earlier comparison guide](Comparisons.md) explains the move from a qutrit return to the information inequality.

## Reproduction and credit

In the pinned project run

~~~sh
lake build CQC.TileTarget
lake env lean -DwarningAsError=true TileAcceptance.lean > tile-check.txt
cmp tile-check.txt tile-axioms.txt
out="$(mktemp -d)"
python3 -IB certificates/layouts.py CQC/RectCatalog.lean "$out"
cmp "$out/TilePivots.lean" CQC/TilePivots.lean
cmp "$out/TileLabels.lean" CQC/TileLabels.lean
~~~

The [generator](certificates/layouts.py) checks the ordered list of labels before emitting the two modules. The acceptance file tests the cardinalities, examples from all three families and a rejected moment triple. The axiom report records the proof dependencies, including the actual application theorem.

Nazeeh Abdul-Hadi directed the investigation. Codex formalized the assembly, normalization and coefficient identities. The companion development provided the fixed polynomial catalogue, Weyl representation, Gram verification and cap endpoint proofs. The mathematical estimates and archived inputs are credited in the [paper](../paper/cover.tex) and the [project history](../README.md).
