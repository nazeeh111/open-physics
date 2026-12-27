# From qubit–qutrit states to qutrit comparisons

[The paper](../paper/cover.pdf) · [All-rank reduction](Cover.md) · [Statement](CQC/ComparisonInputs.lean) · [Acceptance](ComparisonAcceptance.lean) · [Axiom report](comparison-axioms.txt)

## Formal scope

The conclusion of `CQC.Cover.Application.all_from_comparisons` concerns two pairs of locally mutually unbiased projective bases and **any** trace-one positive semidefinite complex matrix of order six. Let $G_2$ be the quantum mutual information minus the sum of the two classical mutual informations in bits. For signed qubit means $x,z$ and variances $a^2,b^2$ of the corresponding conditional means, put $V=z^2a^2+x^2b^2$. The theorem gives

$$
(\log 2)G_2\ge 10^{-14}V,\qquad G_2\ge0,
$$

and characterizes equality by products and the two perfect-record alternatives of the [main proof](CQC/CoverReduction.lean). The companion theorem `relative_from_comparisons` gives the [relative bound](CQC/CoverRelative.lean) under the same hypotheses.

**This implication is conditional.** The ten [small-square comparisons](SquareProof.md) and both [cap endpoints](CapProof.md) have since been proved. The [closed-region conclusions](Regions.md) include every rank. [Tiles](Tiles.md) gives the more detailed form of the remaining comparisons. The current proof takes the following four arguments before the state or bases. None quantifies over a qubit–qutrit density operator.

| Hypothesis | Domain and required conclusion | Proved implication |
| --- | --- | --- |
| [SmallChecks](CQC/SmallCorners.lean) | Ten trace comparisons for four vertices, with unrestricted real parameters, centered scores and a positive semidefinite qutrit state | [Small square](SmallSquare.md) |
| [Weyl.Test 0](CQC/WeylCap.lean) | Nonnegativity of the first real trace polynomial on Hermitian Fourier coefficients with the prescribed score interval and two centering equations | [Cap](Edge.md) |
| [Weyl.Test (1/20)](CQC/WeylCap.lean) | The other endpoint on the same domain | [Qutrit coordinate reduction](Weyl.md) |
| [Boxes.Checks](CQC/BoxRegion.lean) | At each admissible point of each listed tile, for every legal qutrit and pair of score vectors, exhibit one of two returns | [Rectangle reduction](CQC/BoxReturn.lean) |

A finite list of *forms* does not make nonnegativity on their continuous domains automatic. The [packed positivity proofs](Gram.md) and the [coefficient identities](Ledger.md) explain how the fixed polynomial conditions can be verified. The application must identify the particular forms, with all scales and centering terms, and supply the data for the comparisons. Likewise, the [geometric cover](CQC/CoverReduction.lean) does not imply that each tile passes its local inequalities.

The [fair and supporting-plane cases](Sector.md) are independent of these four inputs. The [binary and information estimates](Information.md) and [signed trials](Trials.md) apply in the interior where their inverses are defined. The global reduction uses continuity for singular states and an independent treatment of the axes for equality. The proof makes no assumption of strictly positive measured probabilities at the all-rank interface.

## How the rectangle return is obtained

[Readout](CQC/BoxReadout.lean) stores a qutrit basis and three real scores. Legality includes centering in a trace-one state $C$, the two spectral bands after the means are restored, and mutual unbiasedness of the frames. The [trial](CQC/BoxTrial.lean) has a positive weight $h$, a scalar support on the open disk, three Hermitian matrices and two signed moment inequalities. [PriceSchur](CQC/PriceSchur.lean) proves the moment bounds for both signs, including singular positive semidefinite blocks. [PriceMoments](CQC/PriceMoments.lean) and [PriceRelax](CQC/PriceRelax.lean) transport them to the actual quantum rows.

A trial returns an initial trace expression minus the quadratic price of its trial matrix divided by $h$. The return is bounded above by $2h(\log 2)G_2$. One can combine two orders, or combine the reverse order with the less expensive one-coordinate estimate. In either case [collect](CQC/BoxReturn.lean) uses the strictly positive sum of the weights. A weighted average return at least $V/200000000$ yields $(\log 2)G_2\ge V/400000000$. [Ordering](CQC/BoxOrdering.lean) and [sign changes](CQC/BoxFlip.lean) justify the ordered, positive-mean domain for the rectangles.

For the seven features

$$
U,\quad V',\quad U^2,\quad (V')^2,\quad X=U\circ V',\quad U\circ X,\quad V'\circ X,
$$

write $A$ for the arithmetic pairing and $\Gamma$ for the Simpson pairing, with $V'$ denoting the second score operator. [PriceFactor](CQC/PriceFactor.lean) represents $\Gamma$ and $A-\Gamma$ independently by real Gram coordinates. [The bordered comparison](CQC/PriceComparison.lean) applies one real quadratic test to each family and eliminates the auxiliary variables. For a [valid certificate](CQC/BoxCertificate.lean), the implication has the form

$$
 A(N)-\Gamma(D)+\theta\ge0
 \quad\Longrightarrow\quad
 A(E)+\Gamma(F)+\theta\ge
 A(kk^\top)/\lambda+\sum_j\Gamma(m_jm_j^\top)/h_j .
$$

Here $\lambda>0$ is the pivot, each $h_j>0$, and the notation for a pairing on a coefficient matrix denotes the entrywise contraction. Zero auxiliary columns are allowed. [Bounded](CQC/BoxBounded.lean), [unrestricted](CQC/BoxUnrestricted.lean) and [tail](CQC/BoxTail.lean) give the three sufficient implications. They explicitly require the trial identities, matrix tests and other inequalities displayed in their hypotheses.

[Pivot](CQC/ScalePivot.lean) proves containment after a piecewise change of scale, including the value at the switch. [Feature scaling](CQC/ScaleFeature.lean), [the degree split](CQC/ScaleCone.lean) and [transfer](CQC/ScaleTransfer.lean) implement both orders for bounded scores and the unrestricted first score. For the latter the nonnegative quadratic is tested against a moment triple $(a,b,d)$ with $a,d\ge0$ and $b^2\le ad$. The proof treats $a=0$ separately. [Finite combination](CQC/ScaleSum.lean) allows nonnegative weights and corrects the feature permutation when the two scores are exchanged. The well-definedness of this transfer does not provide the input atom inequalities.

## Replay

In the pinned Lean project run

~~~sh
lake build CQC.ComparisonInputs CQC.BoxUnrestricted CQC.BoxBounded CQC.BoxTail CQC.ScaleSum
for entry in Check Comparison Box
do
  stem=$(printf '%s' "$entry" | tr '[:upper:]' '[:lower:]')
  lake env lean -DwarningAsError=true "$entry"Acceptance.lean > "$stem"-check.txt || exit 1
  cmp "$stem"-check.txt "$stem"-axioms.txt || exit 1
done
~~~

[CheckAcceptance](CheckAcceptance.lean) retains the direct physical cap comparisons and regional tile hypothesis. [ComparisonAcceptance](ComparisonAcceptance.lean) uses the four more elementary inputs above. [BoxAcceptance](BoxAcceptance.lean) exercises the pivot, its two branches, a negative endpoint score and the singular moment case. The reports check transitive axiom dependencies. They do not prove the premises of an implication.

Nazeeh Abdul-Hadi directed this work. Codex formalized and tested the reductions in the two coordinated developments. The cap, Weyl, packed Gram and cancellation proofs are credited in [Edge](Edge.md), [Weyl](Weyl.md), [Gram](Gram.md) and [Ledger](Ledger.md). The other development contributed the shared all-rank and analytic arguments, the small-square and rectangle reductions, and this integration. The mathematical sources and earlier results are credited in the [paper](../paper/cover.tex) and [project history](../README.md).
