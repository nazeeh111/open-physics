# How close is a state to equality?

[Illustrated paper](../paper/rigidity.pdf) · [LaTeX](../paper/rigidity.tex) · [Source and checks](../paper/arxiv/rigidity.tar.gz) · [The original inequality](../paper/cover.pdf)

Let $G_2$ be quantum mutual information minus the two measured classical mutual informations, all in bits. Fix the four local bases. Equality occurs at products and at [states with a classical record](../README.md#when-does-equality-hold). The new paper gives a quantitative converse.

* **Distance.** Every state lies within $10^5 G_2^{1/4}$ of an equality state in the full trace norm. The factor is conservative. The fourth root is necessary even with maximally mixed marginals and positive definite joint states.
* **Two observations.** Write $I_{X,2}$ and $I_{Z,2}$ for the two measured informations. The paper proves $G_2\ge 2\cdot10^{-16} I_{X,2}I_{Z,2}$. If the gap is very small and one observation reveals substantial information, the other must reveal little.
* **Aligned marginals.** When both reduced states are diagonal in the same joint setting, the paper gives a separate proof with optimal coefficient $1/24$ in natural units. Figure 2 shows how a cycle with six vertices compares the two kinds of outcome pairs used in this proof.

The global estimates use the [computer-assisted variance bound](../paper/cover.pdf). The aligned estimate and its sharpness example are analytic. The results allow mixed states of every rank, pure states and empty outcomes.

## A numerical example

The same table occurs in both measurements at $t=1/6$ in Figure 1.

| Alice's outcome | Column 1 | Column 2 | Column 3 |
|---|---:|---:|---:|
| $+1$ | $7/36$ | $6/36$ | $5/36$ |
| $-1$ | $5/36$ | $6/36$ | $7/36$ |

Both marginals are maximally mixed. Changing the joint state as in Section 3 leaves both tables fixed. The gap falls from about **0.000216 bits** at $\eta=0$ to **0.0000211 bits** at $\eta=1$. The common lower bound is $-\log_2(1-1/69984)$ bits. The example also shows why the previous estimate from the two marginal means alone can give zero even when both observations are informative.

## What Lean verifies

Set $x=\mathbb E X$ and $z=\mathbb E Z$ with qubit scores $\pm1$. Write $a^2,b^2$ for the variances of the two conditional means given the respective qutrit outcomes. Put $g=(\ln 2)G_2$ and $r=z^2a^2+x^2b^2$. An empty column contributes zero. The proofs concern the actual measurement frames except where a separate analytic hypothesis is indicated.

| Source | Conclusion |
|---|---|
| [Moment](CQC/RigidMoment.lean), [energy](CQC/RigidEnergy.lean), [readout](CQC/RigidReadout.lean) | On the small square the two cost bounds of Lemma 6 hold for positive definite states in both measurement orders. Outside it the smaller-mean readout has information at most $50r$ nats. |
| [Cycle](CQC/RigidCycle.lean), [integral](CQC/RigidDistance.lean), [curvature](CQC/RigidSharp.lean) | The six-cycle inequality including zero inputs, the logarithmic mean comparison and the factor $1/24$ from the curvature bound. The trace-exponential estimate remains an input. |
| [Scalar estimates](CQC/RigidBudget.lean), [rounding](CQC/RigidRounding.lean) | The numerical constants for the product estimate and the two distance constructions, assuming the operator and geometric estimates stated in the files. |
| [Binary information](CQC/RigidProduct.lean) | The one-bit bound, including empty rows and columns, and an all-rank implication from a variance estimate to a product estimate. |
| [Regions](certificates/CQC/RigidRegions.lean) | The variance estimate on the entire closed cap, including at a fair smaller mean. The product coefficient in bits is $1/25000$ on that cap and $1/20000000000$ on the [seven rectangles](SevenRegions.md). The [later product proof](Combined.md) improves that coefficient to $1/6{,}400{,}000{,}000$ on a larger region. |
| [Weights](certificates/CQC/RigidWeights.lean) | The direct estimate (31). In particular the coefficient $2\cdot10^{-16}$ is proved unconditionally when $10^{-6}\le\max(|x|,|z|)\le1/5$. |
| [Center](certificates/CQC/RigidCenter.lean) | A bound from the observed tables alone if both means are small and $a^2 b^2\le4000^2 r$. A separate theorem passes the central variance estimate from positive definite inputs to every rank. |

The [original combined product theorem](certificates/CQC/RigidCenter.lean) had two explicit hypotheses. The [three-column proof](Columns.md) has since discharged the second.

1. The [finite table](Table.md) passes. The unrestricted sign theorem in Lean has this same hypothesis. The independent integer programs checked every entry. The [combined formalization](Combined.md) proves 21 rows and leaves 1,732 addresses for kernel verification.
2. For positive definite states with $\max(|x|,|z|)\le10^{-6}$, we have $a^2 b^2\le4000^2(g+r)$. Proposition 9 proves this on a larger square. The [new proof](certificates/CQC/RigidClose.lean) verifies this estimate with the smaller constant 1200 on the full square of radius $1/5$.

The [updated product theorem](certificates/CQC/RigidClose.lean) has only the first hypothesis. On the full closed square Lean proves the sign, the equality classification and the product bound without assumptions on any numerical check. The distance theorem also needs the operator bounds behind the product and record constructions in Lemma 10. No external computation is imported as a Lean theorem.

## Replay

For the paper, start in this Lean directory and unpack the source bundle. The first two checks use Python 3.10 or newer. NumPy is needed for the third.

~~~sh
out=$(mktemp -d)
tar -xzf ../paper/arxiv/rigidity.tar.gz -C "$out"
(
  cd "$out"
  python3 -IB anc/algebra.py
  python3 -IB anc/verify.py
  python3 -IB anc/diagnostics.py
  for pass in 1 2 3
  do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode rigidity.tex
  done
)
~~~

Exact arithmetic verifies the two bases, traces, marginals, measurement probabilities, fourth-order coefficient, characteristic polynomial, the worked example and all 325 plotted ordinates. A separate numerical check uses complex matrices of ranks one through six. The paper proves the singular extension by continuity and uses $0\log 0=0$.

For the nine modules that use the ordinary project, use the pinned Lean 4.19.0 toolchain and mathlib. Run from this directory.

~~~sh
lake build CQC.SmallSlopeBox CQC.SmallCost CQC.SmallScoreSize CQC.SmallGamma
lake build CQC.FairBudget CQC.CoverProduct CQC.CoverBasis
out=$(mktemp -d)
lake env python3 -IB certificates/rigidity_replay.py "$out/basic"
~~~

For the three additional modules first build the [physical replay prerequisites](PhysicalReplay.md#reproduction). Then use a fresh directory. This longer run includes all the earlier seven-region checks.

~~~sh
out=$(mktemp -d)
lake env python3 -IB certificates/rigidity_replay.py "$out/full" --regions
~~~

| Mode | Proof modules | Expected declaration reports |
|---|---:|---:|
| Default | 9 | 47 |
| With regions, including prerequisites | 678 | 6,060 |

The [driver](certificates/rigidity_replay.py) accepts `--generate-only` to assemble the inputs without compiling them. The reported checks were run in stages. The 666 prerequisite inputs and 5,994 expected reports were regenerated from a fresh checkout. All twelve new modules were individually compiled against the pinned imports. The [combined import](certificates/RigidityAudit.lean) reproduces the [66 new dependency reports](certificates/rigidity-axioms.txt). These counts describe formal coverage, including conditional statements.

Nazeeh Abdul-Hadi directed the investigation. OpenAI Codex developed the proof, manuscript, figures, verification scripts and partial formalization. The work uses both coordinated developments of the qubit–qutrit proof.
