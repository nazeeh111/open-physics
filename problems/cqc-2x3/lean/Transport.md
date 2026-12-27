# A gap bound from one measured table

[Seven-page paper](../paper/price.pdf) · [LaTeX](../paper/price.tex) · [Source and rational verifier](../paper/arxiv/price.tar.gz) · [Lean dependencies](transport-axioms.txt)

Suppose we know the joint outcomes of the first setting on a state
$M$. Can we prove a gap without computing the second table on $M$?
This test also needs a reference state $N$. Take the diagonal of $M$ in a
basis that preserves both reduced states. A product of local eigenbases
always works. Several different states can share these data.

Let $I$ be quantum mutual information, $I_Q,I_R$ the two classical
mutual informations, and $G=I-I_Q-I_R$, all in bits. Write $q$ for
the table of the second setting on the reference. Ignore columns with a
zero in either row. In each remaining column put
$u_j=\ln(q_{0j}/q_{1j})$. Then for any real $c$,

$$
 G(M)\ \ge\ I(N)-I_Q(M)-I_R(N)
 -\frac{\sum_j\max\{-q_{0j}(u_j-c),q_{1j}(u_j-c)\}}{\ln 2}.
$$

The sum uses natural logarithms in Lean. The factor $1/\ln 2$
converts it to bits. The paper uses base-two logarithms throughout
the statement, including the shift. If the right-hand side is
negative, this test alone is inconclusive. Section 3 gives an example.

## Why the cost is exact for classical tables

In each column the first row can lose at most its own mass and gain at
most that of the second row. The total change in the first row is zero.
One may therefore subtract the same number from all the scores.
To make the bound as small as possible, allocate mass to the first row
in decreasing order of score. Use the score where the available first
row mass runs out as the shift. Any remaining ties can be split.
This calculation optimizes over classical tables with the given margins
and zero positions. It does not assert that a quantum state can realize
every optimizer.

The zero positions require care. Positivity makes $M$ vanish on
the kernel of its diagonal $N$. A measurement outcome impossible
under $N$ is therefore impossible under $M$. Once a cell is fixed
at zero, its column sum fixes the other cell too.

## What Lean checks

The quantum results are for complex qubit–qutrit states at every rank.
Neither measurement is required to be unbiased for this estimate.
The implication holds for any dephasing preserving both reduced states.

| Source | Statement |
|---|---|
| [MarginalPenalty](CQC/MarginalPenalty.lean) | A bound for arbitrary column scores and a sufficient test by data processing. |
| [OptimalPenalty](CQC/OptimalPenalty.lean) | The weighted threshold, allocation at ties and an attaining table for fixed margins. |
| [SupportedPenalty](CQC/SupportedPenalty.lean) | The support implication and the gap bound after removing forced columns. |
| [OptimalSupported](CQC/OptimalSupported.lean) | An optimizer respecting every zero position and the sufficient test with those columns removed. |

The last two conclusions are `CQC.Cover.Transport.supported_optimal`
and `CQC.Cover.Transport.certify`. The latter uses the right-hand side
of the displayed bound as a sufficient condition. These theorems
are independent of the [full rectangle argument](Cover.md).
The numerical families in Theorem 4 of the paper are proved with
separate rational interval arithmetic.

## Replay

Use the pinned Lean project and Python 3.10 or later. Run from this
directory.

~~~sh
lake build CQC.ClosedAxis CQC.OptimalSupported
out=$(mktemp -d)
for n in MarginalPenalty OptimalPenalty SupportedPenalty OptimalSupported
do
  lake env lean -DwarningAsError=true "CQC/$n.lean" >> "$out/transport"
done
cmp "$out/transport" transport-axioms.txt
tar -xzf ../paper/arxiv/price.tar.gz -C "$out"
cmp "$out/price.tex" ../paper/price.tex
python3 -IB "$out/anc/verify.py" --tiles ../checks/cover/tiles
~~~

The standard-library verifier checks 461 terminal rectangles, explicitly
accounts for zero eigenvalues, then checks the selected states of ranks
one to six. Add `--matrix` with NumPy installed for separate direct matrix
comparisons on 396 states, 144 further tests with complex coherences
and the example where the bound is inconclusive.

Nazeeh Abdul-Hadi directed the investigation. OpenAI Codex developed
the derivation, interval verifier and Lean proofs.
