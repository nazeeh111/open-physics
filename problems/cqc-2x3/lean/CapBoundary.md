# The closed cap at arbitrary rank

[All-rank statements](certificates/CQC/ClosedCapProved.lean) · [Interior cap](CapProof.md) · [Limit argument](CQC/ClosedCap.lean) · [Equality](CQC/CapClassification.lean)

Write $q,r$ for the qubit means in the two settings, $x=\min(|q|,|r|)$ and $z=\max(|q|,|r|)$. Put $c=1999/2000$. The regenerated theorem `CQC.Cover.Application.cap_information` gives the measured-information inequality in bits for **every state with $z\ge c$**, assuming both pairs of projective bases are mutually unbiased. In particular the threshold is inclusive, with no invertibility condition and no positivity hypothesis on individual entries of a Born table.

For $x>0$, `cap_quantitative` proves

$$
(\log 2)G_2 \;\ge\; \frac{q^2 V_R + r^2 V_Q}{500},
$$

where $G_2$ is the quantum information minus the two classical mutual informations in bits, and $V_Q,V_R$ are the conditional-mean variances. Here equality in the original information inequality forces a product. On the axis $x=0$ the separate [fair case](Sector.md) gives the sign and classification. Thus `cap_equality` has the three alternatives in the paper, products and the two exact records. The quantitative estimate above is stated only for $x>0$.

## Keeping the boundary point

The [cap endpoint proof](CapProof.md) gives the regional estimate for positive definite states with $x>0$, $x^2+z^2<1$, $z\ge c$. If $x>0$ and $z>c$, the existing [path to full rank](CQC/CoverBasis.lean) eventually has positive smaller mean and larger mean strictly above $c$. This suffices by continuity of the deficit and reserve, including at empty columns.

At $z=c$ depolarization on its own can leave the cap. Permute outcomes and exchange the two settings if necessary, so that $q=z$ and $r=x>0$. Apply the [common qubit rotation](CQC/CoverMotion.lean) with

$$
 C(t)=\frac{1-t^2}{1+t^2},\qquad S(t)=\frac{2t}{1+t^2}.
$$

The change in the first mean is

$$
 (C(t)^2-S(t)^2)q+2C(t)S(t)r-q
     =2S(t)\big(C(t)r-S(t)q\big).
$$

For small positive $t$ this is positive, since $C(t)r-S(t)q$ tends to $r>0$. The second mean also stays positive. The rotation preserves the two unbiasedness conditions. Apply the strict-cap result at these settings and let $t$ tend to zero. The [table continuity results](CQC/CoverFair.lean) give convergence of both sides. Undoing the relabeling preserves the information and crossed reserve. At no step is the state divided by a minimum eigenvalue.

## Reproduction

From the pinned Lean project, first build the shared modules. The first acceptance file checks the transfer with both endpoint polynomials as explicit arguments.

~~~sh
lake build CQC.CapClassification CQC.WeylRecords
lake env lean -DwarningAsError=true CapBoundaryAcceptance.lean > capboundary-check.txt
cmp capboundary-axioms.txt capboundary-check.txt
~~~

For the statements with the endpoint comparisons discharged, generate and verify the cap modules in a fresh directory. The generator links the already-built shared modules into its output library.

~~~sh
out="$(mktemp -d)"
lake env python3 -B certificates/cap_replay.py "$out/cap"
cmp certificates/cap-axioms.txt "$out/cap/reports.txt"
lake env sh -c 'LEAN_PATH="$1/lib:$LEAN_PATH" lean -s131072 -DwarningAsError=true --root=certificates certificates/CQC/ClosedCapProved.lean' sh "$out/cap" > cap-rank-check.txt
cmp certificates/cap-rank-axioms.txt cap-rank-check.txt
~~~

The first [report](capboundary-axioms.txt) checks the rotation and limit arguments. The [last report](certificates/cap-rank-axioms.txt) concerns the three all-rank conclusions. The small-square and intervening rectangle conditions of [the global implication](Tiles.md) are outside this regional proof.

Nazeeh Abdul-Hadi directed the investigation. Codex developed the two endpoint proofs and the signed cap estimates in the companion formalization, and the rotation, rank transfer and physical conclusions in the integration work. The underlying estimates are from [Appendix C](../paper/cover.tex).
