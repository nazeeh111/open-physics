# Signed matrix trials for complementary measurements

[All-rank paper](../paper/cover.pdf) · [Information estimates](Information.md) · [Type checks](TrialAcceptance.lean) · [Axiom report](trial-axioms.txt)

[weighted_trial](CQC/TrialEstimate.lean) proves the matrix trial estimate in Section 4 with the exact square costs, before their positive semidefinite enlargement. The result uses the complex joint density operator and the two measured settings. Its hypotheses are a positive definite state with positive definite marginals, unbiased qubit frames, a positive trial weight, two self-adjoint perturbations and a scalar supporting plane on the open disk. Both means are signed. Any functions of the indicated readouts may be used.

Here $U,V$ denote the two **centered** qutrit scores, $x,z$ their original qubit means, and $\tau$ the reduced qutrit state. Put $c=79/100$, $G=(\log 2)D$ for the bit deficit $D$, and $\langle K\rangle=\operatorname{Tr}(\tau K)$ for a Hermitian observable. The matrices $J,L$ below are the perturbations divided by $h$ in the notation of the paper. The proof uses

$$
\begin{aligned}
E&=J^2/3+4L^2/45,\\
O&=(UJ+JU)/3+4(JL+LJ)/45,\\
F&=-zd_zU+d_zJ+e_zL,\\
K&=hV-Y(V)-p(U)+hcxF+(hc/2)O.
\end{aligned}
$$

Given the [support hypothesis](CQC/TrialSupport.lean) for $P,p$ and $h>0$, the conclusion is

$$
2hG\ge h\langle V^2\rangle-2\langle VY(V)\rangle+
\langle P(U)\rangle-hc\langle E+zO\rangle-\Gamma(K)/h .
$$

[cap_trial](CQC/TrialCap.lean) takes $h=1$, $J=jV$, $L=0$, $Y=0$, $P(s)=ks^2$ and $p(s)=ps$. The mixed trace $-(cjz/3)\langle UV+VU\rangle$ is retained. The first setting carries the larger absolute bias in the cap application. The theorem itself imposes no ordering. It establishes a reduction and leaves explicit scalar and matrix inequalities to be verified in the region of application.

## Proof map

1. [Chord integration](CQC/TrialChord.lean) handles coincident eigenvalues directly. [The variational bound](CQC/TrialBound.lean) and [block construction](CQC/TrialBlocks.lean) use both orders of the complex product. [Integration](CQC/TrialIntegrate.lean) and a [phase rotation](CQC/TrialPhase.lean) yield [phase_trial](CQC/TrialPhysical.lean) in the original qutrit basis.
2. [Normal products](CQC/TrialForm.lean) give the [pointwise trial value](CQC/TrialPrice.lean). [Polynomial](CQC/TrialAverage.lean) and [reciprocal](CQC/TrialMoments.lean) moments are computed by integration. At $z=0$ the values are $d_0=1/3$ and $e_0=0$. [TrialQuadratic](CQC/TrialQuadratic.lean) keeps both orders of every cross term.
3. [TrialSignal](CQC/TrialSignal.lean) identifies the real signal pairing with the measured variance. [TrialResult](CQC/TrialResult.lean) proves the integrated phase bound. [TrialLabel](CQC/TrialLabel.lean) gives the centered variational bound for the other measurement. [TrialChosen](CQC/TrialChosen.lean) verifies the residual cancellation. The [score identities](CQC/ScoreLaws.lean) include empty columns, although strict positivity is used for the trial itself.

## Replay and credit

Use the pinned Lake project with Lean 4.19.0.

~~~sh
lake build CQC.TrialCap
lake env lean -DwarningAsError=true TrialAcceptance.lean > trial-check.txt
cmp trial-check.txt trial-axioms.txt
~~~

The tests include $z=0$, a vanishing perturbation and the full signed cap specialization. The report lists only the three standard Lean axioms. It does not discharge a theorem's stated hypotheses.

The argument follows Sections 2 and 4 and Appendix C of the [manuscript](../paper/cover.tex). Nazeeh Abdul-Hadi directed the investigation. Codex wrote and tested these formal proofs. The companion development checked the sign convention and identified the mixed term needed in the cap specialization. [Sector.md](Sector.md) records the shared physical modules.
