# The small square and its ten trace comparisons

[Paper](../paper/cover.pdf) · [Information estimates](Information.md) · [Signed trials](Trials.md) · [Acceptance checks](SmallAcceptance.lean) · [Axiom report](small-axioms.txt)

Appendix B considers a positive definite qubit–qutrit state. Write $x,z$ for the signed qubit measurement means and suppose $|x|,|z|\le 1/5$. The condition is on the two unconditional means. An individual conditional mean can have magnitude close to one.

## What Lean proves

[reduce_square](CQC/SmallReduced.lean) bounds the two-order trace polynomial by $2G$, where $G$ is the quantum information minus the sum of the measured informations, multiplied by $\log 2$ to convert bits to nats. Its hypotheses concern the state, the two qubit frames and the means. This implication is unconditional on the indicated domain. The two qutrit frames can be arbitrary.

For complementary qutrit frames, [square_input](CQC/SmallRegion.lean) proves the small-square input of the all-rank argument **given ten explicit matrix comparisons**. [SmallChecks](CQC/SmallCorners.lean) states these remaining comparisons. This part has only qutrit data and real scalars. There is no unknown entropy bound in the ten hypotheses. A proof of their validity still needs to identify the trace polynomials with the certified forms and verify their positivity.

## The discarded coordinate

[The scalar result](CQC/SmallGain.lean) is valid for every finite ensemble in the open Bloch ball, including zero weights. If $\mathcal J$ denotes the expectation minus evaluation at the mean, the inequality used here is

$$
\frac{17}{20}\mathcal J\left[w^2 H(v)\right]
\le \mathcal J\left[\operatorname{energy}(u^2+v^2+w^2)
                 -\operatorname{energy}(u^2+v^2)\right].
$$

The factor $17/20$ is local to the small square. The [global estimate](CQC/TestSharp.lean) uses $79/100$. Both proofs retain the sign of the correction.

* [SmallRadial](CQC/SmallRadial.lean) includes both planar coordinates in the quartic perspective. [SmallKernel](CQC/SmallKernel.lean), [SmallMixed](CQC/SmallMixed.lean) and [SmallRemainder](CQC/SmallRemainder.lean) prove the required tangent estimate at a fixed integration parameter. The coordinate order is chosen so that the intermediate point stays in the disk. This gives a direct rational-kernel proof of the curvature estimate in the appendix.
* [SmallPolynomial](CQC/SmallPolynomial.lean) proves the ten-power lower bound before integration. [SmallCells](CQC/SmallCells.lean) checks the 64 rational subintervals by kernel reduction. [SmallMargin](CQC/SmallMargin.lean) passes from those checks to the continuous disk. [SmallQuadratic](CQC/SmallQuadratic.lean) treats increments of the same sign by Cauchy–Schwarz and opposite signs by completing a square.
* [SmallIntegrals](CQC/SmallIntegrals.lean) and [SmallControl](CQC/SmallControl.lean) integrate the bounds. [SmallTangent](CQC/SmallTangent.lean) supplies the product form of the reciprocal support, including negative and zero means. [SmallImaginary](CQC/SmallImaginary.lean) bounds the omitted quadratic difference by optimizing the imaginary part of each complex trial entry.

## Trace reduction

Let $U,V$ be the centered qutrit scores and $T$ the positive square root of the reduced qutrit state $\tau$. Set $\langle H\rangle=\operatorname{Re}\operatorname{Tr}(\tau H)$ and $\operatorname{tr}(H)=\operatorname{Re}\operatorname{Tr}(H)/3$. The skew information is $\mathcal I(H)=\langle H^2\rangle-\operatorname{Re}\operatorname{Tr}(THTH)$. The price is $\Gamma(H)=\langle H^2\rangle-(2/3)\mathcal I(H)$. The two-argument version is its polarization.

[SmallStart](CQC/SmallStart.lean) combines the binary losses, the discarded coordinate and the [lifted moment](CQC/SmallMoment.lean). [SmallOdd](CQC/SmallOdd.lean) tests the residual and [SmallCost](CQC/SmallCost.lean) combines all linear terms. [SmallGamma](CQC/SmallGamma.lean) proves positivity of the price. The [operator estimates](CQC/SmallMagnitude.lean), [Jordan cost](CQC/SmallJordan.lean) and [trace bound](CQC/SmallScoreSize.lean) control the negative quadratic term.

The first-order expression $\Phi$ is [smallPhi](CQC/SmallForm.lean). The exchanged version uses the opposite assignment of both scores, means and the two parameters. The resulting lower bound on $2G$ is

$$
\begin{aligned}
&\frac12\left(\Phi(\ell,\gamma)+\Phi^{\mathrm{op}}(\ell',\gamma')\right)
+\frac{485}{100}\left(z^2\mathcal I(U)+x^2\mathcal I(V)\right)\\
&\qquad+\frac{99}{1000}\left(\operatorname{tr}(V^2)\mathcal I(U)
                              +\operatorname{tr}(U^2)\mathcal I(V)\right).
\end{aligned}
$$

[SmallSlopeBox](CQC/SmallSlopeBox.lean) verifies the parameter ranges in each order without division by a vanishing mean. [SmallCorners](CQC/SmallCorners.lean) uses [separate interpolation](CQC/MomentCost.lean) on the rectangle $[1,41/40]\times[0,87/10000]$. Exchanging the settings leaves the ten vertex pairs $0\le j\le i<4$. A lower bound of $(z^2\langle U^2\rangle+x^2\langle V^2\rangle)/2000$ for each of these implies $G\ge(z^2\langle U^2\rangle+x^2\langle V^2\rangle)/4000$.

## Replay and credit

Use the pinned Lean 4.19.0 project.

~~~sh
lake build CQC.SmallRegion
lake env lean -DwarningAsError=true SmallAcceptance.lean > small-check.txt
cmp small-check.txt small-axioms.txt
~~~

The acceptance file tests the endpoint intervals, the zero limit and a mixed-sign boundary point. It states the unconditional trace reduction and the conditional application separately. The transitive reports use only the three standard logical axioms.

The source is Appendix B of the [manuscript](../paper/cover.tex) and its cited predecessors. The paper's separate [small comparison verifier](../checks/cover/small.py) uses exact arithmetic. Nazeeh Abdul-Hadi directed this work. Codex wrote and replayed the Lean development, using the shared physical modules credited in [Sector.md](Sector.md) and the earlier project proofs of the lifted moment and Jordan inequality.
