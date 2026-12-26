# A measurement with a nearly certain outcome

[EdgeCap.lean](CQC/EdgeCap.lean) supplies the cap estimate of [ThreeEstimates](CQC/ThreeEstimates.lean) from two explicit qutrit inequalities. The [endpoint certificates](CapProof.md) supply both hypotheses. The scalar estimate, including the closed disk, is unconditional. These results formalize Appendix C of the [paper](../paper/cover.tex). The larger signed mean is denoted by $x$ in the scalar files. The region interface orders the absolute means and uses $z$ for the larger one.

## Checked statements

* [The closed disk estimate](CQC/EdgeMinorant.lean) is the theorem `CQC.Cover.Edge.closed_minorant`. If $|x|\ge1999/2000$ and $x^2+z^2<1$, there are explicit $l,m,p$ such that for every $u^2+v^2\le1$ the corrected cost satisfies

$$
\Phi(u,v)\ge\Phi(x,z)+l(u-x)+m(v-z)
  +2p(u-x)(v-z)+38p^2(u-x)^2.
$$

The mixed coefficient has its sign. The proof uses [averaged derivatives](CQC/EdgeAverage.lean), [a tangent estimate](CQC/EdgeTangent.lean), [bounds on the slopes](CQC/EdgeSlopes.lean) and [a global comparison](CQC/EdgeSupport.lean). The extension to the circle includes the points $u=0$. [EdgeScores](CQC/EdgeScores.lean) identifies this scalar cost with the one used in the [signed trial](Trials.md).

* [EdgeComparison](CQC/EdgeComparison.lean) specifies the two tests. For a Hermitian $T$ with $\operatorname{Tr}(T^2)=1$, put $\langle H\rangle=\operatorname{Re}\operatorname{Tr}(T^2H)$, $\mathcal I(H)=\langle H^2\rangle-\operatorname{Re}\operatorname{Tr}(THTH)$ and $\Gamma(H)=\langle H^2\rangle-2\mathcal I(H)/3$. The observables $U,V$ are diagonal in unbiased qutrit frames, both are centered in this state, and the spectrum of $V$ lies in $[-2,1/100]$. For $d=0,1/20$ the required tests are

$$
\begin{aligned}
\Gamma\big(U-V-\tfrac{7}{200}(UV+VU)\big)
&\le\tfrac{557}{500}\langle U^2\rangle+30\langle V^2\rangle\\
&\quad+d\langle UV+VU\rangle
+\tfrac{3}{200}\tfrac{\operatorname{Tr}(U^2)}{3}\mathcal I(V).
\end{aligned}
$$

The test at $1/20$ corresponds to H00 and the test at zero to H01 in [endpoints.py](../checks/cover/endpoints.py). Their interpolation, [signed rescaling](CQC/EdgeRescale.lean) and [cancellation of the mixed terms](CQC/EdgePayment.lean) are proved here.

* [CapTests.region](CQC/EdgeCap.lean) proves the physical estimate with coefficient $1/500$ from these two tests. [EdgeAcceptance.lean](EdgeAcceptance.lean) applies it to the common reduction. The last declaration takes the small square and rectangular estimates as additional hypotheses. It covers all ranks through the existing reduction. The [cap theorem](certificates/CQC/CapProved.lean) discharges the endpoint premise, leaving the other regional estimates to the common reduction.

## Reproduction

Use the pinned Lean 4.19.0 Lake project.

~~~sh
lake build CQC.EdgeCap
lake env lean -DwarningAsError=true EdgeAcceptance.lean > edge-check.txt
cmp edge-check.txt edge-axioms.txt
~~~

The [axiom report](edge-axioms.txt) checks twelve declarations. A hypothesis of a declaration remains necessary even if its axiom list contains only standard logical principles.

Nazeeh Abdul-Hadi directed the investigation. Codex wrote and checked the Lean development. The companion spectral development contributed the common all-rank reduction, signed trial, and score estimates. The cap development proved the scalar comparison, handled both signs and assembled the conditional regional estimate.
