# Weighted qubit information and the sharp comparison of gains

[Article](../paper/hidden.pdf) · [Exact checks](../checks/hidden/README.md) · [Open problem](../README.md)

Use Lean 4.19.0 and the pinned mathlib in this directory. Run

~~~sh
lake build CQC.HiddenBest CQC.WeightCombined
lake env lean -DwarningAsError=true HiddenAcceptance.lean
~~~

[HiddenAcceptance.lean](HiddenAcceptance.lean) tests the result on a distribution with two opposite pure states and one zero-weight atom. It also checks a numerical enclosure of the coefficient and prints the axioms of [264 declarations](hidden-axioms.txt). Only the standard dependencies `propext`, `Classical.choice` and `Quot.sound` occur. There are no admissions, additional axioms or calls to `native_decide`. The integer calculations in the proofs run in the kernel.

## Theorem 5.1

The formal statement uses a [finite probability law](CQC/HiddenClosed.lean) on triples $(u,v,w)$ with $u^2+v^2+w^2\le1$. Every atom has a nonnegative weight, with total weight one. For a coordinate list $V$ the definition of $\chi(V)$ in [HiddenGain.lean](CQC/HiddenGain.lean) is the Jensen difference of $g(\|V\|)$ in nats, with

```math
g(t)=\tfrac12\big((1+t)\log(1+t)+(1-t)\log(1-t)\big).
```

The definition of the real logarithm in Lean gives zero for every factor $0\log 0$. For $f(s)=\operatorname{arctanh}(\sqrt s)/\sqrt s$, the value at zero is one. When $v^2=1$ the product $w^2f(v^2)$ is zero. Write $\mathcal J$ for the expectation minus the function at the mean.

[HiddenComplete.lean](CQC/HiddenComplete.lean) defines $c_*$ by the root $(1-s_*)f'(s_*)=3/8$ in $(0,1)$ and the formula $c_*=1/((1-s_*)(1+3s_*))$. It proves the following in `CQC.Hidden`.

* `discarded_coordinate` proves $\chi(u,v,w)-\chi(u,v)\ge c_*(\chi(v,w)-\chi(v))$.
* `weighted_coordinate` proves $2(\chi(u,v,w)-\chi(u,v))\ge c_*\mathcal J(w^2 f(v^2))$.
* `weighted_convex` proves the corresponding quadratic Jensen inequality in the open ball.

[HiddenBest.lean](CQC/HiddenBest.lean) proves `sharp_gain` and `sharp_cost` as `IsGreatest` statements. Each coefficient is already best possible for laws on just two points with the common coordinate $v=0$. The [scaling limit](CQC/HiddenCollapse.lean) and [directional test](CQC/HiddenTangent.lean) give the converse bounds.

The [root argument](CQC/HiddenRoot.lean) and [polynomial estimates](CQC/HiddenPade.lean) bound the functions used by the Hessian test. The [integer data](CQC/HiddenCertData.lean), [cover proof](CQC/HiddenCover.lean), [interpretation of the tests](CQC/HiddenInterpret.lean) and [refined bounds](CQC/HiddenRefine.lean) verify a subdivision of the full square into 1,915 squares. Its maximum depth is seven. The [separate Python implementation](../checks/hidden/tree.py) is for comparison. No external output is assumed correct. [HiddenClosed.lean](CQC/HiddenClosed.lean) handles the boundary by radial limits.

## Pauli weights and Theorem 1.1

[WeightOne.lean](CQC/WeightOne.lean) and [WeightTwo.lean](CQC/WeightTwo.lean) verify the polynomial tests for the two rational choices $(a,b)=(76/77,23/27),(24/25,323/359)$. The [two-coordinate test](CQC/WeightPlane.lean), [three-coordinate reduction](CQC/WeightLift.lean), [supporting inequality](CQC/WeightSupport.lean) and [Jensen argument](CQC/WeightJensen.lean) give

```math
a\chi(u)+b\chi(v)+b\chi(w)\le\chi(u,v,w).
```

In particular `relative_columns` and `crossed_columns` in [WeightCombined.lean](CQC/WeightCombined.lean) are unconditional estimates for any finite law on the closed Bloch ball. The characterization of all weights in arbitrary dimension in Theorem 2.1 is proved in the article.

For the two-party application, `Inputs` in the same file specifies the two pinching bounds and the two weighted qutrit tradeoffs on a common binary label in each orientation. From these, `relative_bound` and `crossed_bound` prove both coefficient triples of Theorem 1.1. At $Y_0\ge2M/25$ or $C\ge29M/40$, `from_third` and `from_crossed` give respective margins $1391M/7588350$ and $433M/93483600$. The bounds are homogeneous in the information units.

## Supplement on the two-party pinching bounds

The following files extend the formal calculation in the article. From this directory run

~~~sh
lake build CQC.SpectralCQC
lake env lean -DwarningAsError=true SpectralAcceptance.lean
~~~

* [SpectralTable.lean](CQC/SpectralTable.lean) works directly with the probabilities $p_i(1\pm u_i)/2$. It identifies classical information with the single-coordinate Jensen difference. Using $p_i(1\pm\|U_i\|)/2$ instead gives the Holevo expression. The logarithm identities include zero factors.
* [SpectralPinch.lean](CQC/SpectralPinch.lean) takes a joint eigenbasis with nonnegative eigenvalues, bases adapted to both pinched states, and a common measurement grid. The `Blocks` fields specify the overlap conditions, qubit block eigenvalues and crossed table. The proof uses the [entropy square](CQC/Pinch.lean) to derive each pinching inequality.
* [SpectralCQC.lean](CQC/SpectralCQC.lean) proves `bounds_bits` and `sign_bits` from those data and the two qutrit tradeoffs. It uses `mutualBits` on the six tables and the entropy sum of the supplied spectra for the quantum mutual information. [SpectralAcceptance.lean](SpectralAcceptance.lean) checks a perfect bit with an unoccupied qutrit outcome and a constant qubit label. It prints the axioms of [19 declarations](spectral-axioms.txt).

The complete construction of the spectral data from an arbitrary bipartite density operator, the full weighted qutrit exclusion theorem, the mixed examples and the numerical obstruction in Section 3 are outside these formal proofs. The general qubit–qutrit sign remains open.
