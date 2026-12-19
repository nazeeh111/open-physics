# Lean coverage of the mixed moments bound

[Article](../paper/moments.pdf) · [Rational checks](../checks/moments/README.md) · [Problem and status](../README.md)

Use Lean 4.19.0 and the pinned mathlib release. In this directory run

~~~sh
lake build CQC.MomentReal CQC.MomentCost
lake env lean -DwarningAsError=true MomentAcceptance.lean
~~~

[MomentAcceptance.lean](MomentAcceptance.lean) applies the proofs to a table with a zero weight and means $x=z=1/5$. It tests the closed disk support, zero coordinates and an ordered pair of opposite vertices. It prints the axioms of [56 declarations](moments-axioms.txt). The only dependencies reported are `propext`, `Classical.choice` and `Quot.sound`. The proofs use no admissions or additional axioms.

## The real scalar bound

The theorem `CQC.MomentLift.real_scalar` in [MomentReal.lean](CQC/MomentReal.lean) proves Lemma 3.2 from the definition of the binary entropy function. Take a finite probability law with nonnegative weights on pairs $(u,v)$ in the open disk, with means $x,z$ satisfying $x^2,z^2\le1/25$. Put $\mathcal J f=\mathbb E f(u,v)-f(x,z)$. The file defines the functions $g,H$ as in the article, including $H(0)=1$. For the actual logarithmic expression

```math
B_0(u,v)=2\left(g(\sqrt{u^2+v^2})-g(u)-g(v)\right)-u^2(H(v)-1)
```

it constructs $\gamma$ from a Lebesgue integral over $[0,1]^2$ and proves

```math
x^2/5\le\gamma\le87/10000,\qquad
2\gamma z\,\mathcal J(u^2v)\le\mathcal J B_0.
```

The assumptions allow signed means, including either axis. Zero-weight columns can be assigned the point $(0,0)$. For occupied columns the open disk hypothesis applies in the positive definite part of the article.

* [MomentLift.lean](CQC/MomentLift.lean) proves the exact Taylor remainder for $R$, bounds its derivatives at the mean and proves the supporting plane for the whole closed disk.
* [MomentAverage.lean](CQC/MomentAverage.lean) applies that plane to a finite [probability table](CQC/BiasSum.lean), then integrates the quadratic estimate against any finite measure on the parameter square.
* [MomentPower.lean](CQC/MomentPower.lean) evaluates the power integrals on the unit square. It differentiates the logarithmic difference and recovers its integral in the inner parameter.
* [MomentIntegral.lean](CQC/MomentIntegral.lean) proves the numerical bounds with a separate estimate. For $a,b\in[0,1/25]$ it uses $2\le1/R(a,b)\le2+7(a+b)/2$. Integrating gives $1/5\le M_*(x,z)\le13/60$.
* [MomentEntropy.lean](CQC/MomentEntropy.lean) proves the integrability and values of the entropy and inverse hyperbolic tangent integrals. It controls the logarithmic quotient at zero by the derivative and proves both identities for signed coordinates.
* [MomentReal.lean](CQC/MomentReal.lean) uses Fubini's theorem and the inner integral to identify the mixture with $B_0$, then proves the displayed estimate.

## Reduction and remaining scope

[MomentCost.lean](CQC/MomentCost.lean) proves the scalar translation and cost estimates, the allocation of skew information and the reduction to the ordered vertex pairs. The theorem `bits` deduces the gap in bits from the paired estimate and the vertex bounds, with the parameter and skew bounds explicit. The scalar data represent trace expressions. The [earlier matrix proof](CQC/CentralMatrix.lean) covers the Jordan product inequality used in Section 4.

The binary quantum information losses, the hidden coordinate estimate in Lemma 3.1, the full operator reduction to these scalar data, the qutrit polynomial identities, the passage to singular density matrices and the equality argument are outside this Lean proof. They are addressed in the article and the [exact checks](../checks/moments/README.md). The universal sign is open.
