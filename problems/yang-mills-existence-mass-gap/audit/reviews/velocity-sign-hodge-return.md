# Unit-velocity sign and a representation-independent extension

Verified Stack+ packet 2e51ed0d0632fd577cec80f302104aa706945ce1b727e46b919da906e3b73dc9 in work/infrared-resume against velocity-sign.md SHA-256 4ff251d34061fb481d0620c47c9c412926026c63f856060055d180ea14a631d9. The partial Fourier sign argument passes on the stated adjoint-equivariant domain. A scalar magnetic operator also gives a common lower margin for all finite-dimensional unitary representations with no invariant vectors, using Friedrichs forms on equivariant cores. This concerns the stated matrix model.

## Direct adjoint check

For Fourier phase \(\exp(-\mathrm i\langle p,u_1\rangle)\) the linear term becomes \(+\sum_a\operatorname{ad}(e_a)\partial_{p_a}\). The derivative of the \(p\)-orbit action vanishes after summing, because \(\partial_{p_a}\langle[e_a,p],e_b\rangle=0\) for each pair, and its coefficient is antisymmetric in \(a,b\). Integrating the remaining term by parts in \(p\) gives the negative real mixed product between \(B_{jb}f\) and \(\partial_{Y_{j,b}} f\). Hence \(X_{jb}=\partial_{Y_{j,b}}-B_{jb}\), and
\[
 [X_{jb},X_{jc}]=-2\sum_a\langle[e_b,e_c],e_a\rangle\partial_{p_a}.
\]
These identities hold first on smooth equivariant rapidly decaying fields. The scalar bracket terms in \(q_0\) and the ordinary \(Y\)-derivatives control all terms of the norm identity, and the unit-velocity adjoint source has relative scalar bound \(1/2\) by the two oscillators. Thus the scalar and adjoint identities extend on the stated domains. Inverse partial Fourier transformation identifies the mixed real derivative domain of \(|f|\) with the scalar form domain. Taking the norm of an equivariant field preserves scalar invariance. The weak chain rule, using each real field separately, then gives \(q_0(|f|)\le q_1(f)\).

In the equality case the original scalar ground state is simple and strictly positive. The stated exponential estimate follows by the bounded truncated exponential ground identity, choosing the fixed ball where \(c|u|\) exceeds \(\mu_1+1\) on its complement. Heat domination and Cauchy give a pointwise bound \(C\exp(-|u|)\) from the weighted \(L^2\) estimate. This yields a continuous mixed scalar ground strictly nonzero near the origin. Equality in the real Hilbert norm derivative inequalities makes the normalized vector constant along every \(X_{jb}\) there. The displayed brackets and semisimplicity imply ordinary constancy in all variables, contradicting equivariance of a nonzero constant direction. Concavity of the bottom in speed and conjugation symmetry give a uniform margin up to speed one. The coefficient and bracket checks in transverse-shells-return.md apply here.

## A common scalar operator

Let \(K\) be the scalar Friedrichs operator in the mixed variables with form
\[
 k(f)=\tfrac12\sum_{j,b}\|X_{jb} f\|^2
        +\tfrac12\||p| f\|^2
        +\tfrac12\||[Y_2,Y_3]| f\|^2,
\]
initially on Schwartz functions, without imposing invariance. This is a real form. On scalar invariant Schwartz functions it equals the original scalar form after inverse partial Fourier transformation. Averaging over the compact group preserves the core and contracts the form. Thus the restriction to invariants is the closure of its invariant core and has simple ground the partial transform of the original scalar ground \(\psi_0\), with eigenvalue \(\mu_1\).

The operator \(K\) has compact resolvent. Inverse partial Fourier transformation gives the ordinary magnetic form
\[
 \tfrac12\|\partial_{u_1}g\|^2+
 \tfrac12\sum_{j=2,3}\|(-\mathrm i\partial_{Y_j}+[u_1,Y_j])g\|^2
        +\tfrac12\||[Y_2,Y_3]|g\|^2 .
\]
In fact \(\partial_{p_a}\) becomes multiplication by \(-\mathrm i u_{1,a}\), giving this sign. At fixed \(u_1\) choose orthonormal directions \(b,c\) with \(|\langle[u_1,b],c\rangle|=\|\operatorname{ad}(u_1)\|_{\rm op}\). The two magnetic derivatives in one \(Y_j\) have commutator equal up to sign to \(2\mathrm i\langle[u_1,b],c\rangle\). Nonnegativity of both squared norms of their combinations with relative coefficients \(\pm\mathrm i\) gives a form lower bound \(c\int |u_1|\,|g|^2\) using semisimplicity. A separate bound follows by diamagnetic comparison in \(Y_2\) or \(Y_3\) and the quartic oscillator with the other variable fixed, giving \(c\int (|Y_2|+|Y_3|)|g|^2\) after averaging. Together these yield tightness at infinity. On every compact ball the magnetic coefficients are bounded, so the form controls the ordinary local \(H^1\) norm up to the \(L^2\) norm. Local Rellich compactness and tightness prove the assertion.

The scalar mixed form is stable under modulus by the real field chain rule on the core and weak closure. This can be proved with \(\sqrt{|f|^2+\epsilon^2}-\epsilon\), which is a Schwartz function for Schwartz \(f\). A nonnegative ground vector therefore exists. Its group average is nonzero and is another ground vector, because the action commutes with \(K\). Thus the scalar bottom on the full space is \(\mu_1\). Choose the invariant normalized ground \(h\ge0\). The preceding decay argument shows that \(h\) is bounded below on a small invariant ball centered at zero.

This full ground is simple. For a ground \(f\perp h\), the vector \((h,f)\) and its norm attain the same lower bound. Hence each \(X_{jb}\) annihilates the vector direction on the indicated ball, by the same chain rule as before. To justify the local chain rule on the closed form domain, approximate by Schwartz vectors in the form norm and compose locally with a smooth bounded-derivative extension of the normalization from lengths above the positive lower bound. The brackets then imply that the direction is constant there. In particular \(f=c h\) on that ball. The invariant projection of \(f\) must vanish by simplicity on invariants and \(f\perp h\), so \(c=0\). If \(f\ne0\), the nonnegative ground \(|f|\) would have a nonzero invariant average proportional to \(h\) yet vanish on the ball. This is impossible. Write \(\kappa_2>\mu_1\) for the second eigenvalue of \(K\).

## Extension

For any finite-dimensional unitary representation \(R\) without nonzero fixed vectors, replace \(\operatorname{ad}(e_a)\) by its skew differential \(dR(e_a)\) in the equivariance calculation. The same vector-field squares give precisely the sum of the scalar mixed forms of the components at speed \(+1\). Each component is perpendicular to \(h\) because the invariant projection of an equivariant vector field takes values in the fixed-vector space. Thus the equivariant form
\[
  H_0-\mathrm i\,dR(v\cdot u)
\]
has lower bound \(\kappa_2\) on its smooth compactly supported equivariant core at unit speed. The same bound holds at negative unit speed by a spatial rotation reversing the first axis, with all other signs unchanged. By affine interpolation it holds at every intermediate speed, and by another spatial rotation throughout the unit ball. This extends to the associated Friedrichs closure without any assertion that its domain equals the scalar domain for arbitrary high representations. The constant depends on the Lie algebra and metric and is independent of \(R\). The adjoint case reduces to the original theorem with its explicit common form domain. This comparison does not control the remainder of a fixed-volume expansion as spatial volume and lattice coupling change together.
