# Independent review of the shifted thermal estimates

Reviewed 19 December 2026 UTC at the following local SHA-256 values.

* shifted-covers.tex, 43eaeccba5a3fe8e171f9fd00b5a05c7fe320a1bb0801acf3b46bd9024a84f83
* relative-thermal.tex, 577f6b53f816645bf0a5dbfba6ccbcf09f6a24a9fa48d0ebe08b44ef360f436a

I found no material flaw in the estimates reviewed. The finite estimates
do not supply the exterior condition or the physical pressure hypotheses.

## Shifted covers

The conjugate transpose involution commutes with the reshaped
matrix E. Its Hermitian eigenbasis gives the claimed domination of
the ordinary Gram matrix. After the diagonal similarity the unmatched
weights are exactly \(h_x\) on the left and \(k_{y'}\) on the right.
The contractions replacing the two missing maps act at opposite ends.
The reduced traces in the middle use the common indices
\((r_+,b_2,s_-)\), so there is no factor of either side dimension.
The memory transfer to the power J is exactly the indicated blocked
matrix, without a divisibility condition on the subsequent trace.

Each advancing link has at most six occurrences, including repeated
incidences. Hence the degree at most \(12l\) fits the cubature budget.
Only the advancing links are integrated in the kernel restriction.
The fractional section factors need no quadrature rule. Inversion
permutes the weighted nodes. This and the duplicated corner records
give the positive ordinary transfers also when one strip has one step.
For odd J the inequality for the two norms has exponent \(J/(2\lfloor
J/2\rfloor)\). The long generator replacement has determinant of
absolute value one once the transverse translations are removed.
The unbounded cover degree is used at fixed polynomial and cutoff.

The momentum array requires strict margins \(a>t\) and \(c<1/6\).
These precede the limits. For vague convergence the error from each
nonzero Poisson translate is uniformly summable over the first zone
using Schwartz decay of order greater than three. The projection
modulo \(2\pi/a\) gives the stated density bound even for lost mass.

## Relative thermal estimate

The short rectangle bounds use a positive transfer along y, tangential
to the shift. The Hilbert--Schmidt pairing of two product columns has
two free y gaps. It is essential to truncate both gaps before taking
the maximum-volume basis argument. The resulting cost \(R^4\) is
absorbed since \(\rho\) is taken arbitrarily small after choosing
the coefficient in \(E=MV\). The weighted Gram matrix uses a single
inverse between density factors. Cyclicity after factoring square
roots yields the fidelity bound. At fixed L the coefficient bound is
uniform in h, so a vanishing exterior matrix element really kills
each violating pair, including a momentum escaping the first zone.

The tuned envelope uses the real part of a positive Gram matrix. For
both z and its conjugate the row estimate and the trace-one vector
give the upper and lower quadratic bounds separately. A bound by the
zero-shift value at an arbitrary time would be invalid. The inward
Poisson derivative is \(-b_LTc\). At the origin the two estimates
cost \(O_T(V^{-1}+V\epsilon+\delta)\) after division by volume.
They justify reverse Fatou away from zero followed by
\(\delta\downarrow0\), without a sign assumption on the individual
coefficients. The Jacobian for pulling back the radial exception is
positive in the open strip. I checked the signs of the two rational
integral estimates. Independent midpoint quadrature with a million
subintervals after the tangent substitution gives approximately
\(-0.00171315\) and \(-0.01052075\). These decimals serve as checks only.

For clarity specify explicitly that both \(t_h\) and \(v_h\) in the
shifted profile are mesh multiples. The argument already uses those
approximations.

## Discriminating checks

Run python3 -ISB shift_review_check.py in the project directory.
It uses integer and rational arithmetic, with no project test imports.

* The unequal two- and three-dimensional sides have complex columns
  and rank-one E matrices, with positive eigenvalues 17 and 98.
  Direct sparse propagation gives \((9+16i)^n\) for every power
  through \(6J+1\), for \(J=1,2,3\). The one-step squared
  Hilbert--Schmidt norm instead equals \(4900\cdot9^{J-1}\), already
  exceeding \(17\cdot98\) at J equal to one.
* For a circle link incident to six identical plaquette factors, at
  \(l=2,\ \beta=4\), the 24-node root rule has alias \(1/2048\)
  after removal of the shared exponential. The 25- and 193-node
  rules are exact.
* For the pure densities from \((1,0),(1,1),(2,1)\) and weights
  proportional to \(1,1,12\), regularization by \(I/2\) at
  \(\epsilon=1/256\) gives \(C_{12}=-2168320/583283\).
  Both matrix inequalities pass all principal minors. With energies
  \(\log 12,\log 12,0\) and momenta \(0,1,0\), the relative cone
  holds and \(F(1/2,\pi)>F(1/2,0)\) for tuning time 1. Thus the
  envelope deals with a genuine obstruction already in dimension two.
  The tensor and density tests make no claim of a Wilson realization.
