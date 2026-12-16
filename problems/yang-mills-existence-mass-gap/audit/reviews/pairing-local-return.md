# Center-conditioned spectral measures

Verified Stack+ 6985c2ab9bd48da5b69db3b3658a9dbbd45a22b6edabb110e274989a0ce5fc1f against work/wilson-resume/center-pairing.md SHA-256 b60f6709a51460a57900d9cc2ba871d13bde9d37759008a25d1781584433124c. Sections D and E pass given the stated common-class mark estimates and commutator bounds. The limits identify a possible atom of a fixed short-circle observable. No local uniqueness in a decompactified phase follows.

## Locality and exact cores

A direct operator proof avoids any disintegration issue. Let U denote the subset of columns on which O can affect the loop value, \(|U|\le r M/8\), and set \(m_{\rm rest}=M^{-1}\sum_{x\notin U}\phi_x\). Then \(|m-m_{\rm rest}|\le r/8\) and the multiplication operators satisfy
\[
  E_z:=1_{|m-z|\le r}
   \ \le\ R_z:=1_{|m_{\rm rest}-z|\le9r/8}
   \ \le\ D_z .
\]
The assumed commutation with bounded functions of unaltered traces implies commutation with each \(R_z\). For every z and w, \(O E_w\) is supported on \(R_w\le D_w\), so \([D_z,O]E_w=0\) by disjointness. Thus \(\|[D_z,O]Q\|\le2\|(I-\sum_w E_w)Q\|\), and \(\|(1-D)O\psi\|\) has the same bound. These are uniform operator estimates. Density of the union of bounded cylinder operators should be understood in the norm closure defining the quasi-local algebra or on the resulting cylinder-generated states. It does not assert norm density in the full algebra of all operators on an infinite tensor product.

## Subtraction of the means

Write \(a_z=\langle\psi_z,O\psi_z\rangle\), \(a=\langle\psi,O\psi\rangle\). The preceding core identity gives \(O\psi_z=p^{-1/2}D_z O\psi+O(e^{-cL})\) in norm. Since \(p=q^{-1}+O(e^{-cL})\) with q fixed, summing the restricted uncentered terms differs from the full uncentered expression by \(O(K e^{-cL})\), using the smooth functional calculus commutator and the negligible exterior. The same argument with the identity gives \(q^{-1}\sum a_z=a+O(e^{-cL})\). Acting on the ground function in the commutator yields \(g(E)\psi_z=g(0)\psi_z+O(K e^{-cL})\). Its adjoint version handles complex g and arbitrary bounded O. Centering consequently subtracts \(g(0)|a_z|^2\) from each selected expression up to the stated error and exactly \(g(0)|a|^2\) from the periodic expression. Their difference is
\[
 g(0)\left(\frac1q\sum |a_z|^2-|a|^2\right)
   =\frac{g(0)}q\sum |a_z-a|^2+O(K e^{-cL}).
\]
This is the additional zero-energy atom in the limiting identity. For a center-invariant O all the selected means coincide and are exponentially close to a. The center symmetry intertwines the selected measures exactly.

The operators \(D_z\) and the local observables may be discontinuous. All the preceding statements concern bounded operators and smooth tests of the same transfer. The separate constant test with value one at infinity is necessary for a possible null-space component and for escape of mass in subsequences. At fixed short parameters \(L,\Lambda\to\infty\) with H. Compactness of the one-point compactification and the uniform total masses permit a common subsequence including the finitely many means and measures. Testing by compactly supported smooth functions determines the finite-energy part, and the total mass test determines the possible remaining mass at infinity. Positivity then gives the stated equivalence for absence of mass on any open interval \((0,m)\) for the specified observables. This requires neither a separation inside the selected component nor an interchange of the cutoff and volume limits.

## Winding and scales

For the center-charged loop \(O=\phi_x^a,\ 1\le a<q\), the periodic mean vanishes by the center symmetry. In a selected vector, translation invariance and \(|\phi_x|\le1\) give
\[
 \mathbb E_z|\phi_x-z|^2
 \le2(1-\Re(\bar z\,\mathbb E_z m))\le4r.
\]
The elementary power difference estimate gives the bound \(2a\sqrt r\). Fix r small in terms of q before the regulator estimates. A nonnegative cutoff equal to one at zero and zero above \(\exp(-c'L)\) can have derivative cost \(C\exp(3c'L)\) through order three. Take \(c'\) sufficiently small for this to be absorbed in the commutator estimate. At each finite system the loop vector has zero overlap with the simple ground state, hence all the detected weight is strictly positive in energy. The rescaled test \(g(E/a_H)\) incurs the factor \(\max(1,a_H^{-3})\) and its support condition must be checked after rescaling. The example uses a winding loop, which is local in the long directions but spans the compact direction.

## Discriminating control

work/trace-resume/pairing_local_check.py SHA-256 3533cf1bcddabbb94c68fe0348c166329d399102d431bce380cad9b644fae737. Exact rational two-phase product kernels with one slow sign mode and one fixed ancillary mode give 54 local contrasts, and the winding observable has all its mass in the slow mode. An unrestricted operator flipping the entire phase violates the constant-test identity by two, through both selected variances and the change of mean. An initial diagnostic expectation of one counted only the variance term; the exact calculation distinguishes both effects.
