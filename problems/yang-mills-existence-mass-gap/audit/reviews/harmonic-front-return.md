# Harmonic interchange audit

Packet f0bd51d72dd3f8c3f3444c1dd19d356a016866f6b196d11acba6472b0d79b833, work/dynamics-resume/harmonic-replica.md SHA-256 ca590d4f017bd52923d653d4e7ab0e7bd472a8bdc72482cc7ef1f6d83346df8c. Sections 3 and 4 pass on the stated hypotheses from Sections 1 and 2. All norms below use normalized spatial counting.

## Low frequencies and predictability

Choose shell cutoffs as in replica-causal.md, with each component \(|s k_i|\) bounded strictly below \(2\pi\) on the support when \(s>1\), so that the straight s-increment can be inverted there. For the low piece invert the straight increment, without an inverse curl at zero. At negative times extend the arrays by \(X_0\). For \(j-l<0\) the temporal rectangle used for this pair then has height j, as required. With \(A_s\) the stated earlier-time average,
\[
 X_j-d\phi_j=P X_j+(I-P)X_0+\sum_s dM_s(X_j-A_s X_j).
\]
The first array decomposes into the transverse shells and the whole lowest piece. The latter uses the difference to \(X_0\) since \(j\le n\). Bound the unfiltered second array in fourth norm by \(X_0-PX_0\). The remaining terms use differences of height at most s, as does \(\phi_{j+1}-\phi_j=\sum_s s^{-1}M_s(X_j-X_{j-s})\). The individual second-norm shell estimates survive because only boundedly many cutoffs intersect and their weights are comparable.

In the temporal gauge the \(X_j\) have fourth norm at most \(C\sqrt n\,b\) and eighth norm \(C b^{3/4}\) by the initial sixth norm, compactness and the long one-link test. Dividing rectangle errors by s after the straight inverse, or by \(s^2\) and then multiplying by s for the transverse component, gives \(Csnb^2\) and \(Cs b^{3/2}\) in second and fourth norms. At \(n\asymp\beta^{1/5}\) the three comparisons
\[
 s n b^2\lesssim b/\sqrt s,\qquad n b^{3/2}\lesssim b,
 \qquad n^2b^2\lesssim b/\sqrt n
\]
hold uniformly. The first-order gauge product comparisons can be done globally using \(\operatorname{dist}(\exp A\exp B,\exp(A+B))\lesssim |A||B|\) for a compact matrix group. For the spatial term use \(X-\phi_x=(X-d\phi)-\phi_y\) on the second multiplication. The fourth-norm error has factor \(\|\phi_j\|_8\|X_j\|_8\lesssim nb^{3/2}\) and the second-norm estimate uses \(\|\phi_j\|_4\|X_j\|_4\lesssim n^2 b^2\). For logarithms the global chord-squared Taylor estimate suffices by bounded shortest lengths and compactness outside the local chart. This proves (B), including the low frequency without any inverse at zero. The original frames at j use only the input fields strictly before j and the initial gauge. Hence conditional left multiplications of raw interior and temporal links are invertible and preserve Haar measure in chronological order. The initial permutation is undone first, giving access to both original initial frames. The time backgrounds in those frames are \(\exp W_j\exp v_j\), with the plus sign in front of the temporal increment.

## Boundary terms and action

The stated W satisfies \(W_j-W_{j-1}=-d^*U_j\). Subtracting gives \(J_j-J_{j-1}=D^*D U_j\), so \(d^*J_j=d^*J_{n-1}=-d^*U_{n-1}\). Pairing the quadratic increment against \(a+U/2,\ v+W/2\) therefore gives exactly the two endpoints and one temporal term displayed. The initial term cancels because every scalar component of \(J_0\) is antisymmetric between replicas. The response \(U_{n-1}\) is bounded by \(C n^{-1}\exp(-c n\sqrt{\lambda})\), with one more \(1/n\) after \(d^*\). Half of the decay factor is available for each input array. In particular the weighted output W has low norm \(Cb/\sqrt n\) since its scalar-operator multiplier is bounded even at zero. Thus the right endpoint and the total temporal sum each cost \(C b^2/n^2\).

For the exact plaquette action the identity
\[
 \tfrac12\big(|p'|^2-|p|^2-|L+u|^2+|L|^2\big)
    =(e,u)+(p+u,h)+\tfrac12|h|^2
\]
uses the specified input residual \(e\) and increment residual \(h\). Global bounded second derivatives give \(h=O(V(Z+V))\), also for the additive-log replacement at layer zero. Hölder yields its \(4/3\)-norm with the decaying factor \(E_t\). Grouping the times by \(2^{-k-1}n<t\le2^{-k}n\), the sum of \(\ell_t^2 E_t\) is bounded by \(Cb\sqrt n\sum_k (1+k)^2 2^{-k(1/2-\alpha)}\), finite for \(\alpha<1/2\). The \(b^2\ell_t^4\) term sums to \(O(nb^2)\). These exponents give the stated cost. The result controls finite transfer ratios and retains the spatial volume factor.

## Exact control

work/trace-resume/harmonic_front_check.py SHA-256 d038cc5eb8438e7b406c9bd1c23cdd138486c20b33601c1590077db36a1f7858. Rational evaluation gives 90 exact two-replica identities for transverse and longitudinal modes at lengths from 1 through 32 including the zero mode. The 36 nonzero temporal terms reject the reversed boundary sign.
