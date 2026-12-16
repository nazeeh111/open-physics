# Temporal seams and the long-strip estimate

I verified Stack+ packet a8bc92b71cb7cd939e9354d18d3b8b72a4b252a9eaddfc03bda039444a94c986 in work/infrared-resume. I reviewed Section III of temporal-plan.md, SHA-256 04422b6e4b2b13e5bba20f5ea36c39848703acde76eb783d3e7d6faf8c017f7f. The holonomy, score and strip estimates pass at fixed spatial side for the defining representation of \(\mathrm{SU}(2)\).

## Tree gauge and score

The unweighted tree gauge follows by replacing tree links, successively outward from a fixed root, by their root-to-vertex transporters, then applying these gauges to the remaining independent link variables. Include the nonwrapping segment of the chosen based \(i\)-circle in each spatial tree, and use identical spatial trees. All temporal links in that gauge differ from the root temporal value \(R_t\) by at most the sum of chord defects on the temporal plaquettes over the spatial path from the root. A spatial link in that gauge is a based spatial loop. At fixed \(H\), replacing it by a product of the three based coordinate circles and inverses costs the sum of a bounded number of spatial plaquette errors, since the plaquette relations present the fundamental group of the cubical three-torus. The imaginary norm of a product of unit quaternions is subadditive. Thus the asserted bounds on spatial and temporal links follow from the one-plaquette estimate and cubic symmetry.

For the suggested proof of that estimate, after absorbing the crossing gauges, all factors except the chosen kinetic factor form a positive definite kernel because multiplication preserves positive definiteness and the complementary power has that property. Integrating the two other sets of endpoint variables independently is a compression onto functions of one link. Left and right simultaneous invariance of its two arguments follows by independent gauge rotations at their endpoint vertices. The double integral of the resulting convolution kernel between a translated radius-\(2r\) ball and the original one is bounded by the self-integral via positive definiteness. The latter is bounded above by the radius-\(2r\) volume times the central radius-\(4r\) mass. In the former, differences in the translated radius-\(r\) ball each occur with volume at least that of a radius-\(r\) ball. The Haar volume ratio is bounded. Covering the shells and using the central radius-\(4r\) mass in the denominator proves the claimed \(O(\beta^{-1})\) second moment at \(r=\beta^{-1/2}\). All estimates use the actual torus.

The axis \(\xi\) commutes with the closing temporal link and is unaffected by the variation. Conditional on that link the variation is a Haar flow, so even a merely measurable choice of \(\xi\) permits integration by parts. For a temporal square put \(V\) equal to the left temporal link and \(M\) equal to the remaining oriented product. By cyclicity the varied trace is
\[
     \Re(\exp(-aw\xi)V\exp(av\xi)M)
\]
with \(w=w_t\), \(v=w_{t+1}\). Its second derivative at zero is
\[
 w^2\Re([\xi,[\xi,V]]M)
     -2w(v-w)\Re([\xi,V]\xi M)
     -(v-w)^2\Re(VM).
\]
The first real trace equals \(-\Re([\xi,V][\xi,M])\) before its coefficient. The commutators have norms at most \(C|V-R_t|\) and \(C(|V-R_t|+|VM-I|)\), respectively. Cauchy bounds the middle term using \(w^2|V-R_t|^2+(v-w)^2\). At a spatial seam the weights agree, so only the first term occurs and both commutators are controlled by the spatial imaginary norms. These estimates and \(\beta^2\mathbb E|ZS|^2=\beta\mathbb E Z^2 S\) give the stated score variance.

## Holonomy and strip gradients

For the based line with only the seam edge nonidentity,
\[
 Z(\Re Q\langle\xi,\Im Q\rangle)
   =w_t\big((\Re Q)^2-\langle\xi,\Im Q\rangle^2\big)
   \ge w_t(1-2|\Im Q|^2).
\]
No independence from \(\xi\) is assumed. Averaging uniformly over \(n\) tested positions has squared norm at most \(I\). The score comparison with constant weights gives \(1\lesssim_H I\beta T(I+1/\beta)\) when \(I\le 1/4\). This yields \(I\gtrsim_H(\beta T)^{-1/2}\) for \(T\le\beta^{1/3}\). For \(T\) larger take \(n=\lfloor\beta^{1/3}\rfloor\) with the proposed sine taper. Now \(1\lesssim_H I\beta(nI+n/\beta+1/n)\), yielding \(I\gtrsim_H\beta^{-2/3}\). The two ranges combine to exactly the maximum in the plan.

Use left link derivatives. In a temporal plaquette \(P=V(x,t)A_i(x,t+1)V(x+e_i,t)^{-1}A_i(x,t)^{-1}\), the outgoing temporal derivative has leading term \(\xi\) and the incoming one has leading term \(-\operatorname{Ad}(A_i(x,t))\xi\) at the other end. The error is bounded by \(C|P-I|\) in both cases. Since \(Q_i(x,t)=A_i(x,t)Q_i(x+e_i,t)A_i(x,t)^{-1}\) exactly, the combined coefficient after transport is the character difference in the plan. The lower derivative bound uses \(|u+v|^2\ge |u|^2/2-|v|^2\).

For the spatial derivative on \(A_i(x,t)\), the leading terms in the two adjacent temporal faces are \(-\xi\) and \(\operatorname{Ad}(V(x,t-1))\xi\). The two imaginary holonomies after this transport differ by at most a sum of \(H\) temporal plaquette errors, by concatenating the width-one strip. Derivatives falling on the other holonomy factors are bounded by constants depending only on \(H\) times the local face deviations. Hence after squaring and summing, the only term outside \(O_H(K/\beta)\) is at most \(C_H I\sum_t(v_t-v_{t-1})^2=O_H(I/K)\), including the zero endpoints. The two claimed energy bounds and their ratio follow since \(\beta I\gtrsim_H\beta^{1/3}\). The derivative identity along open temporal lines indeed gives the matching upper order \(K^2\) in the specified regime. None of these constants are uniform in spatial volume.

## Exact checks

The control work/trace-resume/temporal_seams_check.py, SHA-256 88f9187ad74014df453e8dd5b5804e7cd8d10987855a2ee8be816243e7057ac4, uses integer coordinates for twice each quaternion of the binary tetrahedral group. It checks 2,304 seam second derivatives, 1,728 score observable derivatives and 1,728 incoming transports. Dropping the mixed term in the seam derivative fails 528 times. These controls concern the group algebra, with no numerical claim about large-volume convergence.
