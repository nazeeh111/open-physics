# Repeated marks, heat tubes and small spatial periods

Verified Stack+ f4d502a77086d5aa6630c2c1316f63ce5be97d1039a9f9833157cb7c338d1186, work/wilson-resume/neutral-compact-sharp.md SHA-256 c800a46bba34e1d482ee1e9bdbb4c49c083b7cf8648bff9b793115242d0502ad. The one-site limit and tube comparison pass, subject to the earlier uniform chessboard bound and, if adjoints are included, the separately proved second moment. Below I give two complementary refinements which together remove the power restriction on H in the **pure compact** comparison, for the same spatial periods admitted in the chessboard estimate.

## Limits and spectral detection

Take the number of time steps in the finite-temperature trace to infinity first, at fixed Dirichlet radius, fixed k and spatial parameters. For the next limit extend the truncated states by zero and use strong semigroup convergence, convergence of the simple normalized positive ground states and boundedness of all the indicator multipliers. This carries the k-fold bound to the untruncated problem. Write \(P=1_A\). Compactness and positivity preservation give a nonnegative top eigenfunction of \(PT_\Delta P\) if its norm is nonzero. Its support is in A and its inner product with \(P\psi\) is strictly positive by positivity of the ground state. The k-th root limit of the matrix moments therefore gives the full restricted norm even if that overlap is small. With \(T_{\Delta/2}T_{\Delta/2}^*=T_\Delta\), the bound on \(P f\) is immediate. A single-time bound on \(P\psi\) alone would not justify that step. The V expectation is \(O(M/\sqrt J)\) by nonnegativity and the upper energy bound. Markov and the union bound give the same measurable safe set for the ground state and each considered eigenfunction.

## Heat estimate and path comparison

For \(P_t=\exp(t\Delta_G/2)\), the invariant vector fields commute with \(P_t\). Differentiating \(P_s\log(P_{t-s} f)\) and \(\log P_s((P_{t-s} f)^2)\) along a minimizing constant-speed geodesic gives the stated log-Harnack and squared Harnack inequalities by completion of a square. In the former use \(t=h/2,\ f(z)=p_t(z,y)\). The entropy lower bound relative to Haar follows from testing against \(-d(z,y)^2/h\): its exponential integral is at most \(C h^{\dim G/2}\) and the mean under the heat law of \(d(z,y)^2\) is \(O(h)\) by the compact embedding and bounded diffusion coefficients. Thus \(p_h(x,y)\ge c h^{-\dim G/2}\) uniformly for \(d(x,y)\le C_1\sqrt h\). In the squared Harnack inequality integrate on a geodesic ball of radius \(\sqrt h\); the lower volume bound gives \(\|P_h\|_{2\to\infty}\le C h^{-\dim G/4}\). Symmetry and composition give the upper density bound.

The part of the endpoint density with an exit by time \(h/2\) is bounded by the density upper bound at \(h/2\) times the exit probability during that half. The probability tends uniformly to zero as the tube multiplier grows, using the bounded matrix-coordinate martingales, bounded drift and uniform comparison of distances. For the second half reverse time and subtract \(C_1\) from the tube multiplier. This proves the required restricted lower bound. Products of independent link tubes may be taken over different deterministic partitions on different links. The central fact is that the action control holds simultaneously at every continuous time inside that product event.

At fixed \(\tau\) and safe adjoint endpoints the Gaussian bridge moment is bounded as asserted by the straight interpolant and trace of its covariance. The kinetic density has cost \(O(M/\tau)\) for the stated bounded total endpoint squared lengths. Jensen applies for each compact history. The ground-state supremum estimate follows at free time \(J^{-1/2}\) by tensoring the compact \(2\to\infty\) estimate and its Euclidean counterpart, with normalization \(e^{O(M)}\). Finally the restricted determinant integral divided by two is at least \(9/16-1/16=1/2\) by orthogonality and Cauchy on the complement. The resulting norm deficit at time \(\tau\) gives the excess by \(1-e^{-\tau\lambda}\le\tau\lambda\).

## Refinement I. Separate tube partitions for the fast contraction

Put \(\sigma=J^{-1/4}\). In the pure compact model take \(H\ge c_0 J^{1/12}\) with any chosen fixed \(c_0>0\). For each safe endpoint use the path of §3. Only the stage \(e^{tX_e}\), reducing the d-dimensional transverse links after gauge fixing, needs a shorter time. Put \(b=\sigma+H^{-2}\). By the fourth-power gauge bound,
\[
 \sum_e |X_e|^4\le C M b^2,\qquad
 \sum_e |X_e|^2\le C M b.
\]
Copies over the fixed short direction cost a constant. During this phase \(V\le C M b^2\) by the same interpolation proof. Give this phase duration \(\tau=\sigma b\). Use for link e a private uniform subdivision of this phase with
\[
 m_e=\left\lceil1+\tau/\sigma^2+|X_e|^2/\tau\right\rceil,
 \qquad h_e=\tau/m_e .
\]
A stationary reference link uses \(X_e=0\). Each reference displacement is at most \(\sqrt{h_e}\), and \(\sqrt{h_e}\le\sigma\). The integrated heat cost is \(O(\sum m_e)=O(M/\sigma)\) by the tube estimate. To concatenate phases, integrate the shared endpoint at each interface over a ball of radius the smaller of the two adjacent link radii. These radii are bounded below by powers of \(\sigma\) since the group logarithms are bounded and \(\sigma^2\le\tau\le C\sigma\). The finitely many interfaces cost at most \(C M|\log\sigma|\), absorbed at scale \(M/\sigma\). Equivalently a uniform radius \(c\sigma^2\) works at every phase interface.

Every configuration in the product tube satisfies \(V\le CM(b^2+\sigma^2)\le CM b^2\) by bounded plaquette incidence, so the integrated magnetic cost of the fast stage is bounded by
\[
          C M J\tau b^2=C M \sigma^{-3} b^3\le C_{c_0} M/\sigma ,
\]
because \(H\ge c_0 J^{1/12}=c_0\sigma^{-1/3}\) gives \(b\le C_{c_0}\sigma^{2/3}\). All other stages have bounded link speed over a unit reference parameter and potential at most \(CM\sigma^2\), so give each duration \(\sigma\) and use the common partition in the original proof. The total kernel time is comparable to \(\sigma\) and chosen independently of the two endpoints. All tube costs have the desired order.

## Refinement II. A small-period contraction without an infrared remainder

Suppose now \(H\le c_0 J^{1/12}\) and \(d=2,3\). After the preliminary short-circle gauge, averaging and centralization of §3, let \(E=\sum_{p\ \mathrm{transverse}} |I-U_p|^2\) on one transverse copy. Thus
\[
                        H^3 E\le C H^{d+3}J^{-1/2}\le C c_0^6
\]
for \(H\ge1\), with fixed constants from the safe set. Choose \(c_0>0\) sufficiently small. The following construction keeps the one-copy transverse energy below \(CE\), with every link speed bounded uniformly over a unit reference parameter. Perform it identically on all short-circle layers. Disagreement between central short labels then costs the same as before.

For one transverse direction i, write \(P_x\) for the length-H holonomy starting at x along that axis. For \(j\ne i\), the strip bound gives
\[
 d(P_x,U_j(x)P_{x+e_j} U_j(x)^{-1})
    \le C\sum_{a=0}^{H-1}|I-U_{ij}(x+a e_i)|.
\]
Along i there is exact conjugacy. To compare any two base points up to conjugation, follow coordinate paths with fewer than H steps per transverse direction. For any fixed transverse direction these ribbons use disjoint plaquettes, so their total cost is at most \(C H\sqrt E\) by Cauchy. All \(P_x\) therefore have spectra inside a small common neighborhood of one spectrum. For example the chord-to-operator bound and the resolvent estimate for normal matrices show inclusion in the union of small arcs around those eigenvalues.

Pick a cut at the midpoint of a largest gap in that reference spectrum. All eigenvalues are uniformly separated from the cut, since the gap has angular width at least \(2\pi/q\). The branch of the matrix logarithm is bounded, equivariant under conjugation and Lipschitz on this set. In Hilbert–Schmidt norm this follows by evaluating two spectral resolutions in their mixed bases and applying the scalar chord-Lipschitz bound. Its trace lies in \(2\pi i\mathbb Z\) by determinant one. By the small uniform comparison up to conjugation it is the same integer multiple on all \(P_x\). Subtract the common scalar trace divided by q, obtaining \(L(P_x)\in\mathfrak{su}(q)\) with \(\exp L(P_x)=z^{-1}P_x\) for one center element z.

For \(0\le s\le1\) replace each i-link by
\[
              U_i^{(s)}(x)=\exp[-s L(P_x)/H] U_i(x).
\]
Here \(P_x\) comes from the original field at this stage. Equivariance and exact conjugacy along i make the new holonomies \(\exp[-sL(P_x)]P_x\), hence z at the end. The other coordinate holonomies are unchanged. Each mixed plaquette chord is bounded by its old chord plus
\(C H^{-1}\sum_{a<H}|I-U_{ij}(x+a e_i)|\) by the ribbon bound and conjugation equivariance. Squaring and summing over all starts costs at most \(CE\) by the contraction of the averaging operator. Iterate over at most three directions, choosing \(c_0\) to accommodate the fixed growth factors. All coordinate holonomies now equal their respective central values.

Factor those center elements off on one fixed seam in each coordinate in the algebraic description of the field. The reduced field has all coordinate holonomies identity and exactly the same plaquette chords. There is a gauge in which its link chords \(a_e\) satisfy
\[
            \sup_e a_e\le C\sqrt{HE},\qquad
            \sum_e a_e^2\le C H^2 E .
\]
For the proof choose a slice perpendicular to the first axis having transverse energy at most \(E/H\). Gauge every parallel line to identity along that axis, starting the gauge from that slice and closing because the line holonomy is identity. On the slice use the induction hypothesis in dimension \(d-1\), extending that gauge constantly in the first coordinate. Transverse edge values differ from their slice values by telescoping in the first direction, with each squared deviation at most H times the sum of squared mixed face chords on that line of faces. The supremum is therefore bounded as claimed. Summing squares over the H levels costs at most \(C H^2 E\), including the copied base contribution \(C H\cdot H^2 E/H\). In dimension one identity holonomy permits complete gauging to identity.

Apply the resulting gauge to the actual field including the central seams, implementing it along bounded geodesics. In the reduced field the shortest log fourth sum is at most \(C H^3 E^2\le CE\). Thus interpolation to the identity of the reduced field keeps the energy \(O(E)\). Keep the central seams in place during that interpolation, then contract each along a path of diagonal matrices from the common central value to identity. These paths commute across axes and add no transverse plaquette cost. This proves the required path in the small-period range and the standard tube proof applies directly. Together with Refinement I the compact lower bound covers every period for which the repeated-site hypotheses hold.

## Checks and scope

work/trace-resume/neutral_sharp_heat_check.py SHA-256 59eee1d28987821ebba4a5bb57fe6fc1357194a0d5e5e580ec02561a4558fb81 checks 52 exact scales and 15 floating \(SU(2)\) center contractions in dimensions two and three. The center tests randomly conjugate fields containing nontrivial seams, check the final holonomies and reject putting the logarithmic multiplier on the wrong side in every case. The exact scalar examples distinguish one-time rarity from repeated rarity. The heat and volume estimates are analytic. This is a finite Hamiltonian lower bound for compact short circles, with no conclusion about the four-dimensional infinite-volume mass.
