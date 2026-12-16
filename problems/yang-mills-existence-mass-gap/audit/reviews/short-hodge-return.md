# Covariant trace and winding audit

Packet 5b6ce968d35c9a98bf69de7e1b3344974d1a086803d0d01576cfb4d4eb7b30d1, work/channel14/short-wilson.md, SHA-256 5559dde97dda3b8b5e6ca8a99b7a038096889cb635e38006b4927b89865e3e72. Scope is §3 and its interface with §§1–2. The proposed bound passes. I give two independent improvements of the trace estimate below. The localization error in §2 remains at the stated power.

## Original argument

Writing \(d_i=S_i-I\), normality holds even for a short self-loop, since \(S_i\) is orthogonal on the product over sites. The i-th diagonal block of the sum \(D^*D+dd^*\) is \(\Delta\). The ij block for \(i\ne j\) is
\[
 d_i d_j^*-d_j^*d_i=S_i S_j^{-1}-S_j^{-1} S_i .
\]
Conjugating on both sides by \(S_j\) relates it up to sign to the forward commutator. The latter is a translated pointwise difference of parallel transports, with norm at most a fixed multiple of the plaquette chord. This proves both the stated trace norm bound and \(\|L\|_{\mathrm{HS}}^2\le C V\), uniformly for \(R=1,2\) as well. The formula in §2 is the left derivative, including the two appearances of an edge when \(R=1\).

The derivative of \(\omega\) is \([s(s+4)]^{-1/2}\). Differentiating \(\operatorname{Tr}\omega(A+tB+\epsilon I)\) and using its angular integral against a resolvent proves trace subadditivity by inverse order against \(tB+\epsilon I\), then by \(\epsilon\downarrow0\). Thus \(X\le Y+|L|\) gives \(\operatorname{Tr}\omega(X)\le\operatorname{Tr}\omega(Y)+\operatorname{Tr}\omega(|L|)\) by eigenvalue monotonicity, where \(X=\operatorname{diag}(\Delta,\Delta,\Delta)\), \(Y=D^*D+dd^*\). Subadditivity once more and equality of nonzero \(dd^*,d^*d\) spectra give the desired factor \(1/2\).

In the heat expansion the Poisson clock has rate six with a uniform choice of the six signed steps, including distinguishable self-loops. The difference against the free trace is a sum of nonnegative closed-walk deficits. On the winding class \(R e_3\), the integrated probability lower bound is \(c R^{-4}\), coming from \(R^{-3}\) for position and \(R^{-1}\) for the Lévy density integrated over the chosen interval. The identity
\[
 \dim G-\operatorname{tr}\operatorname{Ad}P_x=q^2(1-|\phi_x|^2)
\]
uses the complexification of the real adjoint and remains independent of base height. There are R possible heights, which gives \(R^{-3}\sum_xa_x\) in the trace. The ribbon estimate charges each transverse edge its R mixed faces and gives \(C R^{-2}V\) after weighting. For \(\beta<R^{16}\) the claimed all-parameter pressure statement follows directly from the untilted estimate and \(\gamma F\le C N/R^4\le C N\beta^{-1/4}\). In the notation preceding §1, equality of the Perron norm survives gauge-invariant tilts. It does not identify traces of raw positive powers with those of the projection. Keep that distinction explicit.

## Improved off-diagonal perturbation bound

Put \(\mu=\beta^{-1/2}\). For \(x\ge\mu,\ y\ge0\),
\[
 \omega(y)\ge\omega(x)+\omega'(x)(y-x)-C x^{-3/2}(y-x)^2 .
\]
Use the second derivative when \(|y-x|<x/2\) and \(\omega(x)\le\sqrt x,\ \omega'(x)\le C/\sqrt x\) otherwise. For \(x<\mu\) retain only \(\omega(y)\ge0\). Sum with squared overlaps of orthonormal eigenbases of X and Y. The linear term vanishes as \(\operatorname{Tr}1_{X\ge\mu}\omega'(X)L=0\) by block diagonality. Hence
\[
 \operatorname{Tr}\omega(Y)\ge\operatorname{Tr}\omega(X)
 -C\sqrt\mu\,\operatorname{Tr}e^{-X/\mu}
 -C\operatorname{Tr}(X+\mu I)^{-3/2}L^2 .
\]
The scalar walk dominates norms of the covariant heat kernel blocks. On the torus their suprema at \(t\ge1\) are bounded by \(C(t^{-1/2}+H^{-1})^2(t^{-1/2}+R^{-1})\), by Fourier summation of the free heat kernel. Use a constant below one. A column of L has bounded support, even when sites coincide modulo a short period. Thus in the second trace integrate this upper bound against \(t^{1/2}e^{-\mu t}\) and multiply by \(C\|L\|_{\mathrm{HS}}^2\). Expanding and using \(H\ge R\), the combined loss is at most
\[
 C\left[N\beta^{-1}\log(2\beta)+H^2\beta^{-3/4}
                +H\beta^{-1/2}+\beta^{-1/4}\right].
\]
No spectral gap of the scalar or covariant Laplacian is assumed.

## Improved winding deformation

For each \(t\in[R^2,2R^2]\) condition the continuous-time walk on \(S_t=R e_3\) on the universal lattice. Its probability is at least \(c t^{-3/2}\) by independent coordinate walks. One elementary proof conditions each Poisson count of mean \(2t\) on the interval \([2t,2t+\sqrt t]\) with prescribed parity. Stirling gives a uniform lower bound for the total count probability and then \(c/\sqrt t\) for the admissible displacement, enlarging the fixed compact time range by continuity. Any subinterval of length \(u\le t/2\) has path law dominated by a constant times its free law, since the ratio is bounded by \(\sup_z p_{t-u}(z)/p_t(R e_3)\le C\). Thus its squared displacement has conditional expectation \(O(u)\) and the second moment of its jump count is bounded if \(u\le1\).

Split time into a dyadic tree with leaves of length at most one and at least \(1/2\), taking at least two leaves. Sort and cancel each leaf directly. Merge sorted child words by commuting distinct coordinate blocks before cancellation. The number of interchanges at a node is at most the product of the two child \(\ell^1\)-displacement lengths. Conditional Cauchy–Schwarz gives expectation bounded by C times the node duration. Each depth costs \(O(t)\) in expectation, so a fixed conditional fraction of all words use at most \(C R^2\log(2R)\) swaps. Averaging over translates on this fraction by Minkowski improves the integrated error to \(C N\log^2(2R)/\beta\). This is uniform in H. Each intermediate start is an honest translate of a predetermined position for that word, so no change of field-dependent measure is involved.

## Discriminating check

The exact integer control work/trace-resume/short_hodge_check.py tests nonflat signed rotations on \(4\times4\times R\) for all \(1\le R\le6\), rejects the opposite mixed sign, compares the mixed and forward Hilbert–Schmidt counts and reduces prescribed windings by the dyadic merge. Its word tests check the deterministic number bound at each merge. The conditional moment estimate is analytic. These checks address finite identities only.
