# Temporal seam observations

Stack+ packet a11902934312001242d8b20c741232d782d5585706a7cf9cc7e080ebdd811f52 at the workspace root verified against work/channel14/seam.md SHA-256 bd03334beb53760bcae79567f5ffeab8e5cf3c381d4d4fca3693d49f0985ca02. The identification and weak-observation estimate pass. I give a sharpening at fixed volume below.

## Normalization and limits

A single advancing gauge multiplies the upper spatial configuration at its vertices. In the raw record matrix only the upper projection occurs. An unmarked neighboring transfer on the lower side acts on the projected subspace, so the extra lower projection is legitimate under the trace and for every return to the seam. This requires at least one intervening transfer or an independent justification for projection. The mark contributes the diagonal constant $-sm$ and the cross term $-s\langle A,B\rangle$, with the latter canceling at $s=\beta$. The rank-one endpoint is therefore at the given precision. The scalar from replacing the transfer by its normalization cancels in $2\log W(N)-\log W(2N)$, including the half-weight conventions. At fixed regulator
\[
 \log W(N)\le 2\log W(N)-\log W(2N)\le 2\log W(N)
\]
by positivity of the spectrum and the eigenvalue one. This uses the original coupling and spatial system for the doubled length. Thus the physical target is expressed per spatial volume, at time $hN\to T$, with the cutoff removed before the volume limit and then $T\to\infty$. No comparison among retuned transfers follows.

## Low precision

Use gauges only at the two lower endpoints of a marked spatial edge $e$, independently on both sheets, before tilting by the common observation. They preserve the underlying Wilson law. In the auxiliary conditional problem with unrotated links held fixed each transformed $A_e$ and $B_e$ is Haar at zero observation, even though they need not be independent. Their mean sum is $2\bar u$, where $\bar u=\int u\,du$ can be a nonzero projector. Conditional on the fixed underlying links the two sheet gauge averages factorize exactly at each observation. The mean perturbation of their sum has norm at most $C\sum_{l\sim e}|y_l|$ by the bounded covariance derivative on the locally incident edges. The sheet covariance thus costs at most $C\sum_{l\sim e}|y_l|^2$. With the weight proportional to $h_s(y)\gamma_s(dy)$, $\nabla_{y_e}\log h_s$ is the mean of a sum of two unit-norm matrices and has norm at most two. Gaussian integration by parts gives
$\mathbb E|y_e|^2\le s(\dim E_e+2\sqrt{\mathbb E|y_e|^2})$, hence $O(s)$ uniformly for $0\le s\le1$. The integrated contribution through $s_0$ is $O(M s_0^2)$. Dividing by the physical volume gives $O(h^{-3}s_0^2)$ and requires $s_0=o(h^{3/2})$ to discard it by this estimate.

## A strictly positive leading coefficient

At fixed system with ordinary spatial cycles and $\beta>0$, define $V_e$ as the real covariance matrix of $A_e+B_e$ under the endpoint gauges with the configuration held fixed. Rotate all lower vertices, independently on both sheets. Underlying fields are distributed with the Wilson law times the gauge-averaged tilt. The derivative at zero of the conditional mean on $e$ in the direction $y$ is $V_e y_e$. Mixed terms with another edge vanish by integrating its vertex not incident to $e$, which is available on a spatial graph without parallel edges. The bounded Taylor remainder is $O(\|y\|^2)$ at fixed system. Conditional independence of the sheet gauges, the scaling $y=\sqrt{s}\,\xi$, and dominated convergence using the exponential bound in $\|\xi\|$ yield
\[
 \lim_{s\downarrow0}\frac{\mathbb E_{\tau_s} C_s}{s}
  = \sum_e\sum_{i,j}\operatorname{Cov}_{2N}
                   (V_{e,ij}^{(0)},V_{e,ij}^{(1)}).
\]
Each summand is the normalized squared Hilbert--Schmidt norm of a projected insertion orthogonal to the unmarked return, since the twirled covariance is symmetric under swapping the two slices. Suppose the sum at one edge were zero. Then the insertion of $\operatorname{tr} V_e=2+2\langle A_e,B_e\rangle-4|\bar u|^2$ would be proportional to the return. On gauge invariants the transfer is injective by the positive character expansion and faithfulness, so powers on each side have dense range. Removing those powers and the invertible spatial half-weights would give proportionality for insertion of the single relative-link statistic $D^{-1}\operatorname{Re}\operatorname{Tr}(A_e B_e^*)$ in the kinetic convolution. Applying first to constants determines the proportionality factor. It follows that the derivative in $\beta_e$ of the kinetic convolution normalized to preserve constants would vanish on invariant functions.

In fact some irreducible constituent $\rho$ of the faithful representation has normalized single-link eigenvalue $a_\rho(\beta)$ with $a_\rho'(\beta)\ne0$. The weighted sum of these derivatives with the constituent dimension fractions is the strictly positive variance of $D^{-1}\operatorname{Re}\operatorname{Tr}(g)$ under the one-link relative kernel. Also $a_\rho(\beta)>0$ by strict positivity. The trace in $\rho$ of the holonomy around a simple spatial cycle containing $e$ is a nonzero invariant function with convolution eigenvalue $\prod_{l\in\text{cycle}}a_\rho(\beta_l)$. This has a nonzero derivative in $\beta_e$, a contradiction. Thus the linear integrand at the origin is genuine for a nontrivial group. There is no regulator-independent lower bound implicit in this fixed-system coefficient.
