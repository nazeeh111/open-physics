# Final Wilson pressure trace and winding audit

Verified Stack+ 0f662e9d058b8c19f42c84633c408d7422a96fd32d8906023f77d0465622d5e3 against work/channel14/wilson-circles.tex SHA-256 a707266d18e6ed0b2bdd3479e29489846c7c85cffe54b37dc90e0bda97883fdb. Section 6 and the winding contribution of Section 2 pass, including the low-mode terms, the general class function and short periods one and two.

## Winding gain

In the subordination formula the apparent \(1/t\) singularity at zero is cancelled by \(1-e^{-ts}\), and the heat difference uses a finite nonnegative sum of walk deficits at each positive t. The free continuous-time walk has six signed independent Poisson clocks at rate one, even when a projected step is a loop or two opposite steps share a target. On \(R^2\le t\le2R^2\), summing the one-dimensional Poisson mass products over order \(\sqrt t\) admissible starts gives \(c/\sqrt t\) for each required coordinate displacement. The tail of the total count at \(C_0R^2\) is less than half of \(c/R^3\) uniformly for sufficiently large \(C_0\). Thus the retained winding mass is \(\gtrsim R^{-3}\) at each t. Integrating the weight \(ct^{-3/2}\) gives another \(R^{-1}\).

For each retained word, the origins of any given swap vary by a fixed translation as the starting point varies. Counting the squared chord over those origins therefore costs \(C V(U)\). The number of swaps is \(O(R^4)\), so the triangle inequality gives \(O(R^8 V(U))\) in squared norm for the whole deformation. The sum of straight winding defects is \(R\sum_x a_x\), since the different starting heights give conjugates. Subtracting the error, taking the positive part, and multiplying by the lower mass produces \(cR^{-3}\sum_x a_x-C R^4V(U)\). The positive part is essential before multiplying a possibly negative lower bound by a lower estimate on the mass. The adjacent-column ribbon contributes at most \(C R^{-2} V(U)\) after weighting, absorbed for every \(R\ge1\). For the generalized group the definition \(a_x=\dim G-\operatorname{Tr}\operatorname{Ad}(P_x)\) directly matches the squared adjoint defect.

## Small modes and the gradient compression

The scalar Taylor comparison at the threshold r in Section 2 drops precisely \(O(\sqrt r\,n_\Delta(r))=O(N(r^2+r^{3/2}/R))\). The retained mixed-basis linear term vanishes because its spectral multiplier of X is block diagonal in the link directions, even in the presence of repeated eigenvalues. The remaining quadratic cost is \(C r^{-3/2}\|L_U\|_{\rm HS}^2\). The stated full-space embedded inverse inequality is the variational comparison needed to bound the fast diagonal of the inverse square root. The singular-value comparison under T preserves zero eigenvalues and costs \(O(Nr^2)\).

On the fast subspace, the omitted face rows vanish exactly and \(d^*T J\) has norm \(O(r)\). The small error of each good derivative is controlled by its own plaquette chord, including multiple occurrences of an edge. The derivative of the concave trace is therefore bounded by the bounded fast diagonals times the sum of those chords and the \(O(Nr^2)\) gauge term. The complement of W in the fast reference subspace costs \(O(J_0)\) by bounded norm and rank. In the remaining low compression the trace is at most \(C(mr+\sqrt{mN}\,r^2)\), using \(\sigma\le r^2\). After taking the square-root trace the mixed term factors exactly as
\[
  m^{3/4}N^{1/4}r
   =(m\sqrt r)^{3/4}(N r^{5/2})^{1/4}.
\]
Both parenthesized quantities are \(O(N\delta)\) with \(m\le C N(r^{3/2}+r/R)\), including \(R=1\). The separate low gradient threshold \(K r^2\) costs \(C N(r^3+r^2/R)\le C N r^2\). No low-mode inverse is used in either discarded block.

On the high gradient block the perturbation norm \(Cr\) is absorbed into \(\|\Delta_h^{1/2}\xi\|\) by fixing K large, so \(B\ge c\Delta_h\). Moving \(d^*TZ\) past its adjoint gives the upper trace contribution of exactly one copy of \(\Delta\), modulo \(O(Nr^2)\). The cost of adding the curl is the squared norm with \(\Delta_h^{-1/4}\). The term with \(D_*\) contains \(D_*d_*\) times the high inverse power. The stated comparison with \((\Delta_*+r^2)^{-3/2}\) holds by commuting spectral functions of \(\Delta_*\). Its diagonal estimate gives \(C N r^4(1+\log(1/r)+(Rr)^{-1})\le C N r^2\). Pinching in the stated direction therefore leaves two full scalar traces in the fast Hessian up to the displayed losses.

In the range \(R\le r^{-1/2}\) both curvature errors together are bounded by \(C r^{-2} V(U)\). The omitted part costs \(O(Nr^2+j)\) and the good part is at most a fixed small fraction of \(\beta V_g\) after reducing \(r_0\). Young's inequality absorbs the chord sum at the same order. The frozen minimum \(F_*\le F(U)\) gives the correct sign for the tilt. At larger R the trivial tilt bound \(C N/R^4\le C N r^2\) suffices. The last absolute discarded norm is absorbed because \(N r^2\ge R\ge1\).

The exact mixed-sign, mixed-stencil, winding and embedded-resolvent controls in short-hodge-return.md and power-hodge-return.md still apply, with unchanged finite identities. I did not repeat their runs. This verification concerns the pressure estimate at fixed regulators.
