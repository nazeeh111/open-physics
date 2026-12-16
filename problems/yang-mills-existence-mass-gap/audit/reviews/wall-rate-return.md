# Independent return on the Wilson wall rate

I verified workspace-root Stack+ packet 25ac95fb0cd28f29cbeaf829319fe0955498f88cd364c33c5cd72bdeb95e958a, retrieved the pinned wall-prediction.tex and checked its SHA-256 75d702bbdb766a468bd27fd211335ff6b1a0cd0d0e06663133d083755008fab8. This review concerns Sections 5–7 under the comparison, selection and stress hypotheses in the paper. I checked relevant source statements and the argument of the companion phase selection paper. I did not run the external Lean development.

## Decision

I found no mathematical blocker in these sections. The conclusion on the actual selected law is conditional on the comparison and stress inputs. The finite Wilson inequality is unconditional once the specified regions and selection weights have been fixed. The necessary quantitative lower bound on the accumulation of normalized variance losses remains open. I sent the author an optional pointwise strengthening below.

## Stress test, lines 614–773

The companion spin-two comparison uses the full translation Ward identity, the bounded padded insertion hypothesis, relativistic spectrum, simple vacuum and nonzero complement. Its polarization convention gives exactly \(m\le M_2\le 2m<\infty\). For \(w=e_1\times p\), restriction of \(R\) to the transverse plane gives eigenvalues \(\pm |p|^2|w|^2/2\), with the remaining eigenvalue zero. The boost block leaves it fixed on both sides. Thus the squared weight is \(|p|^4|w|^4/2\), without a power of \(s^{-1}\). A line of momenta where that weight vanishes has zero shell measure. Both scalar and null polarizations vanish identically in the contraction. Four derivatives have multiplier \(i^4=1\) and the positive time displacement supplies the stated heat factor. The derivative and inclusion maps of Euclid/Differential.lean act on the labels in separated correlations. The argument does not require passing a derivative through an arbitrary conditional law.

On the chosen band, \(a\Lambda<\pi\) excludes aliasing. If the annular edge energy at \(p_1\) exceeds the cap, each visible \(a(E-|p|)\) is at least \(a(\Lambda-p_1)\). If the edge lies below the cap, use subannuli approaching \(p_1\) and mass in the support approaching the infimum. The same clipped minimum works at equality or for empty restriction. The root formula, the stated lower bound on \(m\) and the equivalences use the capped rate, with the square root taken after conversion to physical energy units. For the moment claim, \(E+|p|\) lies in \([2p_0,2\Lambda]\), and a fixed ball away from the exceptional line has a positive lower weight for all sufficiently small \(s\). The positive 00 stress entry on a compact momentum annulus bounds the \(s^{-2}\) moment regardless of any additional null contribution. Monotonicity is needed only for \(L_n\) to infer \(o(1/n)\) from \(\sum n L_n^2<\infty\).

## Wilson sheets, lines 776–932

Lattice/Scale.lean has period_four, side_four and the integer ratio toDepth. Consequently the second reflection slice exists and \(a_r/\varepsilon\) is an integer. In the companion phase-blocks.tex lines 1148–1199 the selecting cylinder and its reflected copy may be sent away from all fixed regions after their placement errors have been made small relative to the normalizing mean. Translation invariance is used in that limiting placement only. No uniform lower bound on finite selector means is needed. A fixed trigonometric polynomial changes the packet's spatial support by a finite amount, without changing its time support. With the given buffer and the two extra lattice steps, the translated packet and its finest-level dependence halo lie beyond the moving wall through \(m_n\). The other wall still leaves room for the positive selector at sufficiently large period. These order choices are necessary for the conditional independence used here.

Conditioning on the two spatial slices fixes every plaquette contained in them. All other plaquettes split into the two complementary cylinders, including temporal links ending on the slices. The selectors lie strictly on their respective sides. At \(s=0\) reflection exchanges the two conditional laws, giving the modulus square of the conditional mean even for a complex packet. Conditional independence of the auxiliary random draws in disjoint dependence regions identifies this product with the selected reflected correlation. At \(t>s\), conditioning on the inner pair of slices separates \(X\) and the outer pair. The projection identity uses this conditional independence and avoids any nested sigma-field assumption. In particular all cross terms in the variance difference are correct.

The budget telescopes exactly, with the zero case handled separately. Jensen bounds the incoming norm before the multiplier norm is applied in the translation-invariant limiting law. Numerical constants are consistent with a squared norm and a lag \(2n\). The liminf cost and limsup incoming bound in their stated order imply the strict rate. This argument alone supplies no lower bound on the cost.

## Divergence and transport, lines 934–1172

The gauge input is a closed unitary subgroup. Gauge/MatrixGroup.lean and Wilson/Law.lean use the normalized real trace, product Haar and one price per face, with the inverse coupling multiplying their sum. No representation dimension is missing in the spatial or temporal derivative bounds. Since the varied coordinates avoid both selecting weights, integration by parts can be done first on just those factors. Positivity of the marginal and smoothness of \(B_s\) follow by compactness and the fact that neither selector nor the finest packet reads the wall links. The extension vanishes on \(\mathcal W_t\), giving \(\mathbf E[B_t D_V]=0\). Conditioning on \(\mathcal W_s\) then permits subtraction of its mean inside the pairing. The divergence trace is \(\operatorname{tr}((\nabla V)^2)\), with derivatives in opposite order. This contraction and the Ricci term yield the displayed cancellation of the acceleration term by a second integration by parts.

Sorting the tangent blocks by wall, interior spatial links and temporal links leaves only unpaired off-diagonal derivatives out of the central and temporal columns. The noncentral spatial diagonal blocks are constant-length infinitesimal translations at fixed other links. Their signed derivative trace cancels Ricci. For a plaquette \(U_j A U_{j+1}^{-1}B^{-1}\) the next direction is \(B^{-1}Y B\). Substitution moves the next exponential through \(B^{-1}\) to the right of the holonomy. Trace cyclicity then gives \(c_j-c_{j+1}\). This is unchanged for the reversed temporal line with the corresponding inverse transports. Two individual derivatives on a spatial face cost at most the product of the normalized Hilbert–Schmidt lengths. Summing the four-term square over the four incident spatial faces gives 16, and the central-only temporal profile adds two. The optimized quadratic value includes the center potential exactly once. The Gaussian score after centering has factor \(+\beta c_{K-1}\) and the argument also works for \(K=1\).

## An optional one-sided pointwise version

Fix the two spatial walls \(x=\mathcal W_s\). Let \(H_{\rm in}(x)\) be the partition integral over the entire inner region bounded by these walls with its own positive selector, omitting pure wall plaquette actions, which cancel in conditioning. Denote its conditional expectation and variance by \(\mathbf E_x,\operatorname{Var}_x\). Use both profiles only for \(0\le j\le K\), with \(c_0=1,c_K=0\). Move the walls by the product geodesic \(x(z)=\exp(zv)x\) with \(v\) fixed at \(x\). Hold temporal links fixed and rotate each interior spatial link in the two strips at \(1\le j<K\) by the prescribed transported direction. At fixed temporal links this is a product of Haar-preserving left translations. The rotations read \(x\) only through the frozen direction and avoid all selected links and the endpoint \(\mathcal W_t\).

Let \(\mathcal S_{\rm in}(z)\) be the inner action after these substitutions with the two pure wall actions excluded, and set \(R=-\beta\mathcal S_{\rm in}'(0)\). The conditional mean \(B_s(x)=\mathbf E_x B_t\) has the differentiated formula
\[
      \mathrm d B_s[v]=\mathbf E_x[(B_t-B_s)R].
\]
A second differentiation of the log partition function gives
\[
 \operatorname{Var}_x R
 =\operatorname{Hess}\log H_{\rm in}[v,v]+\beta\,\mathbf E_x\mathcal S_{\rm in}''(0).
\]
The pointwise denominator in Cauchy–Schwarz is therefore bounded by
\[
 J_x(v,v)=\operatorname{Hess}\log H_{\rm in}[v,v]
       +\beta\left(\sum_{j=0}^{K-1}(c_{j+1}-c_j)^2|v|^2
            +\sum_{j=1}^{K-1}c_j^2\mathbf E_x H_j(v)\right).
\]
In particular \(J_x\) is nonnegative. The central spatial Hessian vanishes from this expression by the choice of normalization of \(H_{\rm in}\). The derivative is taken at fixed \(x,v\), so the inequality \(|\mathrm d B_s[v]|^2\le\operatorname{Var}_x(B_t)J_x(v,v)\) permits measurable dependence of \(v\) on \(x\). Applying this separately to real and imaginary parts gives the integrated lower bound
\[
 \mathbf E|B_t-B_s|^2\ \ge\
 \mathbf E\sum_{F=\operatorname{Re}B_s,\operatorname{Im}B_s}
          \langle\nabla F,J_x^\dagger\nabla F\rangle .
\]
Here gradients have no component in the kernel of \(J_x\) by the preceding pointwise inequality, and \(J_x^\dagger\) is the Moore–Penrose inverse. At \(s=0\) a symmetric two-sided extension would include an independent copy of the inner score variance conditional on \(x\). Omitting the exterior removes it. Bounding the extra Hessian term in useful physical directions remains a separate problem.

## Independent controls

I ran python3 -B work/gap-only/wall_rate_audit.py with SHA-256 42d45d40003e6d2fb453751da6dc626457ca7e8c6975325e808dcfe4b6c76283. Six exact two-wall comparisons use a nonabelian permutation Wilson transfer on a transverse self-loop at period twelve, with a selector and its reflected copy. All double, projection and variance identities pass. For 120 noncommuting unit-quaternion plaquettes with both temporal orientations, the transported exponential identity passes and the reversed adjoint fails in all 120. Twenty quadratures on a circle chain verify the one-sided covariance and second-derivative formulas and show both signs of the log Hessian. These are finite diagnostics, independent of the proof and of any rate in the continuum.
