# Isotropic SU(2) checks on a square tube and a planar strip

The two regulators below allow explicit comparisons of lattice and physical units. Both use the Wilson defect \(W(g)=1-\tfrac12\operatorname{Tr}g=1-\cos\theta\), where \(0\le\theta\le\pi\) is the eigenangle. The tube has one spatial face on each time slice. The strip has free planar boundaries. Neither geometry supplies a spatial-volume limit for four-dimensional Yang–Mills theory.

## Square tube

Let the space slice be the boundary graph of one square with its face filled. Stack these squares over integer Euclidean time, with the four ordinary vertical plaquettes between consecutive slices. Give **all** faces the same inverse coupling \(\beta\). The two leading eigenvalues \(\lambda_0,\lambda_1\), in decreasing order, of the gauge-invariant row transfer satisfy

\[
\lim_{\beta\to\infty}\lambda_1/\lambda_0=(3-\sqrt8)^2.
\]

In particular the lowest excitation energy on this fixed tube diverges like \(-2\log(3-\sqrt8)/a_t\) when \(\beta\to\infty\) and the temporal lattice spacing \(a_t\to0\).

**Transfer operator.** Fix temporal gauge on an open time interval. With Haar probability on each spatial edge, the normalized temporal factor is central convolution by \(p_\beta(g)=e^{-\beta W(g)}/\int e^{-\beta W}\) independently on each edge. Common normalization constants cancel from eigenvalue ratios. The slice gauge quotient consists of class functions of the square holonomy, since three boundary edges form a spanning tree. Each update inserts four independent central increments into that holonomy. Conditional on the fixed input edges, moving these increments to the end of the word conjugates them by fixed transporters and may invert them. Their laws are central and inversion invariant. Splitting the spatial face weight equally between its two adjacent temporal intervals gives the exact radial transfer

\[
T_\beta=M_\beta C_{p_\beta}^{\,4}M_\beta,\qquad
M_\beta(g)=e^{-\beta W(g)/2}.
\]

Here \(C_p\) is convolution with \(p\). These operators preserve the conjugation-invariant subspace. The displayed transfer is compact, self-adjoint and positive. Positivity follows from the even convolution power of an inversion-symmetric kernel. Its positive continuous kernel has a simple leading eigenvalue.

**Rescaled kernel.** Identify \(SU(2)\) with the unit three-sphere and use \(g_x=\exp(i x\cdot\sigma/\sqrt\beta)\), where \(\sigma\) denotes the Pauli matrices and \(|x|<\pi\sqrt\beta\). The omitted antipode has measure zero. Relative to Lebesgue measure the Haar density is

\[
j_\beta(x)=j_\beta(0)\operatorname{sinc}^2(|x|/\sqrt\beta),
\qquad j_\beta(0)=(2\pi^2\beta^{3/2})^{-1}.
\]

Under the unitary change of density and extension by zero outside this ball, the integral kernel becomes
\[
\sqrt{j_\beta(x)j_\beta(y)}\,M_\beta(g_x)
p_\beta^{*4}(g_x^{-1}g_y)M_\beta(g_y).
\]
The one-increment density \(j_\beta(x)p_\beta(g_x)\) tends to the standard normal density on \(\mathbb R^3\). Indeed \(1-\cos\theta\ge 2\theta^2/\pi^2\), and Taylor expansion with dominated convergence normalizes the limiting Gaussian. It also gives \(j_\beta(0)\|p_\beta\|_\infty\le C\) and \(j_\beta(x)p_\beta(g_x)\le C e^{-c|x|^2}\) for \(\beta\ge1\).

For fixed \(x,y\), integrate the convolution over its first three increments in these coordinates. Their densities have the preceding Gaussian majorants. The last factor \(j_\beta(0)p_\beta\) is uniformly bounded. The rescaled logarithm of the last group argument converges to \(y-x-z_1-z_2-z_3\) for fixed first three increments \(z_i\), by differentiability of multiplication at the identity. The same Taylor expansion applies to such convergent arguments. Dominated convergence now gives
\[
j_\beta(0)p_\beta^{*4}(g_x^{-1}g_y)\longrightarrow
(8\pi)^{-3/2}e^{-|x-y|^2/8}.
\]
Since \(\|p_\beta^{*4}\|_\infty\le\|p_\beta\|_\infty\), the entire rescaled kernel has an \(L^2\) majorant \(C e^{-c(|x|^2+|y|^2)}\). It therefore converges in Hilbert–Schmidt norm to
\[
(8\pi)^{-3/2}\exp[-3(|x|^2+|y|^2)/8+x\cdot y/4].
\]
The rescaling intertwines conjugation with spatial rotation of \(x\). Norm convergence also holds on the radial subspace.

**Spectrum.** Mehler's formula diagonalizes the limiting kernel in scaled Hermite functions. For the kernel \(e^{-A(x^2+y^2)+Bxy}\) the ratio between adjacent one-dimensional Hermite levels is \(q\in(0,1)\) determined by \(B/(2A)=2q/(1+q^2)\). Here \(A=3/8,\ B=1/4\), so \(q=3-\sqrt8\). In three dimensions the relative eigenvalue is \(q^n\) at total degree \(n\). The first excited radial Hermite mode has degree two, since there is no rotational scalar at degree one and the centered quadratic radius is scalar. The variational characterization of the leading two eigenvalues gives convergence of their ratio. This proves the stated formula. [Mehler's formula, DLMF §18.18(vii)](https://dlmf.nist.gov/18.18#vii)

## Width-one planar rectangle

On a free strip of \(k\) elementary squares in a row, tree gauge can fix the bottom rail and all rungs to the identity. Its top edges become independent plaquette variables with law \(p_\beta\) (possible inversions preserve this law). The boundary holonomy is their ordered product. The mean of each group matrix is scalar by conjugation invariance, hence
\[
\mathbb E\,\tfrac12\operatorname{Tr}U_{\partial R}
=\left(\frac{I_2(\beta)}{I_1(\beta)}\right)^k.
\]
Indeed the class measure is \((2/\pi)\sin^2\theta\,d\theta\). Integrating \(\chi_n(\theta)=\sin(n\theta)/\sin\theta\) against \(e^{\beta\cos\theta}\) gives \(I_{n-1}(\beta)-I_{n+1}(\beta)=2n I_n(\beta)/\beta\). Thus the normalized convolution multiplier is \(I_n/I_1\) for dimension \(n\), including \(n=2\) for the defining representation. This exact planar calculation is classical. [Character expansion in two-dimensional Yang–Mills theory](https://academic.oup.com/ptep/article/2021/12/123B03/6415218)

The fixed-order Bessel expansion gives \(\log(I_2/I_1)=-3/(2\beta)+O(\beta^{-2})\). Consequently, for integer \(k=k(\beta)\), the holonomy tends to identity in probability exactly when \(k/\beta\to0\). Sufficiency follows from the mean defect and positivity away from identity. Necessity follows because \(W\) is bounded and a subsequence with \(k/\beta\) bounded below has mean defect bounded away from zero. If \(k/\beta\to s\in[0,\infty)\) the mean normalized trace tends to \(e^{-3s/2}\). It tends to zero for \(k/\beta\to\infty\). This checks the scale at which the identity test first loses concentration on this free strip. Dependence among the plaquettes of a four-dimensional filling requires a separate estimate. [Modified Bessel asymptotics, DLMF §10.40](https://dlmf.nist.gov/10.40)

## Numerical reproduction

Run **python3 tube_check.py** in this directory. The radial map \(f(\theta)\mapsto\sin\theta f(\theta)\) turns the characters into sine modes, with temporal kinetic eigenvalues \((I_n/I_1)^4\). The script multiplies by the spatial weight in angle coordinates and applies the kinetic factors in sine coordinates. Two grid sizes cross-check the top two eigenvalues. The numeric values test the formula independently of the Gaussian-kernel derivation. The finite grids provide no rigorous error certificate.
