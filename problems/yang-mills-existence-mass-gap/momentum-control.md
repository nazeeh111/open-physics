# Nonzero spatial momentum in Gaussian stochastic and physical time

Consider the real free scalar field on Euclidean \(\mathbb R^4\) with covariance \((m^2-\Delta)^{-1}\), \(m\ge0\). Use the stationary stochastic heat equation with drift \(-(m^2-\Delta)\) and noise amplitude \(\sqrt2\). The stochastic-time generator below has its nonnegative sign. Momentum \(p\in\mathbb R^3\) always refers to spatial translations. The physical Hamiltonian comes from Osterwalder–Schrader reconstruction in the fourth Euclidean coordinate. These time evolutions have different units.

For \(p\ne0\), the centered stochastic spectral threshold and the physical threshold are respectively
\[
  b_{\rm st}(p)=\inf_{n\ge1}\left(nm^2+\frac{|p|^2}{n}\right),
  \qquad
  b_{\rm ph}(p)=\sqrt{|p|^2+m^2}.
\]
These are lower edges of momentum-fiber spectra. A sharp nonzero momentum describes a fiber of the translation direct integral; localized finite-norm states on \(\mathbb R^3\) use momentum packets. For an open momentum patch the corresponding bottom is the essential infimum of the displayed function over that patch.

## Stochastic time

On linear Gaussian observables the stationary Ornstein–Uhlenbeck semigroup at stochastic time \(\tau\) multiplies the Fourier mode \(q=(u,k)\in\mathbb R\times\mathbb R^3\) by \(\exp[-\tau(m^2+u^2+|k|^2)]\). Here \(u\) is the Euclidean frequency of the field configuration; it is integrated over even after the spatial momentum is fixed. This one-particle space is \(L^2(d^4q/(m^2+|q|^2))\) up to Fourier conventions and complexification. The massless covariance is locally integrable at \(q=0\) in four dimensions.

Conditioning a Gaussian Wick exponential on the initial configuration sends it to the Wick exponential of its evolved linear argument. Expanding in its test parameter and polarizing proves that the \(n\)th homogeneous chaos evolves by the \(n\)-fold symmetric tensor power of the linear semigroup. Wick polynomials span Gaussian \(L^2\). Consequently its centered nonnegative generator is the direct sum, over \(n\ge1\), of multiplication by
\[
  nm^2+\sum_{j=1}^n(u_j^2+|k_j|^2).
\]
A spatial translation of all arguments adds the phase of total momentum \(p=\sum_j k_j\). In the corresponding fiber, Cauchy–Schwarz gives \(\sum_j|k_j|^2\ge |p|^2/n\). The frequency contribution is nonnegative. Conversely, concentrate symmetric wave packets near \(u_j=0,\ k_j=p/n\) with the total momentum constraint. At \(p\ne0\) every small relative neighborhood of this point has positive fiber measure, including at \(m=0\). Normalized indicators of such symmetric neighborhoods approach this Rayleigh infimum. This proves the stochastic formula, including the infimum across chaos orders. The construction claims a spectral infimum and requires no plane-wave eigenvector.

For \(m>0\), adjacent orders \(n,n+1\) have equal thresholds at \(|p|=m\sqrt{n(n+1)}\). Their difference in increasing order is \(m^2-|p|^2/[n(n+1)]\); this orders all the crossings. For \(|p|\le\sqrt2m\) the first chaos attains the lowest order. For large \(|p|/m\), the minimizing integer is near \(|p|/m\). At \(m=0\), the thresholds \(|p|^2/n\) decrease to zero for **every** finite \(p\). Restricting the number of chaos orders artificially to \(n\le N\) would leave the positive stochastic edge \(|p|^2/N\).

## Physical time

Fourier transformation of \((u^2+|k|^2+m^2)^{-1}\) in \(u\) gives \(e^{-|t|\omega_k}/(2\omega_k)\), \(\omega_k=\sqrt{|k|^2+m^2}\). Wick products and Gaussian reflection reconstruct free Fock space, with physical energy \(\sum_j\omega_{k_j}\) in the \(n\)-particle sector. The triangle inequality in \(\mathbb R^4\), applied to the vectors \((m,k_j)\), bounds this by \(\sqrt{n^2m^2+|p|^2}\) from below. Equal momenta \(k_j=p/n\) attain the infimum in the same wave-packet sense. Taking the infimum over sectors gives \(b_{\rm ph}\) above. In particular at \(m=0\) the physical threshold at fixed nonzero \(p\) is \(|p|\), even though the global mass gap is zero.

Removing the spatially invariant sector does remove any exactly invariant flux function. On a patch with \(|p|\) bounded away from zero it still permits arbitrarily many soft modes that share the total momentum. Their stochastic relaxation can be arbitrarily slow. A Wilson-theory argument based on a nonzero momentum patch would need control of all physical sectors it invokes, or a bound on the chosen observables' overlap with the omitted slow modes. This Gaussian test gives no comparison constant for Yang–Mills.

Run **python3 momentum_check.py** in this folder to test the crossing formula, the physical triangle bound, and near-minimizers in a discretized spatial momentum fiber. The finite grid illustrates the estimates; the continuum and unbounded-order conclusions follow from the proof.
