# A physical threshold from information between reflected boxes

Suppose one Euclidean box carries an ordinary probability law \(\mu\) for its observables on a standard Borel space. At each Euclidean time separation \(t\), let \(\nu_t\) be the joint law of that box and its reflected translate, in matched coordinates, with both marginals \(\mu\). This note gives a criterion **conditional on such a probabilistic realization**. A Wightman stress tensor or a list of Schwinger functions alone does not supply this all-observable box law.

## Criterion

Let \(H\ge0\) be the physical Hamiltonian with unique unit vacuum \(\Omega\), and assume \(\mathcal H_0=\Omega^\perp\ne\{0\}\). Write \(m=\inf\sigma(H|_{\mathcal H_0})\), including the possibility \(m=0\). Assume a contraction \(J:L^2_0(\mu)\to\mathcal H_0\) with dense range such that for all bounded centered \(f,g\),
\[
\int\overline{f(x)}g(y)\,d\nu_t(x,y)
=\langle Jf,e^{-tH}Jg\rangle
\]
for all sufficiently large \(t\). Here \(L^2_0\) denotes square-integrable functions of mean zero. In an Osterwalder–Schrader realization, \(J\) can be the positive-time box map followed by vacuum subtraction. Its norm bound follows from Cauchy–Schwarz for the reflection form and equal reflected marginals. Density in the entire centered physical space is an additional assumption; a restricted observable family can miss spectral sectors.

Suppose the identity holds at some \(t_0\) and at every \(t\ge t_0\), and
\[
\chi^2(t_0)=\int\left|\frac{d\nu_{t_0}}{d(\mu\otimes\mu)}-1\right|^2d(\mu\otimes\mu)<\infty.
\]
Let \(I(t)=D_{\rm KL}(\nu_t\|\mu\otimes\mu)\) denote mutual information with natural logarithms. Then
\[
\lim_{t\to\infty}-\frac{\log I(t)}{2t}
=\lim_{t\to\infty}-\frac{\log\chi^2(t)}{2t}=m.
\]

**Proof.** On \(L^2_0(\mu)\), \(D_t=J^*e^{-tH}J\) is positive. Extend it by zero on constants. The centered pair kernel at \(t_0\) is its Hilbert–Schmidt kernel, identified by testing bounded product functions and using the marginal identities. Thus \(\|D_{t_0}\|_{\mathrm{HS}}^2=\chi^2(t_0)\). Functional calculus gives
\[
0\le D_t\le e^{-m(t-t_0)}D_{t_0}.
\]
A positive operator dominated by a positive compact operator is compact: the Rayleigh form on the orthogonal complement of a sufficiently large finite spectral projection of the dominator is uniformly small, which approximates the square root of the dominated operator in norm by finite-rank maps. The min–max principle now compares their ordered eigenvalues. Squaring and summing gives \(\|D_t\|_{\mathrm{HS}}^2\le e^{-2m(t-t_0)}\chi^2(t_0)\). Testing rectangles identifies its \(L^2(\mu\otimes\mu)\) kernel with the density of \(\nu_t-\mu\otimes\mu\), hence the squared norm equals \(\chi^2(t)\). Jensen's inequality for the logarithm, taken under \(\nu_t\), gives \(I(t)\le\log(1+\chi^2(t))\le\chi^2(t)\).

For any \(\epsilon>0\), the centered spectral projection onto \([m,m+\epsilon]\) is nonzero. Bounded centered functions are dense in \(L^2_0(\mu)\); contraction and the dense-range hypothesis therefore give a bounded \(f\) whose image has projected norm \(c_f>0\). Spectral positivity and Pinsker's inequality imply
\[
c_f^2e^{-(m+\epsilon)t}
\le\langle Jf,e^{-tH}Jf\rangle
\le 2\|f\|_\infty^2\|\nu_t-\mu\otimes\mu\|_{\rm TV}
\le\|f\|_\infty^2\sqrt{2 I(t)} .
\]
Here total variation is the supremum over events. This lower estimate and the preceding upper estimate squeeze both logarithmic rates, also when \(m=0\). Let \(\epsilon\downarrow0\).

## Gaussian check

For two standard Gaussian variables with correlation \(c=e^{-mt}\), \(m>0\), direct integration of the bivariate normal density gives
\[
I(t)=-\tfrac12\log(1-c^2),\qquad
\chi^2(t)=\frac{c^2}{1-c^2}.
\]
The pair is realized by the stationary Ornstein–Uhlenbeck semigroup, whose centered Hermite levels have energies \(m,2m,\ldots\). In particular \(I(t)\sim \tfrac12 e^{-2mt}\) and \(\chi^2(t)\sim e^{-2mt}\), verifying the factor of two in the criterion.
