# Local neutral modes and unaveraged Wilson plaquettes

I verified Stack+ packet 05d36a850e150504d5be033637f33fd2d5a64c98b22ca814d2b4546b29161314 in the project root against work/channel14/local-neutral.md SHA-256 62661516fc7f44493b85e6878c79027dbaaea899516760da25313e4bb96151dc. The bond reflection, Gaussian domination and neutral variational argument pass. The proposed model also admits a stronger version with the actual Wilson connection on every plaquette and a pure Wilson specialization to a single-site compact direction. I give that extension below.

## Original deformation

For \(V_0\) the identity with separate site and difference terms follows by expanding the square and using degree \(2d\). Use \(H\ge4\) even to avoid a positive-bond multiplicity convention at \(H=2\). The trial product near the positive center pays \(O_\epsilon(M)\) in the kinetic and scalar terms, by fixed support width, fixed Gaussian scalar energy and bounded degree. The lower bound \(Jd\sum(1-|\phi_x|^2)\le V_0\) gives the stated on-site moment at sufficiently large fixed \(J\).

At first keep the Dirichlet cutoffs on the scalar coordinates. At a fixed inverse temperature and time mesh the cyclic heat measures for the site variables, including the self-loop and scalar paths, are positive and identical on both sides of each reflection. A connecting field along a crossing bond has weight
\[
     W(T)=\prod_i k_\Delta(T_i^{-1}T_{i+1})
\]
on \(G^n\). Each heat character of \(T_i^{-1}T_{i+1}\) is a diagonal coefficient for the product representation on endomorphisms with vector the identity, by the Hilbert–Schmidt pairing. The heat expansion has nonnegative coefficients, with uniform absolute convergence at each positive time. Constant factors at \(n=1\) are harmless. Hence \(W\) is positive definite. For every orthogonal or unitary representation \(R\) of this product group, \(\int W(T)R(T)\,dT\) is positive semidefinite. Indeed for a diagonal coefficient one contracts the orthogonal projection onto fixed vectors of the tensor representation with the vector specifying the coefficient. Sums, products and limits preserve the assertion. The exponential of the adjoint interaction across the bond expands in tensor powers of the same representation, giving the required positive semidefinite kernel between the two scalar histories. The factors from squared scalar lengths separate between the halves. The additional Gaussian difference factor in the shifted loop traces is positive semidefinite jointly in the histories and shifts. These facts justify Cauchy across both crossing seams.

With mean shift fixed to zero, the trace partition function is continuous and tends to zero as the norm of the shifts tends to infinity. Use boundedness of \(\phi\), connectivity at fixed \(H\), and \(|a-b|^2\ge|b|^2/2-|a|^2\) in the shift differences. A maximizer exists. Reflection through a nonconstant bond makes the seam shifts equal, and the sum of both reflected fields' counts of nonconstant bonds is strictly below twice the original count. Each reflected field must still maximize by the positive comparison. Recenter each by a constant without cost. This proves domination at zero shift. Mesh convergence at fixed Dirichlet radius and finite temperature follows directly by bounded continuous potential Riemann sums in the killed heat loop integral. The zero-temperature limit is next and the Dirichlet domains exhaust the form domain at fixed finite graph. No volume limit is required.

For a normalized real Laplacian eigenfunction \(f\) of positive eigenvalue \(\lambda\) the deformed potential is \(V_0-t J\lambda A+t^2J\lambda/2\), with \(A=\sum f_x\phi_x^{(i)}\). In the second variation at the simple ground, the source term subtracts \(2J^2\lambda^2\) times the reduced resolvent expectation. Thus domination gives the upper bound \(1/(2J\lambda)\). The dual positive moment is \(\frac12\int|\nabla A|^2\psi^2\le C\) by the exact scalar ground identity. Spectral Cauchy gives the required \(C/\sqrt{J\lambda}\) bound. The Fourier sum of the reciprocal square roots is \(O_d(M)\) for \(d\ge2\), by counting lattice shells. This proves the macroscopic second moment for the average when \(J\) is sufficiently large. A central twist by fixed \(k\in(2\pi/q)\mathbb Z^d\) is a sitewise central translation of the self-loops. It leaves the scalar covariant gradients unchanged and sends the test into the desired spatial sector. It is a different translation-invariant potential at nonzero \(k\). For the untwisted Hamiltonian the resulting slow mode has zero spatial momentum and nontrivial global center character.

## Unaveraged Wilson interactions

Write \(T_{xy}\) for the actual connecting link, \(U_x\) for the self-loop, \(s(U)=\operatorname{Tr}(U)/q\) and \(w(U)=1-\Re s(U)\). The interaction \(1-\Re(\overline{\phi_x}\phi_y)\) equals
\[
      \int_G w(U_x^\dagger t U_y t^{-1})\,dt
\]
by Schur averaging for the defining representation of \(\mathrm{SU}(q)\). In general this average of the potential is different from integrating a Boltzmann factor. Instead one can replace the interaction directly by \(w(U_x^\dagger T_{xy}U_y T_{xy}^{-1})\). One may include the ordinary transverse plaquettes of the \(T\) fields as well, with nonnegative couplings constant in space for each orientation. The on-site estimate then has a different proof.

For the reflection argument write \(U_x=\phi_x I+U_x^0\) with traceless \(U_x^0\) and use the real normalized matrix inner product. The new potential per bond is
\[
  1-\Re(\overline{\phi_x}\phi_y)
        -\big(U_x^0,T_{xy}U_y^0 T_{xy}^{-1}\big).
\]
Deform just the scalar channel by the same \(h\) as above. The traceless term is an inner product across the reflection with an orthogonal action of the crossing field on the right input. For an ordinary transverse plaquette crossing a seam, orient all seam links from the first half to the second, using inversion when needed. Its normalized real trace is
\[
               (A_{\rm left},T_a A_{\rm right} T_b^{-1}),
\]
where \(A_{\rm left},A_{\rm right}\) are the parallel tangent links and \(T_a,T_b\) the two seam links. Regard the full list of crossing fields over all times in both seams as one compact product group. Each term is the inner product between the same coordinate lists on both sides with a real orthogonal representation of this group on the second argument. The direct sum over the traceless, ordinary plaquette and scalar-adjoint channels, with the nonnegative coupling coefficients absorbed by square roots, has the same property. The density on the crossing fields is the product of the positive definite heat weights already checked. Thus tensor expansion again gives a positive semidefinite crossing kernel for the undeformed nonscalar channels. The scalar Gaussian kernel and the separate terms give exactly the previous domination argument.

For the on-site moment work at zero shift and condition at the time mesh on **all** connecting fields and scalar histories. The remaining integrand as a function of the self-loop variables on \(G^{M n}\) is positive definite. Indeed
\[
   \Re\operatorname{Tr}(U_x^\dagger T U_y T^{-1})
                  =\Re\operatorname{Tr}(T^\dagger U_x T U_y^{-1})
\]
is the diagonal coefficient of the orthogonal representation \(A\mapsto U_x A U_y^{-1}\) on real matrix space with vector \(T\). The self-loop scalar term uses the diagonal coefficient \(\langle u,\operatorname{Ad}(U_x)u\rangle\). The kinetic heat factors on self-loop paths are positive definite as above. Products and exponentials with nonnegative coefficients preserve this. The character \(\chi_{\rm ad}(U_x)=|\operatorname{Tr}(U_x)|^2-1\) is positive definite on the product, since the endomorphism representation splits into the constants and the traceless representation. Haar integration of the product of the integrand and this character is nonnegative, by the same tensor projection argument. Therefore
\[
                  \langle|\phi_x|^2\rangle\ge q^{-2}.
\]
The ratio persists through the fixed-radius heat and ground limits. For removing the radius one may extend the normalized Dirichlet ground vectors by zero and use compactness of the unrestricted scalar form and simplicity of its ground. Their Rayleigh quotients converge to the scalar ground energy by exhaustion, giving convergence of expectations of bounded multiplication operators. Equivalently take the unrestricted heat limit with a bounded insertion after proving trace domination. The lower on-site constant depends only on the group. The same Fourier estimate now gives \(\langle|m|^2\rangle\ge (2q^2)^{-1}\) for large fixed \(J\). No added pinning is required.

The outcome is still a Hamiltonian on a graph with adjoint scalar variables and a collapsed periodic direction. Under a nontrivial twist only the mixed Wilson plaquette factors acquire a fixed central multiplier. The original untwisted model has the neutral gap obstruction in the zero spatial sector.

## Discrete-time pure Wilson variant

The same algebra works without the adjoint scalar, directly for the ordinary isotropic periodic Wilson action on \((\mathbb Z/H\mathbb Z)^d\times(\mathbb Z/T\mathbb Z)\times(\mathbb Z/1\mathbb Z)\), \(d\ge2\), even \(H,T\ge4\). The last direction is a single-site circle, with plaquettes interpreted by the literal Wilson words on that graph. For \(d=2\) there are four axes. Apply reflection in any of the \(d+1\) long directions, grouping all crossing links at the two seams. Their weight before coupling the two halves is just Haar. The preceding ordinary and mixed plaquette argument applies with \(W=1\). The on-site estimate follows conditionally on all non-loop links by the same positive definite function test. The static shift is now an arbitrary field on the full \((d+1)\)-dimensional long torus. Differentiating the partition-function comparison twice gives
\[
   \mathbb E|\widehat\phi(k,\omega)|^2
       \le \frac{C}{\beta(\lambda(k)+\lambda(\omega))}
                 \quad\text{for }(k,\omega)\ne(0,0),
\]
using the unitary discrete Fourier transform, \(\lambda(k)=4\sum_i\sin^2(k_i/2)\), and similarly for \(\lambda(\omega)\). This follows first for a real orthonormal basis and each real component, then for complex modes by summing the two bounds.

Put \(M=H^d\), \(m_t=M^{-1}\sum_x\phi_{x,t}\). By time invariance and Parseval,
\[
 \mathbb E|m_0|^2\ge q^{-2}
       -\frac{C}{\beta MT}\sum_{k\ne0,\omega}
                                  \frac1{\lambda(k)+\lambda(\omega)} .
\]
At fixed \(H\), let \(T\to\infty\) along even lengths. The time average in this bound tends to the corresponding frequency integral, at most \(C/\sqrt{\lambda(k)}\) for nonzero \(k\). Its spatial average is bounded uniformly in \(H\) since \(d\ge2\). In addition
\[
    \mathbb E|m_1-m_0|^2
       =\frac1{MT}\sum_{\omega\ne0}\lambda(\omega)
                       \mathbb E|\widehat\phi(0,\omega)|^2
       \le \frac C{\beta M}.
\]
The time transfer is the ordinary positive compact projected Wilson transfer including the short-direction links. At fixed \(H,\beta\) its Perron vector is simple and gauge and center invariant. Thus in the temporal ground limit the centered test \(m\psi\) has squared norm at least \(1/(2q^2)\) for sufficiently large \(\beta\), and its normalized one-step Rayleigh quotient is at least \(1-C_q/(\beta M)\). Its nontrivial center character ensures orthogonality. Consequently an actual transfer energy is at most \(C_q'/(\beta M)\) in step units. At any fixed nonzero rational spatial twist allowed by the center the analogous statement holds for the conjugated plaquette action, with the spatial character determined by that twist.

The order of these limits is essential. This last estimate uses one periodic direction of exactly one lattice step, an unbounded time limit at each finite spatial regulator, and a test supported on an entire spatial section. When the spacing is sent to zero this short direction collapses. It is not a four-dimensional Euclidean large-volume limit, and the resulting level may disappear under selection of a single center phase.

## Checks

The control work/trace-resume/local_neutral_hodge_check.py SHA-256 34f5c9de585f5636758cb4df1ffa4392a7c6cc7497cd73117dd83374b2ad3be9 uses quaternion matrices and exact rational elimination on two crossing kernels. It checks ten conditional character sums and rejects all ten artificial sign-changing channel modifications. These tests concern the positive definite factorization, without claims about spontaneous symmetry breaking inferred from a finite sample.
