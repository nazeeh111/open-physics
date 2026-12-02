# Slow local sampling and a positive physical circle gap for SO(3)

Consider the two-dimensional heat-kernel lattice gauge theory for the compact simple group \(SO(3)\), with periodic boundary conditions in both directions. At fixed positive physical area, the spectral gap of random single-link heat-bath dynamics is at most \(C e^{-c/t}\), where \(t\) is the heat-kernel time per elementary face. On the physical spatial circle of circumference \(R\), the vacuum transfer Hamiltonian of this theory has gap \(g^2R C_{\min}/2>0\). The first conclusion concerns the full finite Euclidean torus measure summing the two flux sectors. The second concerns propagation in physical Euclidean time. This example tests the necessity of a polynomial relaxation estimate on the full field-sampling space.

## Lift the measure and identify its two flux weights

Let \(H=SU(2)\), \(G=SO(3)=H/\{\pm I\}\), and choose the quotient of a bi-invariant metric. Use Haar probability on each group. The heat kernel \(k_t\) on \(H\) has generator \(\Delta/2\). Take a rectangular periodic two-dimensional lattice with side lengths at least three, \(V\) faces, and \(Vt=A>0\) fixed. The physical convention is \(t=g^2 a_s a_t\) for spatial and temporal spacings \(a_s,a_t\). Then \(A=g^2\) times the physical area.

The heat kernel on \(G\) at the image of \(u\in H\) is \((k_t(u)+k_t(-u))/2\), obtained by pushing the heat probability to the quotient. Lift each link to \(H\). With product Haar on lifted links, introduce one sign \(s_p\in\{\pm1\}\) per face. Give each sign assignment and lifted configuration density proportional to
\[
2^{-V}\prod_p k_t(s_p U_p).
\]
Here \(U_p\) is the coherently oriented product of lifted links. Summing over signs and projecting the links gives exactly the \(G\)-valued Gibbs measure. Changing the lift of a link reverses the two adjacent face signs if the signed lifted face values are to stay fixed. The product \(z=\prod_p s_p\) is unchanged. Flipping links along paths in the connected dual graph moves any two minus signs together and removes them. Thus every sign assignment with the same \(z\) has the same integrated weight. There are \(2^{V-1}\) assignments per sector. This is the two-sheeted-cover case of the decomposition by principal-bundle class. [Lévy, Discrete and continuous Yang–Mills measure for non-trivial bundles over compact surfaces](https://arxiv.org/abs/math-ph/0501014)

More explicitly, up to the common sign-counting factor, the partition function in sector \(z\) is
\[
Z_z(A)=\int_{H^2} k_A(z[u,v])\,du\,dv,\qquad [u,v]=uvu^{-1}v^{-1}.
\]
One direct sewing proof fixes a primal spanning tree by Haar translations and joins faces along a dual spanning tree disjoint from the primal tree. Such a dual tree exists: the complement of the primal tree is connected in the dual, since a separating dual cut would give a nonempty primal cycle in the tree (equivalently the mod-two boundary of one side of that cut is a union of cycles). Integrating a separating edge shared by two current faces convolves their central weights: the edge occurs once on each boundary with opposite orientations, so cyclic invariance and a Haar translation give convolution evaluated on the joined boundary. The central signs multiply. After joining the faces and fixing the tree, two handle links remain, and the oriented boundary word is the torus commutator, up to cyclic order, exchanging or reversing generators and orientation. The heat weights are central and inversion invariant. Their convolution is \(k_{Vt}\). This argument is the heat-kernel sewing law on a surface. [Lévy, Yang–Mills measure on compact surfaces](https://arxiv.org/abs/math/0101239)

The positive continuous density \(k_A\) has positive minimum on \(H\). Both probabilities \(Z_z(A)/(Z_+(A)+Z_-(A))\) are strictly positive and depend only on \(A\).

## A geometric sign on the observed links

Write \(D=d_H(I,-I)>0\). Fix \(0<r<D/4\). The two balls of radius \(r\) about \(I\) and \(-I\) are disjoint. At each face choose \(\epsilon_p=\pm1\) so \(\epsilon_p U_p\) is the lift closest to \(I\). Away from ties the product \(F=\prod_p\epsilon_p\) is independent of every lift choice: each edge-lift reversal multiplies exactly two factors by \(-1\). It is also invariant under vertex gauge transformations, because the distance to either central element is conjugation invariant. Ties have measure zero since a face product has a density with respect to Haar and the tie set in \(SU(2)\) is the equatorial two-sphere. Set \(F=0\) on ties.

At fixed \(A\), for either sector and any one face,
\[
\Pr\{d_H(s_pU_p,I)\ge r\mid z\}\le C_{A,r}e^{-c_r/t}\quad(0<t\le A/2,\ t\text{ sufficiently small}).
\]
To see this, replace one face kernel by the central weight \(h_t(w)=k_t(w)\mathbf1_{\{d_H(w,I)\ge r\}}\). The sewing argument remains valid for this insertion, since \(s_p U_p\) is the signed face argument. Its numerator is \(\int(h_t*k_{A-t})(z[u,v])\,du\,dv\), which is at most \(\|k_{A-t}\|_\infty\int h_t\). The denominator is at least \(\min k_A>0\), and \(\sup_{t\le A/2}\|k_{A-t}\|_\infty\le\|k_{A/2}\|_\infty\).

For the remaining small-time tail, identify \(SU(2)\) with the unit three-sphere; its bi-invariant metric differs from the round metric by a constant factor. Brownian motion started at \(I\) has density \(k_t\). Each ambient coordinate of this motion is its initial coordinate plus a martingale of quadratic variation at most \(Ct\) and drift of absolute value at most \(Ct\), by the compact bounds on the coordinate gradient and Laplacian. The exponential martingale inequality bounds the probability of a displacement exceeding any fixed positive number in that coordinate by \(2e^{-c/t}\) for small \(t\). Leaving the metric ball **at time \(t\)** requires a fixed-size displacement in at least one of four coordinates. This proves the asserted tail.

Whenever all signed lifted faces are within \(r\) of \(I\), all nearest-center signs equal their latent signs. Thus \(\Pr(F\ne z)\le V C_{A,r}e^{-c_r/t}\to0\), since \(V=A/t\). It follows that \(\operatorname{Var}(F)\) tends to the strictly positive variance of \(z\). A physical face outside the quotient \(r\)-ball around the identity is also a bad signed lifted face for either sign. Its equilibrium probability obeys the same one-face bound.

## Single-link bottleneck

Suppose only one \(G\)-link changes, with both its adjacent face holonomies in the quotient identity \(r\)-ball before and after the change. In either face the distance between the old and new holonomies equals the distance between the old and new links: the other transports are fixed and translations and inversion preserve distance. The link displacement in \(G\) is therefore at most \(2r\). Lift the new link to have \(H\)-distance at most \(2r\) from the old lift, and keep every other lift fixed. Each adjacent lifted face moves by at most \(2r\). Two points in different central \(r\)-balls are separated by at least \(D-2r>2r\), so neither face can switch its nearest-center sign. This proves \(F\) is preserved in this update.

Under equilibrium a heat-bath resampling of any predetermined link preserves the measure. A change of \(F\) requires one of the two adjacent faces to be bad before or after resampling, up to null ties. Hence \(\Pr(F'\ne F)\le4 C_{A,r}e^{-c_r/t}\) uniformly over the link. This bound also holds for a configuration-independent random choice of one link. Its reversible heat-bath kernel \(P\) therefore satisfies, on centered functions,
\[
\operatorname{gap}(P)
\le \frac{\mathbb E[(F'-F)^2]}{2\operatorname{Var}(F)}
\le C'_A e^{-c_r/t}.
\]
A deterministic sweep updates \(2V\) links on this torus. At stationarity the union bound over its successive updates gives \(\Pr(F_{\rm end}\ne F_{\rm start})\le C_A V e^{-c_r/t}\). For the possibly nonreversible sweep \(K\), testing the centered normalized \(F\) gives \(\|K\|_0\ge1-C'_A V e^{-c_r/t}\) and hence \(1-\|K^*K\|_0\le 2C'_A V e^{-c_r/t}\). The variational witness is a gauge-invariant function of the full spacetime configuration.

## Physical circle transfer

On the cylinder in temporal gauge a spatial slice reduces to the conjugacy class of its full circle holonomy. If the circle has \(n_s\) links, the temporal increments along the slice have the central \(G\)-heat law at time \(t\). Composing them gives convolution by the \(G\)-heat law at time \(n_s t\) on class functions. Its eigenfunctions are the irreducible characters of \(SO(3)\), indexed by **integer** spin \(j\ge0\), and the eigenvalues are \(\exp(-n_s t C_j/2)\) with \(C_j\) the Casimir eigenvalue for the chosen metric. The \(j=0\) character yields the vacuum. Since \(n_s a_s=R\),
\[
-a_t^{-1}\log\!\left(e^{-n_s t C_{\min}/2}\right)=g^2 R C_{\min}/2,
\qquad C_{\min}=\min_{j\ge1}C_j>0 .
\]
The torus sum here has equal prior weight for the two signs and no discrete theta insertion. The full \(SO(3)\) transfer is the corresponding circle theory. This comparison establishes a mismatch between local sampling of global flux and physical-time propagation in an exactly solvable two-dimensional model. For the four-dimensional Wilson problem, the outstanding issue is a comparison on the relevant physical observables that stays uniform under removal of the cutoffs.
