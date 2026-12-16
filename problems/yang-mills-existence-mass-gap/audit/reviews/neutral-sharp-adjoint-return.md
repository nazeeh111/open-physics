# Patch comparison and uniform lower exponent with adjoints

I verified Stack+ packet f5e62ca815e2380280888168aa980464fbc3d81119b82f5ea0f5d5d480856668 and work/wilson-resume/neutral-sharp.md SHA-256 3f080aaaf5d1ff38f1f6226b55afbe5374ca82ad69b97fcb93ed603d936f481c. Section 1 passes. The first part below removes the polynomial lower bound on $H$, in the form needed for the exponent of the spectral comparison. The second part records the repeated-mark and center contraction arguments. The last part explains the use of the compact comparison at time one. The scalar operator and auxiliary adjoint variables used here are those of neutral-volume.md at fixed gauge group, short period $R$ and dimension. All time labels are Hamiltonian times.

## Sharper good-patch event

The energy estimates with the fractional link kinetic in neutral-lower-adjoint-return.md imply, for a normalized eigenfunction $f$ at excess $\lambda\le J^{-4}H^{-2}$, the sitewise form bound
$H_{\rm op}-E_0\ge c J^{-1/4}|u_v|-C$. Testing with
$g_L f$, $g_L=\min(\langle u_v\rangle^{j/2},L)$,
gives moments $O(J^{(j+1)/4})$ through order six. The derivative square is bounded by $C_j\langle u_v\rangle^{\max(j-2,0)}$, so this follows by induction and monotone convergence. In particular
\[
      \||u|^2 f\|_2\le C M\sqrt J,\qquad
      \||u|^3 f\|_2\le C M^{3/2}J^{3/4}.
\]
These are moments under $|f|^2$, with all vertices included.

Let $s=J^{-1/2}$ and $\tau=\sqrt s$. By free heat domination and Cauchy,
$|f|^2\le e^{2s(E_0+\lambda)}P_s^{\rm free}|f|^2$. Integrating out the adjoints, the compact marginal is therefore bounded by $e^{CM}$ times a mixture of independent group heat transitions at time $s$ from arbitrary initial links. This comparison is stronger at the scale $\tau$ than an unconditioned Haar density bound. The single-link heat transition has density $\le C\tau^{-\dim G}$ uniformly by the local integrated Harnack argument of the packet. Its probability of traveling farther than $B\tau$ is at most $C/B^2$: the expected squared chord is $O(s)$ by applying the bounded group generator to that smooth function, and intrinsic distance is comparable with chord. These estimates hold for the fixed product of links in a patch.

For the three-by-two patch let $\ell(U)$ be the least eigenvalue of its adjoint form. If $\ell(U)\le b^2$, a unit field of energy at most $b^2$ is parallel to error $O(b)$ on every link of the patch. Fix a spanning tree and gauge its links to identity. A root value of norm at least a fixed positive constant then commutes to error $O(b)$ with the remaining two holonomies, since some site has norm at least $1/\sqrt6$. Regard this root value as a traceless Hermitian unit vector after rescaling and multiplication by $i$. Its ordered spectrum has an adjacent gap at least $c_q>0$, by bounded dimension and trace zero. Cut at that gap. Both holonomies have off-diagonal blocks of size $O(b)$ across the cut, by the commutator equation in the eigenbasis. Replacing each diagonal block by its unitary polar factor costs $O(b^2)$ by the squared off-diagonal bound and unitarity. Correcting the determinant by a scalar phase costs at most $O(b)$ more. Both new holonomies preserve the same nontrivial splitting, thus fix a common nonzero traceless Hermitian vector. Changing only the two corresponding links and undoing the tree gauge proves
\[
  \operatorname{dist}(U,\{\det L_{\rm patch}=0\})
                           \le C\sqrt{\ell(U)} .
\]
All constants are uniform. The determinant is real analytic and not identically zero by the diagonal regular and cyclic permutation example of the packet. When $R=1$ extra internal links can simply be omitted from the patch form. Only the two transverse directions and the stated links are used in this argument.

Here is a check of the proposed Taylor version of the small-set argument. Take finitely many analytic charts with strictly smaller compact subcharts covering the group product. For the determinant function on those compact pieces, the Euclidean Taylor coefficients through some fixed finite order $K$ have vector norm bounded below, since vanishing of every jet at a point of a connected analytic manifold would force identical vanishing. The uniform version follows by a finite subcover. For an arbitrary sequence of centers $a_n$ in one compact subchart and scales $\tau_n\downarrow0$, write the degree-$K$ Taylor polynomial of $z\mapsto F(a_n+\tau_n z)$, dividing by its coefficient norm which is at least $c\tau_n^K$. On a fixed rescaled ball the normalized remainder is $O_B(\tau_n)$. A subsequence of the coefficient vectors converges to a unit vector, hence to a nonzero polynomial. Any sequence of shrinking neighborhoods of the rescaled zero sets then has volume tending to zero on this ball. Indeed uniform convergence on a slightly larger ball and uniform continuity of the limiting polynomial imply that these neighborhoods lie in sublevel sets of the limiting polynomial at heights tending to zero. Its zero set is null by the one-variable polynomial argument and Fubini. If a sequence of scales has a positive limit, the same conclusion follows directly from the null measure of the compact analytic zero set and absolute continuity. Uniform comparison of chart and intrinsic distances on the smaller compact sets makes the argument independent of chart choice. This proves that for each $\xi>0$, choosing $B$ first large and then $a>0$ small,
\[
      \sup_{\text{initial patch links}}
         \Pr_{\rm free,\ s}\{\ell(U)<a\,J^{-1/2}\}
                                        \le \xi .
\]
The volume power $\tau^{\#\mathrm{links}\cdot\dim G}$ canceled the heat density in this estimate. The finite-patch determinant argument accounts for all possible singular holonomies, including tuples near the identity.

There are at least $c M$ disjoint patches, with constants depending on the fixed short period and the dimension. Conditional on any initial link array their transitions are independent. A binomial estimate with $\xi$ sufficiently small beats the multiplier $e^{CM}$ of the compact marginal. Consequently at least a fixed proportion $\theta$ of vertices belong to patches with eigenvalue at least $a J^{-1/2}$, except on an event of probability $\le e^{-M}$. If needed one may choose this last bound to be $e^{-C_1 M}$ with a prescribed fixed $C_1$. For a moment bound of order $M+J^{1/4}$ uniformly in even very small $H$, a fixed exceptional probability will require a refinement in the endpoint argument below.

## The harmonic comparison

Take $T=C_0(H+J^{1/4})$. The weighted path law between $|f|$ endpoints has normalization $Z\in[e^{-T\lambda},1]$ by positivity and contractivity. For $t\le T$, the inequality
$\|T_t|f|-|f|\|_2^2\le2(1-e^{-t\lambda})$
bounds the marginal deviations, using Cauchy and the product of the two time factors. It also shows that the endpoint second moment in this path law differs from the original value by $O(M\sqrt J\sqrt{T\lambda})$. At the midpoint the pointwise inequality $T_{T/2}|f|\ge e^{-T\lambda/2}|f|$ gives the corresponding lower bound directly. On an event of probability $p$ the expectation of either squared endpoint norm is at most $C M \sqrt J\,p^{1/3}$ by the displayed sixth moment and Cauchy in the endpoints.

Given the compact path and endpoint adjoints, the bounded continuous adjoint quadratic tilt of the Euclidean bridge has mean $h$ solving $h''=L(t)h$ and covariance the zero-Dirichlet inverse of $-\partial_t^2+L(t)$. One can obtain this by first projecting the bridge fluctuations onto finitely many sine modes with variances from the Dirichlet inverse. The limit in $L^2([0,T])$ permits passing the bounded positive quadratic tilt by dominated convergence, and the variational equations converge by coercivity of the Dirichlet form. The pointwise mean and covariance also follow by convergence in mean square of the bridge series at a fixed time, or by the continuous Green kernel. In Duhamel's expansion the adjacency part consists of isometric transports between neighboring sites and both orientations of every link, including both terms at a loop. Taking operator norms term by term gives domination by the free scalar heat kernel. At the midpoint the covariance trace is at most $C(M+T)$ by the zero mode of the temporal Dirichlet inverse and the bound $\sum_{\lambda_j>0}\lambda_j^{-1/2}\le C M$ on the $d$-dimensional torus times the fixed circle for $d\ge2$.

For a site let $r_v(t)=(|h_v(t)|^2+\alpha^2)^{1/2}$. One has
$r_v''\ge\langle h_v,h_v''\rangle/r_v\ge(\Delta_{\rm free}r)_v$.
The last estimate on one neighbor uses $\langle h_v,U h_w\rangle+\alpha^2\le r_v r_w$. The maximum principle then gives the scalar harmonic upper comparison, passing $\alpha$ to zero. The zero mode interpolation and the exponentially small sum of the other hyperbolic multipliers on the central interval are uniform for $T\ge C_0 H$. Indeed each nonzero long frequency indexed by representatives $k$ contributes at most $Ce^{-c C_0|k|}$, and nonzero short frequencies are bounded away from zero at fixed $R$. Thus the norm-square at any site in the central strip is at most $(1+C\eta_0+C\epsilon)^2 B/N$ by scalar Cauchy, for $B$ the average of the two squared endpoint norms. The convex function $D=|h|^2$ is bounded by $2B$ and has interior slopes bounded by $C B/T$. If $D(T/2)\ge(1-\eta)B$ then at every good time in the central interval at least $\theta B/2$ lies in good patches, by choosing parameters in terms of $\theta$. Consequently $D''\ge c a J^{-1/2} B$ on those times. If they occupy half that interval, integration contradicts the slope estimate as soon as $C_0$ is sufficiently large, including when $H<J^{1/4}$. This proves $D(T/2)\le(1-\eta)B$ on the good time-fraction event.

For the polynomial range in the original packet, or simply for $H\ge c J^{1/8}$ in this strengthened patch argument, the exceptional probability at most $C(e^{-M}+\sqrt{T\lambda})$ costs $O(M)$ by the sixth-moment estimate. Also $T\le C M$, so the argument gives the stated improved second moment. For all $H$ it is enough for the final time-one comparison to have second moment $O(J^{1/4} M)$. The next refinement addresses the case when $e^{-M}$ by itself is too large as $J$ grows.


## A weighted repair for all transverse periods

The unweighted estimate $M\sqrt J\,e^{-M/3}$ is not uniform for fixed $H$ and large $J$. Use instead the direct **weighted** good-set estimate under $|f|^2$. Let $A=\int |u|^2|f|^2$ and write $\mathscr B$ for the compact bad event of the patch comparison. By the same pointwise free heat domination applied before integrating in $u$,
\[
       \int_{\mathscr B}|u|^2 |f|^2
                 \le e^{-C_1 M}(A+C M s).
\]
Indeed the free compact transition and free Euclidean transition are independent at every initial configuration. The latter raises the total squared norm in expectation by $O(Ms)$. Choose $C_1$ large first by fixing the per-patch failure threshold sufficiently small. The fraction $\theta$ and the geometric loss $\eta$ can be fixed independently of the actual eigenvalue threshold $a$, by increasing the time constant $C_0$ after $a$ has been fixed.

During the path law the third absolute moment of the full norm is uniformly at most $C M^{3/2}J^{3/4}$. At either endpoint this follows by the preliminary sixth moment and Cauchy as in the packet. At any internal time the conditional Gaussian has squared mean at most $2B$ and covariance trace at most $C(M+T)$ by the same Dirichlet estimate, valid away from or at the midpoint. Its third absolute moment is at most $C(B^{3/2}+(M+T)^{3/2})$. Since $T\le C M J^{1/4}$, the bound follows. The total variation distance of the time marginal from $|f|^2$ is $O(\sqrt{T\lambda})$. Hölder applied to the variation measure therefore gives, uniformly in the path time $t$,
\[
  \mathbb E_{\rm path}[1_{\mathscr B(U(t))}|u(t)|^2]
     \le e^{-C_1 M}(A+C M s)
                       +C M\sqrt J\,(T\lambda)^{1/6}
     \le e^{-C_1 M}A+C M
\]
using $T=C_0(H+J^{1/4})$, $\lambda\le J^{-4}H^{-2}$ and $H\ge4$. The powers through six in the packet suffice.

The conditional comparison of $D(t)$ with $B$ gives the deterministic inequality
\[
        D(T/2)\le(1-\eta)B+
           \frac{C\eta}{|I|}\int_I 1_{\mathscr B(U(t))}D(t)\,dt .
\]
Indeed if $D(T/2)>(1-\eta)B$, then $D(t)\ge B/2$ on the central interval, and at least half of that interval consists of bad times, since the converse was excluded by the curvature argument. Otherwise the first term already suffices. This version permits using the weighted marginal estimate directly. Take expectation and use $D(t)\le\mathbb E[|u(t)|^2\mid U(\cdot),u(0),u(T)]$ by conditional Jensen. The normalization and end moment bounds imply
\[
      e^{-T\lambda}A
       \le (1-\eta)A+C\eta e^{-C_1 M}A+C(M+T).
\]
Choose $C_1$ large and then $J$ large. This proves
\[
                      A\le C(M+J^{1/4})
\]
for all $H\ge4$. It gives the original $C M$ bound already at $H\gtrsim J^{1/(4d)}$. No selected angular sector was used.

## Repeated marks and the low-action compact path

For a fixed site let $A_x$ be its bad mark $a_x>\delta$ from the all-mark proof. In the finite Dirichlet truncation of the adjoint model, cyclic trace comparison on a time period $2k\Delta$ with $k$ marks at times $0,2\Delta,\ldots,2(k-1)\Delta$ gives
\[
   \operatorname{Tr}(1_{A_x} T_{2\Delta}1_{A_x})^k
       \le C_{\rm trace}(k)\exp(-c k J^{1/4}).
\]
Use the actual chessboard inequality before taking infinite time, with $k$ even so the temporal period satisfies the reflection requirements. At fixed regulators the unrestricted normalized trace has root limit one. The repeated all-mark numerator has the same norm bound by the fixed number of Hilbert–Schmidt outer factors, so the needed $C_{\rm trace}(k)$ has $k$th-root limsup at most one. Thus $\|1_{A_x}T_\Delta\|^2\le\exp(-c J^{1/4})$. For the full adjoint system pass by strong semigroup convergence on the increasing domains at fixed $J,H,R$ and ground normalization. This is a norm upper bound on all test vectors, not solely a statement about the equilibrium measure as the truncation grows. Consequently each low normalized eigenfunction has probability at most $C e^{-cJ^{1/4}}$ of that mark, since $\|1_{A_x} f\|\le e^{\Delta\lambda}\|1_{A_x}T_\Delta\|$. Alternatively establish the eigenfunction estimate on increasing domains and use compactness of the full system. The compact model has the same conclusion.

The Wilson action expectation in such a state is at most $C M/\sqrt J$. With probability at least $1-\xi$ for any fixed $\xi>0$, both the action and the number of bad center sites are at most $C_\xi M/\sqrt J$, by the two preceding bounds and Markov. These conditions define the same compact-good domain for the pure compact ground and the full low eigenvectors.

At a good compact endpoint choose a short axial gauge, with identity on all short links except the seam $P_x$. The gauge transformation itself can be reached by paths of uniformly bounded speed at each vertex. Off-seam mixed faces bound the sum of squared differences of all transverse links from a fixed transverse layer by $C_R V$, where $V$ is the unweighted initial action. Interpolating each to that layer through shortest geodesics keeps every plaquette within the sum of its link errors, so total squared defects remain $O_R(V)$. The resulting mixed action is the covariant gradient of $P$ using the transverse field.

For $\delta$ sufficiently small, the good $P_x$ belong to disjoint chart balls about central roots of unity. Shrink each $P_x$ along its radial chart line to that center. This deformation is conjugation equivariant and uniformly Lipschitz inside each ball. On a bond with both ends in the same chart the mixed defect therefore stays within a bounded multiple of its old size. A good-good bond with different labels had initial defect bounded below since central balls are separated under any conjugation. Their number is at most $C_R V$. The remaining bonds touch bad sites, at most $C M/\sqrt J$ of them. Use arbitrary bounded-speed shortest paths from those $P_x$ to the identity. Thus the entire deformation costs $O(M/\sqrt J)$ in action, and the final center labels have at most $O(M/\sqrt J)$ interfaces.

The transverse field can now be contracted independently. For $d=2,3$ use the flat comparison of work/infrared-resume/flat-plan.md, or the earlier fourth theorem if $H^{-4}\le J^{-1/2}$. Every gauge and every transverse displacement can be applied identically on the short layers. A locally central short seam costs zero across equal labels and boundedly across the fixed interfaces regardless of that transverse field. Once the transverse links are identity, join each central label to identity through a single predetermined path for that label at all its sites. Again only the interfaces contribute. This gives a piecewise smooth path with speed bounded on each link and total compact action at most $C M/\sqrt J$ uniformly. Joining two endpoints through the identity doubles the path constants only.

At total time $b=J^{-1/4}$ divide this interpolation into $n\asymp J^{1/4}$ equal pieces of length $t=b/n\asymp J^{-1/2}$. The displacement per link is at most $C\sqrt t$. Require the intermediate positions to belong to balls of radius $\sqrt t$ about the prescribed path vertices. Between these balls the one-link heat density is at least $c t^{-\dim G/2}$ while staying within $C'\sqrt t$ of the initial position for a sufficiently large fixed $C'$. One elementary proof of the unrestricted lower uses log Harnack and the entropy of a heat row. Against Haar, the relative entropy of a time-$t/2$ row is at least $\log(c t^{-\dim G/2})-C$ by comparison with the normalized weight $\exp(-\operatorname{dist}^2/t)$ and the expected squared displacement bound. Log Harnack applied to this row yields the lower for the time-$t$ kernel at distance $O(\sqrt t)$. Subtract the density of paths leaving the larger ball by splitting at half time. An exit on either half costs at most $C t^{-\dim G/2}$ times the ordinary exit probability for that half by the global upper and path reversal, decreasing the radius for the reversed half by the known endpoint displacement. The exit probability is at most $C/(C')^2$ by applying the bounded generator to the squared chord stopped at exit. The Haar ball factors at intermediate times cancel all but one of the density powers per link. Every restricted compact path has action $O(M/\sqrt J)$ by its distance to the prescribed interpolation. The Feynman–Kac exponent and the total logarithmic cost of the heat events are each $O(M J^{1/4})$. The normalized compact kernel is therefore at least $\exp(-C M J^{1/4})$ on the compact-good set squared.

## Passing to time one and restoring the adjoints

Write $\Omega_c$ for this good set and $\psi_c$ for the normalized positive compact ground. Its supremum is bounded by $\exp(CM\log J)$ by free heat at $J^{-1/2}$ and the local heat upper. As $\int_{\Omega_c}\psi_c^2\ge3/4$,
\[
   \langle1_{\Omega_c},T^c_{1-2b}1_{\Omega_c}\rangle
       \ge \bigg|\int_{\Omega_c}\psi_c\bigg|^2
       \ge c\|\psi_c\|_\infty^{-2}.
\]
The first step is the spectral projection of a positive selfadjoint semigroup onto its ground. Two outer good-set kernels of length $b$ thus extend the same lower exponential order to time one on $\Omega_c\times\Omega_c$. The compact middle segment is fully unrestricted.

Use $\Omega=\Omega_c\cap\{|u|^2\le C_2(M+J^{1/4})\}$. By the moment estimate and choice of tolerances both $f$ and the full ground have mass at least $3/4$ there. The Euclidean time-one kernel and Jensen over Euclidean bridges cost at most $C(M+J^{1/4})$ in the logarithm, since the covariant interaction on every compact path is at most a fixed multiple of the total squared adjoint norm. The factor $\exp(E_0-E_c)$ is favorable. Thus the full normalized time-one kernel has the claimed lower on $\Omega\times\Omega$. Free heat at $J^{-1/2}$ bounds the full ground supremum by $\exp(C M\log J)$. The determinant identity on the restricted set gives the lower $\exp(-C J^{1/4}M)$, including all $H\ge4$ in the admissible choices for the contour argument. Eigenvalues above $J^{-4}H^{-2}$ already satisfy the resulting inequality. This final step needs the total moment $O(M+J^{1/4})$, rather than the stronger $O(M)$ that may fail for small transverse volumes.
