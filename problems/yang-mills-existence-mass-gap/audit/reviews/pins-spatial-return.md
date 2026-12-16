# Sparse pins and the comparison of Dirichlet determinants

I verified root Stack+ packet d1ba36c5f9c6cd164d1578d9496085905d6e7a2220f821c765dbdbb33f32b946 against work/channel14/cold-pins.md SHA-256 715b04d3e99549dc7fd3f721b7fbb15b4f39b121cdedac03c3aca9db4014b9be. The new Neumann and pin estimates pass. The extra powers $\beta^{-4/5}+\beta^{-3/5}/R$ in the raw lower bound can also be removed by the dyadic walk estimate below, leaving the displayed finite-H losses. This uses the idea of the Hodge specialist's conditioned dyadic sorting in short-hodge-return.md.

## Massive regularization

Let $\mu=\beta^{-1}$ and use the flat lazy walk with killing on leaving the time interval. It is dominated by the unrestricted walk on the two H circles, one R circle and one infinite line. At step j the return probability is bounded by
\[
      C (j^{-1}+H^{-2})(j^{-1/2}+R^{-1})j^{-1/2}.
\]
Indeed the lazy matrix is $I-L/16$, and its nonnegative Fourier symbol to the j-th power is bounded by the exponential with mass a constant times j times the scalar Laplacian symbol. The coordinate sums multiply. Positive path weights with orthogonal transports give the same upper bound on the norm of every covariant diagonal block, also after adding pins. Expanding the resolvent with factor $(16/(16+u))^j$ gives the stated $C(1+H^{-2}\log(2/u)+(R H^2\sqrt u)^{-1})$ after summing. At $u=\mu$ this is bounded uniformly since $H\ge\beta^{1/4}$. Its integral over $(0,\mu)$ is $O(\mu)$ under the same condition. Thus the log determinant change of the positive Dirichlet blocks is $O(V/\beta)$. All integrals and traces are for fixed finite intervals. The scalar finite-end discrepancy $O(N\log n)$ fits since $\log n\le\log\beta+n/\beta$.

## The Neumann inverse in a pin cell

Set $\chi=\varepsilon\beta/\log\beta$ and $B(t)=t\min(t,H)^2\min(t,R)$. For the maximal integer $\ell$ with $B(\ell)\le\chi$, the ratios $B(t+1)/B(t)\le16$ give $B(\ell)\ge\chi/16$. Since $B(t)\le t^4$, $\ell\ge c\chi^{1/4}$. If $\ell\ge\beta^{1/4}$ then $B(\ell)\ge\ell\sqrt\beta$, giving $\ell\le C\sqrt\beta/\log\beta$. The same latter inequality holds for smaller $\ell$ by increasing the absolute large-coupling cutoff. Consequently when $n>c_0/\eta$ the ratio $\ell/n=o(1)$, where $\eta=C_0\sqrt{\log\beta/\beta}$. One can partition every direction into intervals whose lengths are between the stated size and twice that size, permitting one interval when the size is the whole period. Use $n-1$ interior time layers. Cardinality of every cell is between $c\chi$ and $C\chi$, uniformly including $R=1$.

For a discrete path of length m vertices with exterior edges omitted, the scalar free-end eigenvalues are $4\sin^2(\pi k/(2m))$, $0\le k<m$, and the eigenvectors are the constant and the normalized functions $\cos(\pi k(j+1/2)/m)$, $0\le j<m$. Their squared entries are at most $2/m$. This includes $m=1$ with only the constant. The tensor product and the lazy factor therefore give the per-site return bound
\[
 C(j^{-1/2}+\ell^{-1})
   (j^{-1/2}+\min(H,\ell)^{-1})^2
   (j^{-1/2}+\min(R,\ell)^{-1}).
\]
For $1\le j\le\ell^2$ its sum is at most
\[
              C(1+H^{-2}\log(2\ell)+\ell/(R H^2))\le C .
\]
All nonconstant modes have gap at least $c/\ell^2$. Their nonnegative lazy eigenvalues permit bounding the remaining mean-zero diagonal sum by $C\ell^2$ times the step-$\ell^2$ diagonal bound. This is at most
$C(\ell^{-2}+1/(\ell R)+H^{-2}+\ell/(R H^2))\le C$.
After division by 16 this proves the mean-zero inverse diagonal bound.

For a scalar field f, evaluate its mean-zero part at x by inverse Cauchy in this spectral expansion, then do the same at the pin p. The two diagonal bounds imply $|f(x)-f(p)|^2\le C\sum |df|^2$. For a covariant field $\theta$ vanishing at p use $f=|\theta|$, whose absolute edge derivatives are bounded by the covariant differences. Sum over all vertices of each cell and use the cardinality upper bound. Dropping wrapping edges only lowered the comparison energy. Thus $\|\theta\|_2^2\le C\chi\|d\theta\|_2^2$. The pin count is at most $C V/\chi$, and $p\log\beta\le C V\log^2\beta/\beta$.

In the short-time regime the endpoint Dirichlet inequality alone gives $\|\theta\|_2\le C n\|d\theta\|_2$ by vertical paths and Cauchy. Hence both regimes give $\eta\|L^{-1/2}\|\le C\max(C_0\sqrt\varepsilon,c_0)$, small by choosing first $C_0$, then $\varepsilon,c_0$. Along pinned paths $\ell\eta=o(1)$ controls actual gauge distances to the identity. With only the endpoints use $n\eta\le c_0$. This verifies the smallness needed for the orbit injection, in addition to the differential bound. The estimate $\mu\|L^{-1}\|\le C$ allows removal of the artificial mass in the pinned inverse trace by eigenvalue comparison with $(L+\mu)^{-1}$. Thus all the costs in the proof plan fit the claimed order.

## Stronger winding cutoff

Take
\[
        J=\min(H^2,\lceil\beta\rceil),\qquad
        p_j=j^{-2}(1+\sqrt j/R)\quad(1\le j\le J).
\]
At these lengths the unrestricted lifted lazy walk has return probability at most $C p_j$ on the torus with time on the infinite line. Moreover, if a contiguous subword has length $l\le j/2$, then conditional on that subword the complementary steps have probability at most $C p_j$ to achieve a return. Their total displacement is independent of the subword and has the same law as a walk of $j-l$ steps, and every transition probability on this product graph is bounded by the diagonal heat estimate by symmetry and positivity or by absolute Fourier inversion. We need no lower bound on a conditional probability for a specified winding. The time restriction may be dropped for this upper estimate on probabilities.

Recursively subdivide the j-step word into two consecutive children differing by at most one in length, then sort and cancel at each merge. Immediate pauses can be dropped. Each reduced child is the ordered coordinate displacement. Its length equals the $\ell^1$ norm of its lifted displacement. To merge two children, commute distinct directions and cancel adjacent inverse pairs. This requires at most the product of the two reduced lengths in interchanges, and maintains the order of temporal steps up to cancellations, even when the two children have opposite time displacements. In particular every elementary interchange takes place in the allowed time strip for an admitted start. The fourth moment of the length of a reduced child of duration l is at most $C l^2$ by bounded, centered independent increments. For $l\le\lceil j/2\rceil$ the complementary transition estimate applies with the same constant adjustment since $j-l\ge j/3$ for $j\ge2$. Thus its return-weighted fourth moment is at most $C p_j l^2$. Cauchy shows that the return-weighted second norm of the number of swaps at a node of duration t is at most $C\sqrt{p_j}\,t$. Minkowski across each depth followed by summation over depths gives
\[
       \mathbb E[\mathbf1_{\rm return}(\#\text{swaps})^2]
                       \le C p_j j^2\log^2(2j).
\]
For a fixed word and given interchange the affected face as the start varies is a translate of a fixed coordinate face. Summing the squared cost over admitted starts is at most $C\sum_p|I-B_p|^2$, with bounded orientation multiplicity. Thus the curvature coefficient in the log determinant comparison, including the factor $1/j$, is at most
\[
 C\sum_{j\le J} j p_j\log^2(2j)
     \le C\big(\log^3(2J)+\sqrt J\log^2(2J)/R\big)\le C\beta .
\]
This estimate uses no additional dependence on the number of admitted starts.

The scalar walk contribution of words with any nonzero H-winding at $j\le J$ is bounded by $C p_j\exp(-cH^2/j)$ by the lifted lazy walk Gaussian bound and summation over all winding numbers. Its log cost is $C V(H^{-4}+H^{-3}/R)$. One can obtain the Gaussian bound by splitting into two parts of comparable lengths, using the free infinite-lattice Fourier supremum $C j^{-2}$ on one and a deviation at least half the prescribed distance on the other. For pure short windings keep the earlier term $C R^{-3}\sum_{x,t}|I-\operatorname{Ad}(P_x(t))|^2$. The late tail contributes
\[
 C V\big(J^{-2}+J^{-3/2}/R
                   +H^{-2}J^{-1}+H^{-2}J^{-1/2}/R\big).
\]
If $J=H^2$ the last display is $O(V(H^{-4}+H^{-3}/R))$. Otherwise $H^2\ge J\ge\beta$ and it is $O(V/\beta)$. Thus the terms $\beta^{-4/5}$ and $\beta^{-3/5}/R$ can be removed from the proposed raw lower estimate while retaining the finite-H terms. At the identity background the covariant determinant comparison is exact before mass regularization and the claimed stronger pressure lower follows as written.

The exact control work/dynamics-resume/pins_spatial_check.py SHA-256 e5cbc74b86c38e848c2c1044b43d284f9d0bbcc7cfc7612b2cffa83f87823f1f checks 19,607 lazy words and 34,416 sorting swaps, including preservation of the allowable vertical range at every merge, and 195 anisotropic pin and diagonal profiles. The heat kernel estimates above are analytic.
