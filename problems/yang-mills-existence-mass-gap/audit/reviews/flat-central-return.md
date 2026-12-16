# Compact centralizers and terminal words

I verified Stack+ packet 85304dbbbb019bf8e4aa66d77178cffe7759348bd33f63d5a8c21020dc36fdfe against work/infrared-resume/flat-plan.md SHA-256 f73be82e3f3d529a76ce05bfc40482a6bf5d93f9bdf81cdb0629437fa8efb234. Sections 1 and 3 pass. I also checked the convolution and conditional-bit interfaces used by the terminal estimate.

## Lie algebra and group slices

Equip the compact Lie algebra with an invariant inner product. Removing the center leaves a compact centerless ideal. For a nonzero tuple in that ideal, homogeneity of the pairwise bracket and the desired distance permits normalization to the unit sphere. At a commuting unit tuple $a$, its common centralizer $\mathfrak h$ is a proper subalgebra, since equality would force all entries to be zero. The tangent space of the simultaneous orbit is made of tuples $([Y,a_i])_i$, all perpendicular to $\mathfrak h^d$. Near that orbit, choose a nearest point on the compact orbit and conjugate it back to a. The displacement then splits orthogonally as $z+w$ with $z\in\mathfrak h^d$ and w orthogonal both to $\mathfrak h^d$ and to the orbit. The nearby displacement places no additional condition on z.

The commuting skew-adjoints $\mathrm{ad}(a_i)$ are simultaneously diagonalizable over the complexification. On each joint frequency $\alpha$ the linearized commutator derivative on w is the wedge with $\alpha$. The exact identity
\[
 \sum_{i<j}|\alpha_i w_j-\alpha_jw_i|^2+
          \left|\sum_i\overline{\alpha_i}w_i\right|^2
        =|\alpha|^2\sum_i |w_i|^2
\]
applies with the common eigenspace as coefficient space. At a nonzero joint frequency the second term vanishes by orthogonality to the orbit, and the zero joint frequency is absent. The finite list at this fixed tuple gives a positive lower bound. Therefore the squared defect has strictly positive Hessian on the w-subspace at a. For all small z the w-gradient at $w=0$ vanishes, since $[\mathfrak h,\mathfrak h]\subset\mathfrak h$ and $[\mathfrak h,\mathfrak h^\perp]\subset\mathfrak h^\perp$. Uniform continuity of the Hessian in a neighborhood gives
\[
     E(a+z+w)\ge E(a+z)+c_a |w|^2 .
\]
Here $E(a+z)=E(z)$. The error in w is $O(\delta)$ and the inductive correction to z costs $O(\sqrt\delta)$ in the smaller algebra, retaining commutation with each $a_i$. The case of zero projected tuple and the abelian base case are immediate. Compactness of the commuting subset of the sphere gives finitely many neighborhoods, and off these neighborhoods the defect is uniformly positive. This avoids any need for a uniform lower bound on the nonzero joint frequencies over all strata.

For group tuples take displacements in left-trivialized coordinates $\exp(X_i)a_i$. Infinitesimal simultaneous conjugation has components $(I-\mathrm{Ad}(a_i))Y$. Multiplying the derivative of the difference of the two products by the inverse common product yields exactly
\[
    (\mathrm{Ad}(a_i)-I)X_j-(\mathrm{Ad}(a_j)-I)X_i .
\]
The commuting orthogonal adjoints give the same wedge argument and orbit complement. The derivative with respect to w of the squared defect at $z+w=z$ is fixed by all simultaneous adjoints of the $a_i$, so it vanishes on w. The same Hessian lower bound holds. At $w=0$ one can commute each $a_i$ past all the $\exp z_j$, and
\[
 [e^X,e^Y]=\int_0^1\!\int_0^1
      e^{(1-s)X}e^{(1-t)Y}[X,Y]e^{tY}e^{sX}\,dt\,ds .
\]
The bracket here is the matrix difference of products. The integral differs from $[X,Y]$ by at most $C(|X|+|Y|)\,|[X,Y]|$ for small inputs, proving both-sided comparability. Applying the algebra estimate in the full common centralizer is legitimate even when that centralizer is the whole Lie algebra. No dimension reduction is needed in this group step. The argument only uses a local chart near each fixed tuple and compactness, so nontoral tuples and disconnected ambient groups do not introduce an extra hypothesis.

## Terminal paths and the root measure

For a root o choose directions in a fixed order and write $x=o+a$ with components in $[0,H)$. In the reference system every coordinate cycle of length H at any starting point has holonomy $B_i$. This remains true when the fixed seams are away from o. The twisted transport of a matrix on traversing a cycle from o sends I to $P_i(o)B_i^{-1}$, so the cost of that cycle is exactly the stated discrepancy. Twisted multiplication is a linear isometry on the ambient matrix space. Comparing the ordered path followed by an additional positive block of length u in direction i with the ordered path to the new endpoint thus gives the asserted commutations. The added block crosses the later axes before combining with the i-th block. If $a_i+u\ge H$, move the full H block through the earlier axes to the front and remove it at o. The equality case must be included. There is at most one wrap. Each rectangular interchange changes the transported matrix by a norm at most the original rectangle chord because the reference has trivial rectangular holonomy even across a seam. Intervening transports are isometries.

The average over $(o,x)$ is the same as independent uniform $(o,a)$. At fixed a the rectangles used are translates as o varies, including the H-block comparison at a wrap. Their costs are independent of the choice of approximating $B_i(o)$ once the reference rectangles have been canceled. The only root-dependent extra cost is $|P_i(o)-B_i(o)|$, bounded in normalized $2p$ mean power by $C\epsilon^p$ using Section 1 and the $H$-square bound of Section 2. For $u$ fixed the wrap fraction is exactly $u/H$. Hence the normalized squared cost is bounded by
\[
  C\big((u/H)^{2\alpha}\epsilon^2+(u/H)\epsilon\big)
\]
and the normalized $2p$ power at the terminal size by $C(\epsilon^{2p}+\epsilon^p)$. When the other rectangle side is shorter than u, the exponent $1/a$ in (1) is at least $\alpha=2-d+(d-1)/a$, since their difference is $(d-2)(1-1/a)\ge0$. Thus the normalized bound still has the factor $(u/H)^\alpha$. The sum over dyadic u is geometric and the finite root choice follows by minimizing the sum of the two normalized objectives. If $\epsilon=0$, each averaged error vanishes separately.

## Interfaces to the critical argument

Immediately before a shift by v, the uniform v-box offset places a given face in a specified side panel for at most $O(v^2)$ offsets, since all coordinates except the two panel coordinates are prescribed. The finite number of shifts and folding of supports of diameter $O(H)$ do not change this order. This gives the kernel exponents in (1). At the critical variance step one may choose $p_0<d/2$ close enough to $d/2$ that $1/a=3/2-1/p_0$ lies above $(d-2)/(d-1)$ in both $d=3,4$. Then $\alpha_0>0$ and $\kappa>0$. For each fixed earlier-bit flip, conditional on the encountered later block being active the lower bits through $t/2$ retain uniformity except for the one missing bit. Their resulting point masses are bounded by $2t^{-d}$. The missing terminal bit costs the same factor two on the final box. Thus the normalization of the terminal second sum in (3) is the one used by the variance bound, with no supremum over starting vertices taken inside that sum. The endpoint square summation $\sum f_l^2\le(\sum f_l^p)^{2/p}$ requires $p\le2$, satisfied by the stated critical dimensions. Extending that argument unchanged to higher critical dimensions would lose the needed uniform estimate.

The earlier independent supercritical proof using a single section and Morrey is recorded in work/reviews/neutral-sharp-path-return.md. The shifted rectangular fillings and terminal bit variance argument in the current packet supply the critical extension.

The shared exact control work/dynamics-resume/toron_check.py SHA-256 52128305506dca4723e47aeec03e5b1498732aa5b61c1926ad680d1db14218d1 tests 2,664 deck identities in the nonabelian quaternion group with 934 unshifted failures, 7,254 normal-wedge identities with 3,636 conjugation omissions detected, 422,826 root paths with 170,760 wraps and 49,632 equality cases, 4,095 tube schedules detecting 3,913 failed unsubdivided fast steps and 450 periodic label-count inequalities. These are finite checks used across the three companion reviews. They do not establish the stochastic or geometric limits.
