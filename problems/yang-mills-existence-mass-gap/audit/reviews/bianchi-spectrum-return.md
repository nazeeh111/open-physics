# Propagation, local determinant changes and winding

I verified Stack+ packet 05a87b52e01e47c1a370c49a86a61b012f0646255f33c964a3b8cb90fcb4f06e under work/trace-resume, bianchi-plan.md SHA-256 f93e61e801a1a811503f8fedebfde71d790fa452681a5f0b47daf6a970ea3028. The propagation, determinant and twist estimates pass on the stated local inverse and inverse-moment bounds. One high-probability corollary requires a temporal size hypothesis. I give a counterexample to its unrestricted form below.

## Propagation and the anchor coefficient

For $z=x-e_4$ write $A_i(z)=\operatorname{Ad}U_i(z)$, keeping the external scalar twist in the lifted data. Then
\[
 a_j(x)=A_4(z)^{-1}
   \left(f_{4j}(z)-a_4(z)+\operatorname{Ad}F_{4j}(z)
                        [a_j(z)+A_j(z)a_4(z+e_j)]\right).
\]
In the fundamental domain include the inverse twist on the right when $x$ crosses the top seam. For the divergence output $d$,
\[
 a_4(x)=d(x)+(T_4^*a_4)(x)
                  -\sum_{j<4}(a_j(x)-(T_j^*a_j)(x)).
\]
The two occurrences of each spatial component are already recoverable by the first identity. The resulting predecessor locations have spatial distance at most two, with uniformly bounded row and column multiplicities. This gives the stated one-step norm bound under every unitary twist, using an invariant Euclidean inner product for the adjoints.

If changed links lie in $S$, write the Gram matrix as a sum of unchanged row terms and altered ones. Each altered row is supported in the fixed neighborhood $T$, and the full row operator has bounded norm, so the change is bounded above by $C P_T^*P_T$. For one choice of cyclic anchors, apply the recovery and write $P_T L^{-1/2}=(R_0+R_1 M^{-1}R_2)U$ with $U$ isometric, $M$ the direct sum at distinct needed anchor sites and $R_i$ bounded in norm by a constant depending on $l$. The cross term in the square is absorbed by twice the two squares. In the codomain of $P_T$, the bounded summand costs $O_l(|T|)$ in the log determinant. For the other summand use the operator inequalities
\[
 R_1 M^{-1}R_2UU^*R_2^*(M^{-1})^*R_1^*
                  \le C_l R_1 M^{-1}(M^{-1})^* R_1^* .
\]
The determinant identity for $I+AB$ and $I+BA$ then reduces the log cost to at most $\log\det(I+C_l M^{-1}(M^{-1})^*)$. Every $M_y$ has fixed dimension $4d$, bounded norm and inverse norm at most $C/d_y$. Consequently the coefficient of $\log(1/d_y)$ is bounded by $8d$ regardless of $l$. All constant costs from the bounded terms and the number of distinct anchor sites are at most $C_l |S|$. Uniform translations of the anchor set $\{0,l,2l,\ldots\}\cap[0,N)$ charge each time with probability $\lceil N/l\rceil/N\le2/l$. Counting each anchor site once is essential.

## Spectral counting and determinant approximation

On the complement of the long-path set, the recursion truncated after $k$ bad sites has no surviving unknown input. The good-site inverse is norm-bounded by $C e^r$ and its local input multiplicity is bounded. This gives $\|P_{T^c}a\|\le C^k e^r\|B_\zeta a\|$ with $T$ independent of the twist. A subspace of dimension greater than $4d|T|$ has a nonzero vector supported off $T$, so min--max gives the uniform count at a slightly smaller threshold. A specified path of $k\le N$ consecutive predecessors has distinct times. The stated exponential moment and bounded branching suffice, with a larger lower cutoff for $r$.

The truncated logarithm uses closed paths of at most $\lfloor N/4\rfloor$ steps of $L$. Each step changes the lifted time by at most two, so the total displacement cannot be a nonzero multiple of $N$. At a seam all scalar twists combine to one. For $x\ge N^{-1/2}$ the omitted sum is dominated by a geometric series with ratio $1-1/(M\sqrt N)$, giving exponential decay in $\sqrt N$ after absorbing polynomial factors. Below the threshold the error is at most $\log(M/x)$. Integrating the uniform counting estimate from $\tfrac12\log N$ upward, rescaling by the fixed counting constant and separating at the change from quadratic to linear exponent, gives $C V\exp(-c\log^2N)$. The needed lower bound on $N$ ensures the starting count is in its valid range. This is an estimate on the background Gram determinant. It does not identify the physical transfer.

## Necessary qualification

For a high-probability lower bound $\exp(-C\sqrt\beta)$ with exceptional probability at most $\exp(-c\beta)$, require $N\ge c_0\sqrt\beta$ in addition to $\log V=O(\beta)$. In general the counting argument gives a bound with $C\max(\sqrt\beta,\beta/N)$ in the exponent. The broader assertion for fixed $N$ is false. At fixed volume take all links within $\epsilon=\exp(-A\sqrt\beta)$ of identity. The bare Wilson probability of this event is at least $c^V\epsilon^{4d V}\exp(-C\beta V\epsilon^2)$ by Haar charts and the upper bound one on the normalization. A nonzero constant link field at twist one then has Rayleigh quotient at most $C\epsilon^2$, since both first differences vanish at identity. For any proposed exponent coefficient one may choose $A$ large enough to violate the eigenvalue bound on this event. Its probability decays at worst as $\exp(-O(\sqrt\beta))$. This issue does not affect the logarithmic weak-coupling regime in the main estimate.

Run python3 -IB work/infrared-resume/bianchi_spectrum_check.py, SHA-256 05b8e6f5b273be2e3b642b8947960c11723ec84f33a7d7ead3f3bbf2816a9b4a. There are 180 checks with adjoint rotations and fourth-root twists, 135 rejections of a missing twist, 2,680 cyclic anchor placements, 964 nonwinding trace lengths and 82 longer-power countertests.


## Exponential estimate by a gauge adjustment

I verified linked Stack+ packet aedef689d75ca053eee8b4cfbb896de052df5841dff023aa01347cc88ca75e45 under work/trace-resume at bianchi-winding.md SHA-256 10611f08d615f0b9f919c1d91b5ea4e03f0fd8e93b3e23d0eb8a5e04ce33d33a. The exponential argument passes on the simultaneous moment and local lower bounds. The stated high-probability qualification is in force.

A simple nonzero-winding cycle has length at least $N|\mathrm{wind}|/2$. A cost below half its length therefore requires at least one quarter of its distinct vertices bad because each vertex accounts for at most two failed edges. A union bound over choices starting at a given vertex gives the required exponential estimate once the polynomial threshold is fixed. Every closed walk on the remaining induced graph decomposes into simple cycles. The cost is additive and the absolute winding is subadditive in this decomposition. The directed lengths $4\,\mathrm{cost}/N-\omega$ have no negative cycle. Their shortest distances give $h(y)-h(x)\le4\,\mathrm{cost}/N-\omega(x,y)$, with the reverse inequality obtained on the opposite edge. This works on each component separately.

Multiplying by the complex diagonal gauge is a similarity of the principal matrix. The Hermitian part of the gauged matrix differs from the gauged real one by the factors $\cosh(\Im z\,(\omega+h(y)-h(x)))-1$. On edges incident to a bad endpoint these vanish. The operator bound on the remaining good-good block is at most $C c_1^2\tau^2$ by the uniform degree. Choosing $c_1$ small gives strict accretivity against the diagonal lower bound at all nonzero vectors. Zero principal size has determinant one by convention. Gauge terms telescope on every determinant monomial, so the degree bound follows even though $h$ need not have integer values. The unit-circle variation estimate follows by factoring after multiplication by a monomial and bounding each root by $\log((1+r)/(1-r))$ with $r\le e^{-c_1N\tau}$. The Schur lower bound uses minimization over the complementary vector, and its upper bound follows by setting that vector to zero. The moment hypothesis then pays for the deleted sites by Cauchy–Schwarz without taking a union bound over twists.

For the optional positive powers, a fixed coordinate degree is available because only finitely many rows in a finite-range determinant depend on one chosen link. After normalizing by the global supremum in the resampled links, integrate a small inverse power successively over the restricted Haar balls about a conditional minimizer. In each step bound the supremum in that one variable from below by its value at the corresponding coordinate of a fixed global maximizer of that determinant. Each resulting nonzero section is analytic, so exceptional null sets do not invalidate the argument. The one-variable ball cost can also be seen immediately by dividing the global Haar inverse moment by the normalized volume of the ball. Taking logarithms and Jensen bounds the product of positive powers on those balls without a simultaneous maximizer for different determinants. The Wilson density there is at least its maximum times $\exp(-C|E|)$, and the maximum is at least one relative to probability Haar. This establishes polynomial resampling cost for that extension.

Run python3 -IB work/infrared-resume/bianchi_winding_check.py, SHA-256 18b71f08555e8bd433d3f2ade86310c36a76638db405d22052787ec38e22c85f. For the range-two time rings of sizes 8 and 9 it checks all 768 bad subsets and 746 simple winding cycles, 266,018 instances of the removal criterion, and the adjusted edge inequalities by exact integer shortest paths.


## Revised manuscript and scalar thermal comparison

I verified linked Stack+ packet 5cb3f2c84ad7f312a2e42b545238a52954b97ec16e397a1fdc8e3e7c8e22847a in work/trace-resume at bianchi-winding.tex SHA-256 0998ff12375fc92c4251e9a700b9cd565402e8161b62f98bc62eae6bef94907a. The propagation, simultaneous count, winding mechanism and short-period qualification match the reviewed argument. The curl dimension at identity is $d(V+3)$ by the nonzero and zero momentum decomposition, agreeing with the divergence test. Section 7 passes.

The selected plaquette holonomies have product Haar law since their link sets are disjoint. The probability transform of the nonconstant analytic class function is continuous and uniform because its level sets have zero Haar measure. The output measure on each slice is therefore product uniform. The spectrum on the orthogonal complement of the isometric pullback is zero. Lebesgue measure multiplies the restricted operator by the same scalar as its norm. Each spatial difference contributes $\sin^2(\pi k_i/M)$ because the coarse spatial mesh is $2a$ and the coefficient of the squared difference in the action is $1/4$ inside the common factor. This gives precisely the stated single-mode quadratic form and $\cosh\omega=1+\lambda/2$. Completing the square sends $\exp(-\sinh(\omega)x^2/2)$ to itself times $\sqrt{2\pi}\exp(-\omega/2)$. Subtraction of that eigenvalue to the Nth power from the cyclic determinant yields $-\log(1-\exp(-N\omega))$.

For centered spatial frequencies, the elementary sine chord and bounded range of $\lambda$ give $\omega\ge c(1+|k|)/M$ with a numerical $c>0$. Using $\sinh u\ge u$ and $\coth u\le1+1/u$, the sum for a site variance is bounded by a constant times
\[
 M^{-3}\sum_{j=0}^{O(M)}(1+j)^2
          \left(M/(1+j)+M^2/(N(1+j)^2)\right)=O(1).
\]
This covers the ground vector and all periodic variances, including the zero mode. The discarded Gaussian probability at cutoff $R$ bounds the relative loss in the cyclic trace. The unrestricted positive transfer dominates its top rank-one summand, so its compression has norm at least $\|T\|\|D_R\psi\|^2$. Thus both the log trace discrepancy and the ground correction multiplied by $N$ cost at most $C NM^3\exp(-cR^2)$ for late grids. At fixed $P,t$ the chosen coefficient $B$ is sufficient. Taking $t_a\to t>0$ leaves the bounds unchanged. The mode frequencies converge to $\sqrt{1+4\pi^2|k|^2}/P$, and omitting $k=0$ in the thermodynamic Riemann sum costs only $O_t(P^{-3}\log(2+P))$. The radial integral contributes $4\pi\cdot 2/(2\pi)^3$ times $\sum j^{-4}$, hence the coefficient $\pi^2/90$.

Run python3 -IB work/infrared-resume/bianchi_scalar_check.py, SHA-256 ad4732a92e821fcdc15732dec86c2e6946613a0619310395e1a6bb9df844b0a1. It checks 24 cyclic determinants and ground normalizers, 25 finite periodic variances, and a tail bracket for the radial coefficient. This comparison uses the altered plaquette action and does not infer the Wilson pressure from the Jacobian.
