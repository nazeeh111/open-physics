# Simultaneous charged sectors and arbitrary interactions

I verified Stack+ packet 71527fdb633f7cb6f5bce4ab6f91640be5939537231f144028c1e08634c6a7a0 and work/channel14/many-charges.md, SHA-256 8a3ab497c566d297295e47d9938d4820f0c930edaf0aba27eb1cf6a51680f76e. The product estimate and thinning pass given the one-star kernel and ground comparison of charged-star.md. The latter was checked in star-pressure-return.md. I obtain a stronger thinning constant below. The conclusion is restricted to nontrivial local representation factors, leaving neutral states untouched.

## Product measures on terminal coordinates

Write $k=|S|$ for the separated subcollection throughout Steps 1–3. Distance at least three ensures disjoint closed neighborhoods. Condition on initial values of all coordinates and paths of all edges outside the chosen stars. This fixes the nonstar portions of $p$ and the entire exterior-only weight. Since no retained interaction uses links from two selected stars, the remaining weights factor over them. The free terminal coordinates of one star are its link endpoints and the two separate additive endpoint increments of each link, even for loops. Keep the good-path indicator inside the measure defining $T_{v,g}$. It imposes a supremum bound on each separate additive path. A bound on final increments alone would not imply the asserted control of $p_v(0)$.

For a terminal gauge element $g_v$, rotate all increments at $v$ by its adjoint and translate one such increment by $(\operatorname{Ad}(g_v)-I)p_v(0)$. Translate or conjugate the terminal link variables by $g_v$ as appropriate. This product coordinate change has Jacobian one, realizes the gauge transform on the terminal configuration and commutes with every other selected endpoint change. It need not preserve the restricted measure. Instead the uniform restricted upper and unrestricted lower densities in the one-star proof imply a positive residual measure
\[
 R_v=T_v-c_R T_{v,g}A_v
\]
on these terminal coordinates, with $c_R\in(0,1)$ uniform. The product of the residuals is positive. Expand its integral against the full terminal vector $f$. In every term except $\bigotimes T_v$ there is at least one terminal $A_v$. It acts on $f$ inside the integral. No other factor involves its integration variable. Since the factor representation at $v$ is nontrivial irreducible and $f$ equivariant, this average is zero. The equality survives multiplication by the initial vector and integration over the exterior.

Now apply $|\langle f(x),f(y)\rangle|\le |f(x)||f(y)|$ inside the residual product. Expand again against the terminal norm. This time every $A_v$ acts as identity by unitarity. Consequently the full scalar weight has the extra factor $\prod_v(1-c_R 1_{v\ \mathrm{good}})$. Retaining this order avoids the incorrect signed pointwise estimate that would follow by dropping $A_v$ prematurely.

## Rare events and edge drivers

The removed neighborhoods contain at most $(D+1)k$ vertices. Dropping terms with any removed edge costs a ground-energy difference at most $Ck$ by successive vertex deletion. The Gaussian smoothing proof applies exactly to disconnected reduced graphs using form infima. No smooth ground eigenvector on a newly isolated site is needed.

For $k/4$ failures of (b) the integral of the deleted mass term costs at least $k R^2/8$. For failures of (a) use a fixed left Brownian frame on all removed links. Their link endpoints are left translates of the initial links. The right additive increments transform by fixed orthogonal rotations when the initial link is changed. Hence all the separate increment norm events depend only on the driving paths, so their probability is independent of all initial coordinates and has the binomial union bound in the packet. This independence is essential if the bad-event coefficient is to multiply the full operator norm estimate.

For these fixed drivers and each initial removed coordinate, the exterior process has a known continuous additive shift in each surviving $p$ and no change in its link diffusion. Freeze those shifts at each time of a step approximation. Each generator is unitarily equivalent to the unshifted reduced one since additive translations commute with all retained $X$. Its heat norm over an interval of length $h$ is at most $e^{-h E_{\rm red}}$. Multiply these bounds, then pass to continuous shifts by dominated convergence first in matrix elements of bounded compact tests. Terminal exterior shifts act by isometries. The removed-coordinate terminal map is triangular, with Haar-preserving link translations and additive translations depending only on initial removed links and fixed drivers. Cauchy in the initial removed variables therefore gives the same full norm bound. This proves the exponential bad contribution after normalization. For the main term, the refinement $q^k I+(1-q^k)I_{\rm bad}$ is necessary. It permits fixing $R$ before the local deficit $c_R$ is known.

## An integral improvement to thinning

A maximal distance-three subcollection has $m\ge k_{\rm total}/(1+D^2)$ elements, also on multigraphs counting incident ends. If a term meets $s$ of those stars, its probability of deletion at retention $p$ is $b_s(p)=\Pr(\operatorname{Binom}(s,p)\ge2)$. The proposed bound $\sum_{j\ge0} 2^j\min(1,2^{-2j}s^2)\le 4s$ holds by splitting at $\lfloor\log_2s\rfloor$. A stronger alternative uses the exact equality
\[
       \int_0^1 b_s(p)\,\frac{dp}{p^2}=s-1
          \qquad(s\ge1).
\]
For $s=1$ this is zero. For $s\ge2$, $b_s(0)=b_s'(0)=0$, $b_s(1)=1$ and $b_s'(p)=s(s-1)p(1-p)^{s-2}$. Integration by parts proves the equality. Thus $\int_0^1\mathbb E B(S_p)\,dp/p^2\le D'm$. The interaction terms need no mutual independence. Nonnegative summation suffices even for a countable family with the stipulated sup-norm bound.

The original excess $\Delta$ is at least $\delta m p-\mathbb E B(S_p)$ for every $p$. Integrate over $[a,1]$ against $dp/p^2$. This gives
\[
       \Delta\ge m\,\frac{\delta\log(1/a)-D'}{1/a-1}
       \quad\text{and hence}\quad
       \Delta\ge \frac{m\delta}{\exp(1+D'/\delta)-1}.
\]
The last choice is $a=\exp(-1-D'/\delta)$. The inequality is uniform in interaction arity. The proof does require that the sum of incident sup norms is uniformly bounded over vertices.

I ran python3 -IB work/infrared-resume/many_pressure_check.py at SHA-256 db6dc7270ccb5811b4e74869e6dc1023c4af53f41ad97c138c080abfa14158b9. It checks 1,524 terminal atoms with signed characters, cancellation after the average, and the factorization against the norm. Prematurely omitting the average changes 41 signed integrals. Averaging at an uncharged factor fails in 36 controls. The script also checks the exact integrals and the dyadic bounds for all arities 1 through 128.
