# Averaged-square revision

**Verdict.** I verified linked packet `89973f4f071bd79cbabedf33c77d60e1a97a1095105a08d168e76f7b6a2c342f` current and reviewed the deltas in Sections 1–4, SHA-256 `cac7be61d905d2cbf5ee24b52abdd13ecc1f29092946da160eb06d313e1aec83`. They pass. The revision removes the old uniform exponent for commutators of individual fields. Its graph identification uses weak limits of genuine graph pairs and does not require maximality of either formal adjoint.

## Changes in the hypotheses and commutator estimates

The smooth domain of $L\ge1$ with its countable increasing graph norms is complete. If $\xi_n\to\xi$ and $A\xi_n\to y$ in this topology, testing against $\eta\in\mathcal D$ gives $\langle\eta,y\rangle=\langle A^\sharp\eta,\xi\rangle=\langle\eta,A\xi\rangle$. Thus the Fréchet closed graph theorem applies separately to each map. The zeroth-order target seminorm is bounded by one graph norm of finite order. This is sufficient. The unitary orbit is smooth in every graph seminorm by the spectral theorem, and composition with the continuous maps and integration over a compact interval preserve this property.

The key difference is the removal of the unaveraged $A^\sharp A$ summand. Differentiating the translated test of the averaged square yields $(-1)^k f^{(k)}$ at fixed radius, while the unaveraged field factors now require only the zeroth-order bound. Each form estimate on energy up to $dR$ costs $C_{k,d}R^{2p}$. The flat bump inequality and Hölder cost $R^{2p\theta}$ relative to the squared form norm, with $2p\theta\le1/2$ possible for any finite $p$. No uniformity in the shrinking support is used at this step. The smooth cutoff estimate carries over, and the gap of the separated rectangular bands is at least $R/2-R/8\ge R/4$. The iterated inverse on the bounded rectangular blocks is therefore valid with the same degree estimate.

## Galerkin and the limiting graph

The revised proof explicitly tests the projected equation in $P(m)\mathcal H$ and never commutes the sharp projector through $B$. The smooth partition supplies the needed commutator. The $7C2^{3k-j/2}$ coefficient, the use of order $N+2$ on far bands and the summation at graph order $k+1$ give the uniform bound in $m$. The proof of bijectivity and essential self-adjointness at every fixed support radius then follows as before. Constants may diverge as that radius decreases.

At fixed $v\in\mathcal D$ the pair $(u_\varepsilon,S_\varepsilon v)$ is bounded in the product Hilbert space by the displayed energy budget. In the corrected graph pair the second entry is $A$ of the first, since both integrals exist in the Fréchet topology and $U_{-t}A_t=A U_{-t}$ there. When the difference of the second entries is paired with a fixed test $z$, its magnitude is at most
\[
 \sup_{|t|\le\varepsilon}\|(U_t-1)z\|
           \left(\int f_\varepsilon(t)\|A_tu_\varepsilon\|^2\,dt\right)^{1/2}.
\]
This tends to zero by the uniform Hilbert-space budget. No continuity bound in graph norms of $u_\varepsilon$ is needed. The first entry has the same weak limit by the same calculation. Closed linear subspaces are weakly closed, so the weak cluster point lies in the graph of the closure taken from $\mathcal D$. The weak resolvent equation follows by replacing $A_tz$ by $Az$ for a **fixed** smooth-domain vector $z$. This places the limit of the second entries in the domain of the maximal adjoint of the closure and identifies the limit uniquely. Comparing the norm of the limiting pair to the upper bound given by the budget yields norm convergence of each pair. This is strong operator convergence on a dense domain, extended by contractivity. The adjoints are taken in the weak operator topology, one side of a commutation at a time. These are the correct limiting topologies.

## A discriminating example

On the direct sum of two-dimensional blocks $R=3^n$ set
\[
 L_R=\operatorname{diag}(R,2R),\qquad
 A_R=R\begin{pmatrix}1&1\\0&0\end{pmatrix}.
\]
These operators and the formal adjoints preserve the smooth domain. Their individual commutators of order $j\ge1$ have norm $R^{j+1}$ on each block. Thus no common finite exponent for all orders exists. For an even normalized flat bump the new averaged square has block
\[
 I+R^2\begin{pmatrix}1&\widehat f(-\varepsilon R)\\
           \widehat f(\varepsilon R)&1\end{pmatrix}.
\]
The off-diagonal is rapidly decreasing at each fixed $\varepsilon>0$, despite failure of the old assumption. For the unit vector proportional to $(1,-1)$ the target resolvent is the identity on each block. The regularized resolvent tends to zero on these unit vectors as $R\to\infty$ at any fixed $\varepsilon>0$, since $|\widehat f(\varepsilon R)|\to0$. Hence the resolvents never converge in operator norm as the bump shrinks. They do converge strongly by truncation to finitely many blocks and contractivity. This test distinguishes the new theorem from the old assumptions and rules out replacing strong convergence by uniform convergence. The dyadic projected-equation checks in the preceding review still apply verbatim.
