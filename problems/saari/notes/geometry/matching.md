# The matching alternative at a full-rank pole

Use the definitions and equations (1)–(4) of [the star calculation](full-star.md) and the full-rank reduction in [curve-rank.md](curve-rank.md).

**Claim.** No pole of a signed distance curve can have limiting normalized Gram rank three. It suffices here to exclude the matching alternative, as the triangle alternative was handled in the star calculation.

Write the two nonzero normalized lengths as $12,34$. Their leading squares have negative real ratio by constant inertia, so the sum of the two leading weighted reciprocal coefficients is **nonzero** for every choice of signs. In the finite clock case the leading force operator has three nonzero eigenvalues, hence the coefficients on the crossing edges connect all four vertices. Some individual coefficient could in principle vanish if that edge is weaker. We check that all four are present.

As in the full-rank reduction, the high eigenline has a normalized label with rescaled entries $u_i$ satisfying $u_1u_2=u_3u_4=1$, and a crossing coefficient vanishes only if $u_i u_j=1$. This would give two equal labels across the matching, by replacing one of the indices by its partner. Equal labels on a normalized zero edge contradict the rank-one null restriction on the low plane proved in that reduction. Thus all four coefficients are nonzero. In the finite clock they correspond to four lengths of order $2/3$; in the logarithmic clock the lengths are units.

Write $W=2/3+d/2$ for the finite clock, and $W=1$ in the logarithmic clock. The three eigenvalues of the leading operator $B_0$ are $-c,-c,-Rc$ in the real orthonormal label metric over the complex numbers. The eigenspaces are orthogonal and nondegenerate, although the bases chosen in them may be complex. In the notation of (3) choose a null vector $m_0$ in the low plane with $n^T m_0=1$. Write $u=U_1 n+U_2 m_0$, so $U_2\ne0$.

Consider an order $0<j\le1$ for which all lower forcing terms in (2) vanish, the normalized inertia coefficient at $j$ vanishes, and $j<2W$. Until this order there is no direct contribution from the two distant edges to the force, since those begin at order $3W$. The four normalized crossing squares vanish through this order as they begin at $2W$. In three-dimensional centered label space the six edge squares are linear coordinates on symmetric forms. The two remaining squares at order $j$ satisfy one independent relation by the trace. Consequently $Q_j$ is a scalar multiple of $Q_0$.

We determine every solution of this homogeneous coefficient problem. Use $s=j/k-1$, so $-1<s<0$, and write $B_j$ in the blocks $D,b,e$ of (4). If $b=x n+y m_0$, the coefficient of $m_0m_0^T$ in $T$ in (4) forces $y=0$. The equation for $p=0$ forces $x=0$. Now $T$ proportional to $nn^T$ implies $Dn=a n$, and symmetry gives $Dm_0=b_* n+a m_0$. Since $q$ is proportional to $u$, the equation for $q$ forces $b_*=0$ by $U_2\ne0$. Hence $D=a\,\mathrm{Id}$.

The only such operator with off-diagonal support confined to the four crossing edges is a multiple of $B_0$. To see this, subtract a multiple of $B_0$ making the low block zero. The remaining high projector has nonzero coefficient on the pair 12 since $u_1u_2=1$. Its coefficient must vanish, so $e=Ra$. The two proportionality factors in $T$ and $q$ agree only if $a=0$ or
$$
 \frac2{s(s+1)}-\frac1{(s+1)(s+2)}-\frac R{(s+1)(s-2)}=0.
$$
This is equivalent to $(R-1)s(s+2)+8=0$. For the finite clock it gives $j=1$ in the indicated range. For the logarithmic clock it has no positive root.

Thus, in the logarithmic case all corrections through order 1 vanish by induction on the Puiseux lattice. In particular the support reciprocal sum has no correction at order one, whereas the two distant reciprocals have nonzero sum there. This contradicts the potential.

In the finite case, through order $2/3$ the only possible new generator is the trace term at order $d$. Every nonzero order through this range is a positive integer multiple of $d$, by induction in (2) and the inverse-cube expansion. The potential, after multiplication by $t^{2/3}$, has nonzero coefficient at order $2/3$ and the distant terms enter later. Thus $2/3=N d$ for a positive integer $N$. At order $W=(N+1/2)d\le1$ the crossing terms have no forcing from lower orders. If $W<1$ they vanish. If $W=1$, the only possible new operator is proportional to $B_0$ by the calculation above. Then the four inverse cube coefficients have equal *relative* corrections, by independence of the edge forms. Their reciprocal corrections therefore cancel exactly as their leading coefficients do. In either case, the nonzero distant contribution to the potential at order $W$ is impossible.

This excludes the matching. The argument does not require the stronger mass-ratio restriction on the matching obtained from the cubic discriminant.
