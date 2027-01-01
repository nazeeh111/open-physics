# Force across a cut in the complex plane

**Question.** Can all the forces stay small when some mutual distances approach zero, if the positions have complex coordinates and the continued lengths can have either sign?

We give a uniform obstruction for any number of planar bodies at generic masses. It also excludes a hidden singularity of a planar constant-inertia solution at a point where all its squared distances are holomorphic. See the [complex-time consequences](holomorphic.md). An exceptional mass ratio already occurs with three bodies. The proof uses the two-coordinate valuation argument in Sections 2.4 and 3.1–3.3 of [Liu and Liu, December 2026](https://arxiv.org/html/2612.21783v1). Their application concerns finiteness of planar central configurations. We use cuts so that the positions can accelerate, with no central configuration equation.

## 1. The estimate

Let $N\ge2$, $m_i>0$, and write $z_i=x_i+\mathrm i y_i,\ w_i=x_i-\mathrm i y_i$. In the complexified plane these are two independent complex lists. Use $z_{ij}=z_i-z_j$, likewise for $w$. Suppose
$$
    r_{ij}^2=z_{ij}w_{ij}\ne0,\qquad
    r_{ji}=r_{ij},\qquad U_{ij}=m_i m_j/r_{ij}.
$$
Either root may be taken independently for each unordered pair. Set $G=1$. For a nonempty proper set $D$ of labels, define
$$
 \begin{aligned}
  d_z(D)&=\min_{i\in D,\,j\notin D}|z_{ij}|,&
  F_z(D)&=\sum_{i\in D,\,j\notin D} U_{ij}/z_{ij},\\
  d_w(D)&=\min_{i\in D,\,j\notin D}|w_{ij}|,&
  F_w(D)&=\sum_{i\in D,\,j\notin D} U_{ij}/w_{ij}.
 \end{aligned}
$$
The index on $F$ names the denominator. In an actual motion $F_z(D)=-\sum_{i\in D}m_i w_i''$ by internal force cancellation. The formula for $F_w$ exchanges the two lists.

**Theorem.** Outside the zero set of a nonzero homogeneous polynomial in the masses, there is a constant $c(m)>0$ such that for **all** such data
$$
    \max_D \max\{d_z(D)|F_z(D)|,\ d_w(D)|F_w(D)|\}
         \ \ge\ c(m)\sum_{i<j}|U_{ij}|.                            \tag{1}
$$
The polynomial can be chosen nonzero on a relatively open dense subset of each linear hyperplane meeting the positive orthant. In particular one may first fix any two masses at arbitrary positive values and retain the assertion for generic choices of all the others. The constant can be chosen uniformly on compact sets of positive masses off an exceptional set with these same properties.

This is a statement about ordinary absolute values in $\mathbb C$. The constant is independent of how different the length scales are, even if one of the two coordinates on an edge is very small and the other very large. No lower bound for the potential with signed or complex summands is assumed.

## 2. The graph of leading terms

First fix the masses. If (1) fails for every $c>0$, there is a sequence on which the quotient of the left side by the sum on the right tends to zero. Treat real and imaginary parts as real coordinates. The square-root equations, nonvanishing, absolute values, finite minima, maxima and this quotient are semialgebraic. Compactify each real coordinate $x$ by $x/\sqrt{1+x^2}$ and take a limit point with quotient zero. Real semialgebraic curve selection and Puiseux parametrization give such a family in a positive parameter $t$ tending to zero. The original coordinates have convergent Laurent series after a finite power substitution. One can allow the masses to vary with the same parameter and tend to specified strictly positive limits. We write $m_i$ also for their limits when discussing the coefficients.

We will rule out these families whenever, after relabeling, there is an additive valuation $\nu$ on the field of the limiting masses, trivial on $\mathbb Q$, such that
$$
 \nu(m_1)=\nu(m_2)=0,\qquad
 \nu(m_j)=e_j\quad(3\le j\le N).                                   \tag{2}
$$
Here $e_3,\ldots,e_N$ are independent unit vectors ordered lexicographically, starting at index 3. The value group in the two-label case is trivial. Extend the valuation to the field of complex coefficients. For example give any transcendence basis over the mass field value zero by the Gauss valuation, then extend to the algebraic extension. The algebraic values lie in the divisible hull of the original value group. This uses the usual valuation extension theorem. Equivalently one may restrict throughout to the finitely generated extension containing the leading coefficients used below.

For a nonzero series $f$ put
$$
       v(f)=(\operatorname{ord}_t f,\ \nu(\operatorname{lc}_t f)),
$$
with the time order compared first and $v(0)=+\infty$. This is a valuation. Write $d_i=v(m_i)$ with zero first coordinate, even if the masses vary along the arc. Select the nonempty set $E$ of pairs attaining
$$
 \gamma=\max_{i<j}(-v(U_{ij})),\qquad
             a_{ij}=v(z_{ij}),\quad b_{ij}=v(w_{ij}).
$$
The letter $E$ denotes an edge set here. For a selected pair $ij$ we have
$$
               a_{ij}+b_{ij}=2\gamma+2d_i+2d_j.                    \tag{3}
$$
For every pair the equality becomes an upper bound for the left side.

Choose one selected weight and write $\rho$ for its reciprocal. In the residue field of $v$, put $u_{ij}=\operatorname{res}(\rho U_{ij})\ne0$ for the selected pairs. We claim that
$$
 \sum_{ij\in E,\ a_{ij}=\ell} u_{ij}=0,\qquad
 \sum_{ij\in E,\ b_{ij}=\ell} u_{ij}=0                             \tag{4}
$$
at each depth $\ell$, counting an unordered edge once. Here is where the estimate with cuts enters.

In the $z$ list take a realized depth $\ell=v(\eta)$ with $\eta$ a difference. Group labels by $a_{ij}\ge\ell$ and subdivide by $a_{ij}>\ell$, using infinite self-depth. These are equivalence relations by the valuation inequality. For a subclass $D$ in a class $C$, every difference across $D$ has valuation at most $\ell$. Thus $|\eta|=O(d_z(D))$ in ordinary complex absolute value along the real parameter, because this comparison only uses the first coordinate. Also $|\rho|\sum |U_{ij}|=O(1)$. Our assumed failure gives
$$
                         \rho\,\eta\,F_z(D)\longrightarrow0 .
$$
The time order of this expression is strictly positive, or the expression vanishes identically. Hence its residue vanishes even for the refined valuation. In the cut sum every summand after the multiplication has value at least zero. The summands of value zero are exactly the selected edges with $a_{ij}=\ell$ crossing from $D$ to $C\setminus D$. It follows that
$$
         \sum_{\substack{ij\in E,\ i\in D\\ a_{ij}=\ell}}
                    u_{ij}\operatorname{res}(\eta/z_{ij})=0.
$$
Fix $i_0\in C$. Multiply this equation by the common value of $\operatorname{res}(z_{i i_0}/\eta)$ for $i\in D$, and sum over the subclasses of $C$. The two endpoint terms on each edge combine to $u_{ij}$. Sum over $C$ and repeat with $w$ to obtain (4). A whole-set subclass has no crossing terms and needs no test.

## 3. Why a cycle is impossible

Form a bipartite graph with one vertex for each realized $a$ on the left and one for each realized $b$ on the right. Each selected pair joins its two depths. Parallel edges are permitted. By (4) no vertex has degree one, so the graph contains a simple cycle, possibly of length two.

Traverse it giving the steps alternating signs, positive from left to right. The alternating sum of (3) is zero on the left because each vertex occurs with both signs. The $\gamma$ terms also cancel. At least one label greater than two occurs on the cycle, since there is only one pair $12$. Choose the least such label $j$. In its mass coordinate the edges bearing $j$ must occur equally often with each sign. Choose a positive $jh$ followed in cyclic order by a negative $jk$ with no intervening occurrence of $j$. We have $h\ne k$.

Project the values through the mass coordinate of $j$, retaining the time order. Denote this order-preserving projection by $\pi$. On the intervening path each edge has projected depth sum $2\pi(\gamma)$, since none bears $j$ and no smaller label other than 1 and 2 occurs. That path goes from a right vertex to a right vertex. Each two successive steps retain the projected right depth. Thus $\pi(b_{jh})=\pi(b_{jk})$, including the empty-path case. By (3) the two projected left depths also agree.

Take the third edge $hk$, whether selected or not. The valuation inequality gives $\pi(a_{hk})\ge\pi(a_{jh})$ and likewise for $b$. But $\pi(d_h)=\pi(d_k)=0$, so
$$
       2\pi(\gamma)\ \ge\ \pi(a_{hk}+b_{hk})
            \ \ge\ 2\pi(\gamma)+2\pi(d_j)>2\pi(\gamma).
$$
This contradiction proves the assertion at every mass vector admitting (2). For two labels the graph has only a single edge, which is already impossible.

## 4. The precise exceptional set

Let $\mathcal B$ consist of positive mass vectors approached by sequences of positive masses and configurations with the quotient tending to zero. It is relatively closed and semialgebraic by closure and projection, and invariant under common positive scaling. By Sections 2 and 3 no vector in $\mathcal B$ admits (2). Its complement has a uniform positive constant on every compact subset, since otherwise one could take a convergent sequence in that subset.

For algebraically independent masses, take $m_1,m_2$ as constants for the valuation and apply the monomial valuation to the others. This proves that $\mathcal B$ has no interior. More generally let $\sum a_i m_i=0$ be any real linear hyperplane meeting the open orthant. Relabel so that $a_1,a_2$ have opposite signs. Over the countable field generated by the coefficients and $\mathbb Q$, choose $m_1,m_3,\ldots,m_N$ algebraically independent in any relatively open patch, and determine $m_2$ from the relation. The same valuation with that coefficient field and $m_1$ held constant gives $\nu(m_2)=0$ because its constant term is $-a_1 m_1/a_2$. Thus $\mathcal B$ has no relative interior there either. For $N=2$ the conclusion follows directly.

For completeness, the Zariski closure $Y$ of $\mathcal B$ is proper because a semialgebraic set with empty interior satisfies a nontrivial polynomial equation. It contains no hyperplane of the stated type. Otherwise such a hyperplane would be an irreducible component of $Y$ and the part of $\mathcal B$ on it would be Zariski dense there, hence have relative interior by semialgebraicity. The ideal of $Y$ is homogeneous by scaling. Take finitely many nonzero homogeneous real generators $p_j$, put $d=\max \deg p_j$, and use
$$
             P(m)=\sum_j (\textstyle\sum_i m_i^2)^{d-\deg p_j}p_j(m)^2 .
$$
For an empty exceptional set take $P=1$. The real zero set on the positive orthant is exactly $Y$ there. Restriction to a hyperplane $m_2=\alpha m_1$, $\alpha>0$, followed by scaling gives the assertion about fixing any two masses.

## 5. A real check of the need for an exception

The choices $z=w=(-1,0,1)$, $r_{12}=r_{23}=1,\ r_{13}=-2$, $m=(1,1/4,1)$ give zero force at every vertex. All cut forces vanish while the right-hand sum is one. The negative root is essential to this example. This is a failure of the complex inequality, not a real Newtonian orbit.

For three positive masses one can be more precise. A failure even in the limiting sense implies that the reciprocal square roots of the masses, in some order, satisfy
$$
                 1/\sqrt{m_3}=1/\sqrt{m_1}+1/\sqrt{m_2}.             \tag{5}
$$
Indeed use only time order in the argument for (4). There must be at least two leading edges. Their depth graph with at most three edges has all selected pairs at the same two depths, since the two depths have fixed sum and no vertex is a leaf. If only two edges occur, the third side has at least those depths by the valuation inequality, hence is also selected. Both triples of leading differences therefore come from three distinct sites. The subclass balances in each coordinate imply that the three leading differences in that coordinate are proportional to the three signed leading weights in cyclic order. Thus the two lists of differences are proportional to each other. Choose scales so that the leading $z$ differences in cyclic order are $u,v,-u-v$, the $w$ differences are the same up to a common factor, and the lengths are proportional to $\epsilon_1 u,\epsilon_2 v,-\epsilon_3(u+v)$ with signs $\epsilon_i=\pm1$.

The $z$ balance gives
$$
      u^2:v^2:(u+v)^2=\epsilon_1 m_1m_2:\epsilon_2 m_2m_3:\epsilon_3 m_3m_1 .
$$
After a common complex scaling every leading difference is real or purely imaginary. Three nonzero such differences can sum to zero only when all three are on the same axis. Thus the three numbers $\sqrt{m_i m_j}$ have one equal to the sum of the other two, which is (5) up to relabeling. Conversely take signed differences of these three magnitudes summing to zero for $z=w$, and take the signed lengths equal to the differences in cyclic order. This gives exact zero forces. The three-body exceptional set is therefore exactly (5) and its permutations.
