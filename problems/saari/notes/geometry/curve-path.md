# A necessary pole ratio for an algebraic distance curve

**Claim.** In the setting of [the two-zero curve calculation](curve-two.md), suppose exactly the lengths $12,23,34$ have zero normalized limit. These edges form a path. Then the physical lengths $12,34$ tend to nonzero constants and $23$ has pole order exactly four fifths of the maximal pole order. In particular the maximal pole order, measured in a local uniformizer, is divisible by five.

Set $u=q_2-q_1$, $d=q_3-q_2$, $v=q_4-q_3$, and let $w$ be the displacement of the center of 34 from that of 12. Write
$$
  M_1=m_1+m_2,\quad M_2=m_3+m_4,\quad
  a=m_1/M_1,\quad c=m_4/M_2,\qquad w=d+a u+c v.
$$
Here and below the asterisk denotes the leading vector after multiplication by $z$, a reciprocal maximal length. The three vectors $u_*,d_*,v_*$ are null, with $u_*\cdot d_*$ and $v_*\cdot d_*$ nonzero. The [full-rank restriction](curve-rank.md) excludes rank three, since the graph of the three nonzero normalized lengths is itself a path. Thus the three vectors lie in a nondegenerate plane, where the only two null directions are those of $u_*$ and $d_*$. Consequently $v_*$ is parallel to $u_*$. The inertia equation gives $w_*^2=0$, whence
$$
                a u_*+c v_*=0,\qquad w_*=d_* .
$$

Use the matrices and time factor from [the two-zero argument](curve-two.md). The coefficients $h^2/r_{ij}^3$ on these three edges are bounded. Indeed the equations for $u,v$ separate the null directions of $u_*,d_*$ and $v_*,d_*$, respectively, and all other terms have positive order after rescaling. Writing $k_{ij}$ for these leading coefficients gives
$$
       D u_*=-M_1k_{12}u_*+m_3k_{23}d_*,
   \qquad
       D v_*=-M_2k_{34}v_*+m_2k_{23}d_*.
$$
The relation between $u_*,v_*$ forces $k_{23}=0$ and $M_1k_{12}=M_2k_{34}=\omega^2$. Now $D w_*=0$ since intercluster acceleration uses only crossing forces. If $\omega^2=0$, $D$ would annihilate the whole plane, giving $h=1$ and vanishing of all inverse cubes, impossible by the nonzero potential. If $h\to0$, the leading reciprocal terms of $12$ and $34$ would have to cancel by the potential, forcing their ratio to be negative real. This contradicts the positive real ratio of their cubes. Thus $h=1$ and $r_{12},r_{34}$ are units. The length $l=r_{23}$ has a pole of order $\delta_0\in(0,1)$ with $\nu(z)=1$.

Because $D$ has different eigenvalues on the two nonorthogonal vectors $u_*,d_*$, it is not symmetric, so $\sigma\ne0$. Here $D=(S-\sigma\mathrm{Id})^2$ has a kernel. The skew matrix $S$ therefore has eigenvalues $\sigma,-\sigma,0$, each simple. Its zero-eigenvalue line is nonisotropic, so $u_*$ cannot belong to it. Consequently
$$
 \omega^2=-4\sigma^2,\qquad
 (z\nabla u)_0=-2\sigma u_*,\quad
 (z\nabla v)_0=-2\sigma v_*,\quad
 (z\nabla w)_0=(z\nabla d)_0=0.
$$
For any scalar with nonzero order $j$ and leading coefficient $A$, time differentiation gives leading coefficient $j\sigma A$ at order $j$. The same rule gives zero at order zero for a unit. All primes below denote physical derivatives.

Set $P=u^2$, $Q=v^2$, $U=u\cdot w$, $V=v\cdot w$, $g=l^{-3}$ and $k=3\delta_0-2$. Let $U_*,V_*$ denote the coefficients of $z^{-2}$ in these two scalar products, so $V_*=-(a/c)U_*$. Put $g_*$ equal to the coefficient of $z^{3\delta_0}$. The radial equation gives
$$
 \begin{split}
 P'''-2 M_1(1/r_{12})'
 &=2m_3\left[g'(u\cdot d)+g(u\cdot d'+3u'\cdot d)\right]+O(z)\\
 &=2m_3 g_* U_*\sigma(3\delta_0-6) z^k+o(z^k).
 \end{split}
$$
The analogous formula for $Q$ replaces $m_3,U_*$ by $m_2,V_*$. The three remote forces have order at least two in the vector equations, giving the stated error. The nonzero leading right side and the bounded left side with zero constant coefficient force $0<k<1$. The coefficient multiplying a first correction of order $j>0$ on the left is $\sigma^3j(j^2-4)$, nonzero for $0<j\le k$. Thus $P-P_0,Q-Q_0$ have order exactly $k$ and
$$
        \frac{Q_k}{P_k}=\frac{m_2 V_*}{m_3 U_*}
                      =-\frac{a m_2}{c m_3}.
$$
In particular $P_k/P_0\ne Q_k/Q_0$ since $Q_0/P_0$ has positive real cube.

Write $Y=aU+cV$. The vector equations have
$$
 u''=-M_1 r_{12}^{-3} u+O(z^{-1+3\delta_0}),\quad
 v''=-M_2 r_{34}^{-3} v+O(z^{-1+3\delta_0}),\quad
 w''=O(z^{-1+3\delta_0}).
$$
The orders of these errors are preserved under further differentiation. We claim $u'\cdot w'$ and $v'\cdot w'$ have order greater than $-2+k$. Indeed $B=u\cdot w'$ has order greater than $-2$ and satisfies
$$
           B''+M_1 r_{12}^{-3} B=O(z^{-2+3\delta_0}).
$$
The leading coefficient on an order $j$ term of $B$ is $\sigma^2(j^2-4)$. This excludes every first order in $(-2,-2+k]$. Differentiating $B$ proves the claim, and the other edge is identical.

Combining the equations for $U,V$ therefore gives
$$
 Y''+\omega^2 Y=
      \frac32\omega^2 a U_*
            (P_k/P_0-Q_k/Q_0)z^{-2+k}+o(z^{-2+k}) .
$$
Since $Y$ has order greater than $-2$, the same coefficient test shows $\nu(Y)=-2+k$.

Finally $R=u\cdot v$ has order greater than $-2$, as do $u'\cdot v$ and $u\cdot v'$, by the parallel null directions. In the third derivative of $R$ one can thus replace both binary force coefficients by $\omega^2$ with error $o(z^{-2+k})$, also for differentiated coefficients. This gives
$$
                         R'''+4\omega^2 R'=o(z^{-2+k}).
$$
The coefficient test now uses $\sigma^3 j(j^2-16)$, nonzero on $(-2,-2+k]$. Hence $\nu(R)>-2+k$. The physical $w^2$ is bounded by the exact inertia identity and bounded $P,Q$. From
$$
             l^2=w^2-2Y+a^2P+c^2Q+2acR
$$
we obtain $-2\delta_0=-2+k=3\delta_0-4$. This proves the necessary ratio. It does not show that such a pole is realized.
