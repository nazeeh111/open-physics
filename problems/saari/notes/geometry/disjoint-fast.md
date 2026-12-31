# Fast motion with disjoint homogeneous zeros

Use equations (1)–(6) of [the disjoint-pair calculation](surface-disjoint.md). The reductions up to the exceptional linear square and the argument when $F_0$ is polynomial there use only positive masses. Here we remove all mass restrictions from that last fast case.

Let $q=P_0$ be the exceptional nonconstant linear square. The four leading crossing squares are
$$
          s_{ij}=2(\alpha_i X AD+\beta_j Y BD+\alpha_i\beta_j R AB).
$$
Here $A,B,D$ are affine in the scaled time, initially one, and at least two of $X,Y,R$ are nonzero. The projective ratios cannot be stationary, by the fast affine argument following (2) of the linked note. The potential $F_0=\sum w_{ij}/\sqrt{s_{ij}}$ extends along every path avoiding the root of $q$. Group the $s_{ij}$ by proportionality as polynomials in time. Each group either cancels reciprocally or has common polynomial proportional to $1,q$ or $q^2$. This is the pole and square-class argument preceding (3) of that note. Two distinct cancelling pairs cannot occur since both fix their initial ratios and each pair has nonzero weighted square sum. Inertia would fix their relative scale, leaving only a finite projective set. A cancelling triple forces all four polynomials proportional by inertia.

## No squared factor or cancelling pair

No **uncancelled** group can have polynomial $q^2$. Indeed in equation (5) of the linked note make $P=x^2$ the independent variable. The order-one term in $\mathcal B$ involving the spectators is $-2F_0 x^3/w_{12}$, and a $q^2$ group contributes a nonzero multiple of $x$ to it. By (6) its third $P$ derivative multiplied by the nonzero constant $(q')^2$ gives an $x^{-5}$ term. The terms without spectators start at power $x^3$, and the right side of (5) gives no $x^{-5}$ at order one. This argument uses the total coefficient of the group and needs no prior row or column assumption.

Suppose there is a cancelling pair. The other two squares must be nonproportional, since the weighted initial square sum of a cancelling pair is nonzero. Thus one remaining square is constant and the other is proportional to $q$. Write $s_{ij}=\kappa s_{kl}$ for the pair with $\kappa=(m_i m_j/(m_k m_l))^2>0$. After division by $2ABD$ this gives
$$
 (\alpha_i-\kappa\alpha_k)X/B+
 (\beta_j-\kappa\beta_l)Y/A+
 (\alpha_i\beta_j-\kappa\alpha_k\beta_l)R/D=0.                 \tag{10}
$$
At most one parenthesized coefficient is zero, by the opposite signs in each offset list. If any pairing vanishes identically, (10) at the initial time fixes the projective ratio of the other two, impossible. If all three coefficients and pairings are nonzero, separation of poles of the reciprocal affine functions gives $A=B=D$, again impossible. Thus all three pairings are nonzero and exactly one coefficient vanishes.

In a row this forces $\kappa=1,A=D$ by (10). The two uncancelled entries in the other row are then of the form $A(c_1 A+c_2 B)$ with $c_1\ne0$ and two column choices of $c_2$. If $A$ varies neither entry can be constant. If $A$ is constant, a coefficient $c_2$ can vanish only when $Y+\alpha_k R=0$ for the other row $k$. Cancellation in the first row already requires $Y+\alpha_i R=0$. Thus again neither entry is constant. The column case follows by interchange.

For opposite corners the third parenthesis vanishes, forcing $A=B$. The other entries have form $A(c_1 A+c_2 D)$ with $c_1\ne0$. If $A$ varies neither is constant. Otherwise $D$ varies. Put $\alpha_k=-u\alpha_i,\ \beta_l=-v\beta_j$ with $u,v>0$. The weight ratio $m_i m_j/(m_km_l)$ is $uv$, hence the third parenthesis vanishes exactly when $uv=1$ and $\kappa=1$. Equation (10) implies $\alpha_i X/(\beta_j Y)=-(1+v)/(1+u)<0$. Changing just one of the indices makes the two summands in $c_2$ positive real multiples of each other. Thus neither entry is constant. This excludes every cancelling pair.

## The two groups that remain

All four squares are affine, each either constant or proportional to $q$. Each of the two groups has zero weighted square sum by inertia. Thus each has two members. Row and column groupings are ruled out by the two-order calculation (5)–(6) in the linked note.

Suppose the groups are diagonals. If $X,Y,R$ are all nonzero, then $AD,BD,AB$ are affine by inverting the three independent arrays in the display for $s_{ij}$. Thus just one of $A,B,D$ varies. If $D$ varies, the weighted sum along either diagonal has the form $c_1 D+c_2$ with $c_2\ne0$ since both products of offsets have the same sign. If just $A$ varies, the constant diagonal requires $X+\beta_j R=0$ in both columns, impossible. The case of $B$ is identical with the roles exchanged.

If one pairing vanishes, the other two are projectively independent. The vanishing weighted sum along a diagonal must annihilate both coefficients separately. The coefficient of $R$ cannot vanish since both products of offsets have the same sign. Thus $R=0$. The null vectors $u_*,v_*$ are parallel, and $D$ divides every square. The constant diagonal forces $D=1$. In the variable $P=x^2$ the varying diagonal gives $s_{ij}=t_{ij}x^2$ at leading order, with negative real ratio of its two $t_{ij}$.

At $P=0$, $d_{ij,0}=w_*$ for either varying entry. Indeed $\alpha_i u_0+\beta_j v_0$ is on the common null line and perpendicular to $w_*$ there. Neither $u_0$ nor $v_0$ can vanish there, since vanishing of one would force both to vanish and kill the constant diagonal. Define
$$
 G_A=-\sum_{\rm varying}
   w_{ij}\alpha_i u_0(0)\cdot w_*/t_{ij}^{3/2},\qquad
 G_B=-\sum_{\rm varying}
   w_{ij}\beta_j v_0(0)\cdot w_*/t_{ij}^{3/2}.
$$
The roots use the local signed branches. Then $G_A=-G_B\ne0$ because the terms in $G_A$ have nonzero purely imaginary ratio. These are the two coefficients of $x^{-3}$ in the leading contractions.

The comparison (5) now uses **both** contractions. Use $a=M_A,\ b=M_B/\rho^3,\ \rho=w_{34}/w_{12}$ and $c=q'$. The right side at order $z^{1+p} x^{-5}$ is
$$
          3(G_A/\mu_A-G_B/(\rho^2\mu_B)).
$$
It comes from differentiating the contractions. The terms linear in $x$ at order $p$ in the positions are $4a u_0(0)x/c^2,-4b v_0(0)x/c^2,0$ by (6). Thus the coefficient of $x^{-2}$ in $F_p$ is $4(aG_A-bG_B)/c^2$. Earlier polynomial corrections give only odd powers in the varying reciprocals. Taking the three derivatives as in the linked calculation gives the left side $-3(aG_A-bG_B)/w_{12}$, the negative of the right side. Since $G_A=-G_B\ne0$ and all mass factors are positive, this is impossible. The exceptional linear square is excluded for all positive masses.
