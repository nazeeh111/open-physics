# Tied masses at a pair of adjacent maximal poles

In the setting of [the adjacent maximal pole calculation](adjacent-maximal.md), suppose $m_1=m_2$. Under this tie, the two edges $14,24$ cannot be the only edges of maximal order unless $m_3=m_1/4$. Thus the pole pattern is impossible in particular for four equal masses.

Use equations (1)–(8) and the notation of that calculation, assuming the exceptional identity $m_3=m_1/4$ fails. Its reductions up to (8) and the exclusion of the case where only 12 is a unit do not use the inequality of the first two masses. In (8), the case $\delta=2/3$ is already contradicted there, independently of the tie. Thus we may assume that $12,13,23$ are units, the order of $l=r_{34}$ is $-\delta$ with $2/3<\delta<1$, and $Y_0=H_0=0$.

Normalize $m_1=m_2=1$. Then $a=b=1/2$, $T=2+m_3$, $d=2/T$, $\mu_1=1/2$, $\mu_2=d m_3$. The two inner squared lengths $13,23$ are $Y+P/4\pm H$ and have the same limiting signed length, since both squares and inverse cubes agree at the limit. Put $\lambda=\lambda_0=-4\sigma^2$, $\theta=\theta_0$. The ratio
$$
 t=\theta/\lambda=\frac{2+m_3}{m_3\pm1/4}
$$
is real and either greater than one or less than $-8$. The two off-diagonal force coefficients $B,C$ in (2) are multiples of the difference of the inverse cubes, with
$$
               C=\frac{3\theta}{P_0}H+o(H).
$$
These estimates are valid also as identities with zero difference. The constant term $\lambda\ne0$ is guaranteed by the excluded mass ratio.

Put $j=2-2\delta\in(0,2/3)$, $X_*=X_{-2}\ne0$, $l\sim Lz^{-\delta}$. By the weaker edge identity,
$$
                V\sim V_* z^{-2\delta},\qquad V_*=-L^2/(2d).
$$
In fact $V''+\theta V$ has leading coefficient $(4\delta^2\sigma^2+\theta)V_*\ne0$ at this same order. The only possible term there on the right is $CX$. Indeed $w'=O(z)$ as in the cited argument, $v'=o(z^{-1})$, and all other terms in the product rule for $v\cdot w$ are higher order by (2). Hence
$$
 H\sim h z^j,\qquad
 (4\delta^2\sigma^2+\theta)V_*=3\theta h X_*/P_0,\qquad h\ne0.
 \tag{1}
$$

We detail the normal estimate needed at the next order. In the plane of $u,w$, write $v=A u+D w+\xi n$ for unit normal $n$. Gram inversion gives
$$
 A\sim(V_*/X_*)z^j,\qquad D=O(z^{2+j}),\qquad
 \xi=o(1).
$$
Here the bound on $D$ follows from $H=O(z^j)$, $P=O(1)$. The earlier projection estimates give $n\cdot u'=o(1)$, $n\cdot w'=O(z)$, and $n'$ has coefficients $O(z^3),o(z^2)$ on $u,w$. Thus $n'=o(z)$ and $n''=o(z)$. Alternatively the first of these estimates follows by differentiating $n\cdot u'$, since $B=o(1)$, $\xi=o(1)$, and $(zu')_0=-2\sigma u_*$. In particular the terms $n'\cdot v',n''\cdot v$ are $o(z^j)$, since $v,v'=O(z^{j-1})$ by the decomposition. Projecting (2) gives $\xi''+(\theta+o(1))\xi=o(z^j)$. An order in $(0,j]$ would violate $|\theta/\sigma^2|>4$. Consequently $\xi=o(z^j)$. The plane square must retain both of the terms involving $V$:
$$
               Y=Y_*z^{2j}+o(z^{2j}),\qquad
               Y_*=2h V_*/X_*-P_0 V_*^2/X_*^2 .
 \tag{2}
$$

In the projections of $u'$ on $u,w$, the first coefficient tends to $-2\sigma$. The second coefficient is $(2\sigma P_0/X_*)z^2+o(z^2)$, by $u'\cdot u\to0$. Thus
$$
 (u'\cdot v)_j=-2\sigma h+2\sigma P_0V_*/X_* ,
 \qquad
 (u'\cdot v')_j=-2\sigma(u\cdot v')_j
          -4\delta\sigma^2 P_0 V_*/X_* .
$$
The normal errors are smaller by $\xi=o(z^j)$. Here $(w\cdot v')_{-2\delta}=-2\delta\sigma V_*$ follows from the derivative of $V$ and $w'=O(z)$. At order $j$, the identity for $H''$ therefore has homogeneous left side
$$
 \big[(j+2)^2\sigma^2-2\theta\big]h
               -8(1-\delta)\sigma^2 P_0 V_*/X_* .
 \tag{3}
$$
The weak term on the right has order $3\delta-2$ with coefficient $m_4 X_*/L^3$. If $3\delta-2<j$ it would be unmatched. If $3\delta-2>j$, the left side must vanish. We examine this possibility and the equal-order case below.

Write
$$
 A_*:=\frac{P_0 V_*}{h X_*}=\frac{3t}{t-\delta^2},\qquad
 D_*=(4-2\delta)^2+8t-8(1-\delta)A_*.
$$
The coefficient in (3) is $\sigma^2 hD_*$. It is nonzero. For $t<-8$ all but the first term in $D_*$ are negative and their sum has greater magnitude. For $t>1$, we have $(1-\delta)A_*<3/(1+\delta)$, so
$$
 D_*>4(2-\delta)^2+8-\frac{24}{1+\delta}
 =\frac{4\delta(1-\delta)(2-\delta)}{1+\delta}>0.
$$
Thus $3\delta-2=j$, or $\delta=4/5=2j$, and
$$
                 \sigma^2 D_* h=m_4 X_*/L^3 .
$$
Putting $S_*=m_3m_4/L\ne0$, this gives
$$
 \mu_2 h V_*/X_*=-S_*/(2\sigma^2 D_*).
 \tag{4}
$$

As in the untied calculation, the equation for $W''$ has coefficient $-S_*/\mu_3$ at $\delta$ and no earlier term. Indeed $w'=O(z)$ and $w\cdot(w-dv)\sim L^2 z^{-2\delta}/2$. Consequently $W-W_0=O(z^\delta)$, and the same holds for $P-P_0$ by inertia and (2). The two constraints at $\delta$ are therefore
$$
 \mu_1P_\delta+\mu_2Y_* = S_*/(\sigma^2\delta^2),\qquad
 \lambda\mu_1 P_\delta+\theta\mu_2Y_*-
      3\mu_2\theta h^2/P_0=2S_* .
$$
The quadratic term comes from the expansion of the two reciprocal square roots at $P/4+Y\pm H$. Eliminating $P_\delta$ and dividing by $S_*$, the right side is $2+4/\delta^2>0$. But by (2) and (4) the left side is
$$
 -\frac{(4-4t)(2-A_*)+12t/A_*}{2D_*}
 =-\frac{2[(t-1)(t+2\delta^2)+(t-\delta^2)^2]}{(t-\delta^2)D_*}<0.
$$
Both factors of the denominator have the same sign, and the numerator in square brackets is positive in both allowed ranges of $t$. This contradiction removes the tied case claimed above.
