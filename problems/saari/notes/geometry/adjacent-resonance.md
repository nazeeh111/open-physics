# The exceptional adjacent pole and a hidden inner mode

**Proposed result.** Consider a real collision-free spatial Newtonian four-body motion with arbitrary positive masses, constant centered inertia, and a one-dimensional complex algebraic closure of its signed distances. Two adjacent edges cannot be the only maximal poles at a place of this curve. The [initial reduction](adjacent-maximal.md) and the [equal-endpoint calculation](tied-adjacent.md) leave exactly
$$
             m_3=m(ab)^{3/2},\qquad m=m_1+m_2,\quad
                    a=m_1/m,\quad b=m_2/m .
$$
We treat this last ratio here, including $a=b$. We use the notation and equations (1)–(2) of the initial reduction. In particular $u$ is the 12 separation, $v$ the displacement from its center to 3, $w$ the displacement from the center of 123 to 4, and $P,Y,W,H,X,V$ are their squares and pairings. The maximal poles are 14 and 24. Set $r=r_{12}$, $l=r_{34}$, $T=m+m_3$, $d=m/T$, $\mu_1=mab$, $\mu_2=d m_3$, $\mu_3=T m_4/(T+m_4)$ and $w_{34}=m_3m_4$. The positive potential is $U$. Orders are in the reciprocal maximal length $z$, with $\nu X=-2$.

## The only outstanding clock

Let $e$ be the largest order of any length, $h=z^\gamma$ the multiplier for derivatives in the moving orthogonal frame, and $\sigma=(hz'/z)_0$. If $2\gamma\ge3e$, all the scaled inverse cubes are bounded. The initial reduction then gives $2\gamma=3e$. At $e>0$ the two leading equations on the nondegenerate plane force either $(h^2\lambda)_0=0$, contradicting nonzero clock normalization, or the incompatible equations (3) and (6) there. Neither contradiction needs the excluded mass ratio.

At $e=0$ the only step needing further care is the possibility $\lambda_0=0$ with three inner units. Then the leading inverse cubes on 13 and 23 agree, $Y_0=0$ by the constant normal calculation, and the argument with $\zeta$ after (7) gives $r_{13,0}=r_{23,0}=-\sqrt{ab}\,r_{12,0}$. The 34 length has a pole. The three limiting inner terms in the potential now sum to zero, contrary to $U>0$. With $\lambda_0\ne0$ the untied calculation after (7) applies as written if $a\ne b$. For $a=b$ and $H_0=Y_0=0$, the nonzero $\lambda_0$ leaves just the plus sign giving $\theta_0/\lambda_0=(2+1/4)/(1/4+1/4)>1$ after $m_1=1$. The linked equal-endpoint proof uses precisely this inequality in that branch. The case of just one inner unit has $\lambda_0\ne0$ automatically and uses no mass restriction.

It remains to assume $2\gamma<3e$. The unbounded-force comparison preceding (3) in the initial reduction gives, with the actual signed branches,
$$
 \nu r=e>0,\qquad r_{13}/r,\ r_{23}/r\ \longrightarrow-\sqrt{ab}.
$$
Write $b_0=\nu l>-1$, $D_0=(a-b)/2$, $H/P=D_0+\chi$, $Y/P=y$. Then $\chi,y\to0$ and the two small squared lengths divided by $P$ are
$$
                         ab+y+2b\chi,\qquad ab+y-2a\chi.
$$
We have $\theta\sim-Tm r^{-3}/m_3$ and $B,C,\lambda=o(\theta)$. In particular $C/\theta$ is $\chi$ times an analytic unit of limiting value 3. Put $\epsilon=z^{3e-2\gamma}$, which tends to zero. Dots below denote $h$ times one physical derivative. All estimates are for Puiseux orders including the inertial derivative in the moving frame.

## Projecting away the stiff acceleration

In the basis $u,w,n$ with $n$ a unit normal write
$$
              v=A u+D w+\xi n,\qquad A_* =V/X,\qquad
              W=W_*+O(z^{2e}),\quad W_*=I/\mu_3>0 .
$$
The star on $A_*$ denotes the displayed ratio, not its residue. The $u,w$ Gram determinant has order $-4$, and direct projection gives
$$
 A=A_*+O(z^{2e+4}),\qquad D=(H-AP)/X=O(z^{2e+2}),\qquad
            Y=2A H-A^2P+D^2W+\xi^2 .                             \tag{10}
$$
Initially $A_*=O(z^\beta)$ with $\beta=2+\min(0,2b_0)>0$, using $2d V=W+d^2Y-l^2$. Also $\xi=o(z^e)$, and $h^2/l^3$ is bounded by the equation for $w$.

Differentiating $P$ twice in (2) gives $\dot u^2=O(z^{2e}/\epsilon)$. The remote contraction costs $1+2\gamma>2\gamma-e$. The coefficients of the plane projection of $\dot u$ are $O(1),O(z^{2e+2})$, from the products with $u,w$, so $n\cdot\dot u=O(z^e/\sqrt\epsilon)$. Consequently $h(u\cdot v'-u'\cdot v)=O(z^{2e}/\sqrt\epsilon)$. Differentiate this last mixed expression, using the order bound on $h'$ to remove the derivative of the prefactor. The exact equations give
$$
 \frac{h^2(u\cdot v''-u''\cdot v)}{h^2\theta P}
  =\frac C\theta+\left(\frac{\lambda}{\theta}-1\right)(D_0+\chi)
       -\frac B\theta y+
              E(1-dH/X)+O(z^{1+e}),\qquad E=\frac{m_4 X}{\theta P l^3}.     \tag{11}
$$
The left side is $O(\sqrt\epsilon)$. It follows that $E\to D_0$, hence
$$
                         e-2-3b_0\ge0,\qquad 1+e>\beta .
$$
The strict last inequality follows immediately for $e\ge2$ and for $e<2$ from $\beta\le(2+2e)/3$.

We need the following sharper bounds, also valid with any increased $\beta$ satisfying $\beta<1+e$ and $A_*=O(z^\beta)$:
$$
 \frac{\xi}{r}=O(z^\beta\sqrt\epsilon)+
       O(z^{1+e}\epsilon)+O(z^{2+2e}),\qquad
 C/\theta=A_*+o(z^\beta),\qquad
                         \chi=A_*/3+o(z^\beta).                   \tag{12}
$$
To verify the normal estimate, differentiate the decomposition (10) twice and use the normal component of the $v$ equation. The main coefficient of $\xi$ after multiplication by $h^2$ is $h^2\theta$, of order $-\nu\epsilon$. The term from $A u''$ in that coefficient is $h^2 A B=o(h^2\theta)$, and terms involving $h^2/l^3$ are bounded. The terms $h^2\xi''$ and $h^2(n\cdot n'')\xi$ are $O(\xi)$ since $h$ times differentiation never decreases order. The mixed derivative terms are bounded by $O(z^{\beta+e}/\sqrt\epsilon)$ and $O(z^{2e+1})$, using $\dot w=O(z^{-1})$. The remote acceleration costs $O(h^2z^2)$. Division by $h^2\theta r$ proves the estimate, including if a term is identically zero.

In particular $v=O(z^{\beta-1})$ by (10) and (12). The $w$ pairing of $h^2 v''$ is $O(z^{\beta-2})$. Dividing its equation by $h^2\theta X$, the force of 34 contributes $E P(W-dV)/X^2$, of order at least $2e+4+\min(0,\beta-2)$, and the remote force has order at least $3+3e$. Thus the error in $C/\theta-A_*$ is
$$
        O(\epsilon z^\beta)+O(z^{2e+4+\min(0,\beta-2)})+O(z^{3+3e}).
$$
This proves (12).

## The limiting value of the weak length

Let $U_c$ be the three-term inner potential. For $D_0\ne0$, $E\to D_0$ has already given $e=2+3b_0$. Taylor expansion using (10)–(12) gives
$$
        y=2D_0 A_*+o(z^\beta),\qquad
       U_c=\frac{m^2}{2r}(2D_0 A_*+o(z^\beta)).                  \tag{13}
$$
If $b_0<0$ then $\beta-e=-b_0>0$ so the whole potential tends to zero. If $b_0>0$, $A_*$ has order exactly two and $U_c$ has order $-3b_0$, too low for cancellation with the order $-b_0$ term of 34. Thus $b_0=0$ and $e=2$.

For $D_0=0$, we have $a=b=1/2$. Equations (10)–(12) give $y=O(z^{2\beta})$ and the left side of (11) improves to $O(z^\beta\sqrt\epsilon)$. Indeed the plane terms of $\dot u\cdot v$ are $O(P z^\beta)$ and its normal product is bounded by (12), while $h H'=O(P z^\beta)$. Hence
$$
        E=-2A_*/3+o(z^\beta),\qquad
        y=-A_*^2/3+o(z^{2\beta}),\qquad
        U_c=\frac{m^2}{2r}\left(-2A_*^2/3+o(z^{2\beta})\right).      \tag{14}
$$
Here the bracket for $U_c$ is $y-3\chi^2$ to the indicated order. Use
$$
     \frac{rU_c}{m^2}=ab\left[1-a(1+(y+2b\chi)/(ab))^{-1/2}
                                 -b(1+(y-2a\chi)/(ab))^{-1/2}\right].
$$
For $b_0\ne0$ the order of $A_*$ is exactly $\beta$. Consequently $e=2+3b_0+\beta$. If $b_0<0$ then $2\beta-e=-b_0>0$, and if $b_0>0$ then $2\beta-e=-3b_0$. Both alternatives fail just as in (13). Thus $b_0=0$ and $e\ge4$. If $V$ tends to zero, $e>4$ by (14). Repeat the estimates with $\beta=\min(\nu A_*,e-2)$, which is greater than two and less than $1+e$. The first identity of (14) gives $\beta=e-2$ and then $U_c\to0$. The same limit holds if $V$ tends to zero in (13).

Write $L$ for the limiting signed value of $l$. If $V\to0$ then $L^2=W_*$ and $U=w_{34}/L$. This contradicts the following estimate on the real orbit from weighted convexity:
$$
       \frac{U\sqrt{W_*}}{w_{34}}
           \ \ge\ \frac{(\sum_{i<j}m_i m_j)^{3/2}}
                        {\sqrt{Tm_4}\,m_3m_4}
            \ >\ T/m_3 .
$$
Thus $A_*$ has order exactly two. Write $k=1$ for $D_0\ne0$ and $k=2$ for $D_0=0$. We have proved $e=2k$ and $\beta=2$ in both cases.

## The surviving scale is fixed by the radial equation

Put $\Gamma=\lambda-B A_*$. The expansions above give
$$
\begin{array}{c|ccc}
 &\Gamma&\lambda/\Gamma & B/\Gamma\\ \hline
 k=1 &\sim m r^{-3}D_0 A_* /(ab)&\to 1 &\to-1/D_0\\
 k=2 &\sim-4 m r^{-3} A_*^2/3 &\to 4 &\sim 3/A_*
\end{array}                                                       \tag{15}
$$
In particular $\nu\Gamma=-2e$ and $\mu_1 P\Gamma\sim U_c$. For the second row $\lambda/(m r^{-3})$ begins with $6y-30\chi^2$, and $B/(m r^{-3})$ with $-12\chi$. These coefficients are useful because the leading terms partly cancel.

Pair the $u$ equation with $w$. Since $h^2 u''\cdot w=O(z^{-2})$ and $X$ has order $-2$, $h^2\Gamma$ is bounded. Thus $\gamma\ge e$. If $\gamma>e$, the leading acceleration operator kills both $u_*,w_*$, since $v=O(z)$ and $h^2B=O(z^{2\gamma-2e-2})$ even in the second row. That is impossible. Hence $\gamma=e$, and (10)–(12) show that $h^2 B(v-A_*u)=o(z^{-1})$. The two null lines obey equation (3) of the initial reduction. In particular $\sigma\ne0$, and for $s=1$ or $1+e$ the skew frame coefficient on $w_*$ is $s\sigma$ and on $u_*$ is $-s\sigma$.

Here $\epsilon=z^e$, so $n\cdot\dot u=O(r)$ by differentiating $P$ twice and using (15), (10)–(14). The plane projection of $\dot u$ has coefficients
$$
  -(1+s)\sigma+o(1),\qquad ((e+1+s)\sigma+o(1))P/X ,
$$
using its pairings with $u,w$. Thus $\dot u\cdot v/P$ tends to $-(1+s)\sigma D_0$ in the first row, and equals $(e+2(1+s)/3)\sigma A_*+o(A_*)$ in the second. In the latter assertion the normal product is $o(P A_*)$ by (12). Combining the two rows yields
$$
           \frac{h u'\cdot u''}{\Gamma P}
                  \ \longrightarrow\ [-e+k(1+s)]\sigma .
$$
On the other hand $P'''=2(u\cdot u'')'+4u'\cdot u''$. Both $hP'''$ and $h(u\cdot u'')'$ have zero constant coefficients. For the first, the third leading multiplier contains $2e-2\gamma=0$. For the second, $u\cdot u''$ is bounded by (15). Therefore $s=1$.

It follows that $w'=O(z^{-1})$. In fact $w''=O(z^{-1})$ by (2) because $l$ is a unit. If $w'$ had order $j<-1$, the first coefficient of $h w''$ at $j$ would be obtained by applying $j\sigma+S$ to a nonzero vector, where the skew matrix $S$ has eigenvalues $0,\pm\sigma$. This is invertible at that order.

## The first exterior correction

The normalized scalar time now has $z'/z\sim \sigma z^{-e}$. Integrate the reciprocal of $z'$ to obtain a local physical time $t$ vanishing at this place. It has order $e$. It suffices to use Puiseux expansions in $t$ for the scalar products, with no single-valued orientation assumption. In the following formulas $O(z^2)$ refers to the original length parameter, equivalently $O(t^{2/e})$.

We record the accuracy needed from the preceding estimates. With $\gamma=e$ and $\beta=2$, (12) and its displayed error give
$$
 \chi=A_*/3+O(z^4),\qquad \xi/r=O(z^{2+e/2}),\qquad
 y=\begin{cases}2D_0 A_*+O(z^4),& k=1,\\
                -A_*^2/3+O(z^6),&k=2.
   \end{cases}
$$
The left side of (11) is now $O(z^e)$ in the first row and $O(z^{e+2})$ in the second, by $n\cdot\dot u=O(r)$ and (10). Consequently $E=D_0+O(z^2)$ or $E=-2A_*/3+O(z^4)$ respectively. These estimates make the expansions (13)–(15) accurate to relative order two. Substituting $E=m_4 X/(\theta r^2 l^3)$ and $V=(W-l^2+d^2Y)/(2d)$ gives
$$
 \begin{split}
 r X^k &= c_k V^{k-1} l^3(1+O(z^2)),\\
 U_c &= -\frac{w_{34}(W_*-l^2)}{2k l^3}+O(z^2),\qquad
      \mu_1 P\Gamma=U_c+O(z^2),\\
 X''&=-\Gamma X(1+O(z^2)).
 \end{split}                                                     \tag{16}
$$
Here $c_1=-D_0 Tm/(m_3m_4)$ and $c_2=2Tm/(3m_3m_4)$. For the last line, $u'\cdot w'=O(z^{-e-2})$ and $u\cdot w''=O(z^{-2})$, whereas the main term has order $-2e-2$. The positive powers used to control errors do not discard a possible fractional correction below order one.

Write $F=m_1m_4/r_{14}+m_2m_4/r_{24}$. It has *exact* order one because the two leading squares have negative real ratio by inertia and therefore the two leading signed reciprocals cannot cancel. The potential now reads
$$
         U=w_{34}\frac{(2k+1)l^2-W_*}{2k l^3}+F+O(z^2).           \tag{17}
$$
The derivative of the rational expression at $L$ is nonzero. Otherwise $L^2/W_*=3/(2k+1)$, giving $U\sqrt{W_*}/w_{34}$ of magnitude $1$ at $k=1$ or $5^{3/2}/(6\sqrt3)$ at $k=2$. These contradict the preceding real lower bound, since $T/m_3=9$ in the second case. Thus $l-L$ has order precisely one.

A second identity comes from $w'^2$. Its derivative is bounded, since $W'=O(z^e)$, $v=O(z)$ and $w'=O(z^{-1})$ in the $w$ equation. Thus $w'^2$ is constant modulo $O(z^2)$. The exact force projected onto $w$ gives
$$
 -\mu_3 w\cdot w''=
        \frac{w_{34}(W_*+l^2)}{2l^3}+\frac12 F+O(z^2).
$$
For the two remote edges use $2 w\cdot(w-x_i)=W+r_{i4}^2-x_i^2$ with $x_i$ the inner positions relative to their center, whose squares have order at least $2e$. Combining with inertia, (17), and $Y''=O(z^2)$ yields
$$
 \mu_3 w'^2=-\frac{\mu_1}2 P''+\frac U2+
        w_{34}\frac{(2k+1)W_*-l^2}{4k l^3}+O(z^2).                 \tag{18}
$$
The second derivative of $P$ contributes at the very order being tested.

## The two incompatible ratios

Put $s=1/k,\ j=1/e=s/2$ for the rest of the calculation and let $r\sim R t$. Then $X\sim X_0 t^{-s}$ with $X_0\ne0$, and (16) gives
$$
            \mu_1 R^2=\frac{k}{2(k+1)}
                        \frac{w_{34}(W_*-L^2)}{L^3}.
$$
For the first relative correction of order $\alpha\le j$ write the coefficients of $r,l,V,X$ as $p,\eta,v_1,b_1$ respectively, so for example $r=Rt(1+p t^\alpha+o(t^\alpha))$. Equations (1) and (16) give
$$
 \begin{split}
    v_1&=-\frac{2L^2}{W_*-L^2}\eta,\qquad
    k b_1=-p+(k-1)v_1+3\eta,\\
    \alpha(\alpha-1-2s)b_1&=s(s+1)(v_1-3\eta-2p).
 \end{split}                                                     \tag{19}
$$
The last comparison uses the second derivative of $X$ and $\Gamma=U_c/(\mu_1P)$ to the required order. At $\alpha<j$ one has $\eta=0$ and the two multipliers of $p$ have opposite signs, so $p=b_1=0$. Thus we may take $\alpha=j$ with $\eta\ne0$. At that order (18) requires
$$
     0=-\mu_1 R^2(2+j)(1+j)p+
                    \frac{w_{34}(L^2-3(2k+1)W_*)}{4k L^3}\eta .
$$
Substitute (19). The required ratio $L^2/W_*$ is $23/7$ for $k=1$ and $177/55$ for $k=2$. Both are greater than three and (17) gives $|U\sqrt{W_*}/w_{34}|<1$ for each. This is the final contradiction. See [the exact replay](check_adjacent_resonance.py) for the expansion and elimination arithmetic.
