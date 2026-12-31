# A path at a pole of a spatial distance curve is impossible

Consider the spatial Newtonian four-body problem with positive masses and constant inertia. Suppose the signed mutual distances have a one-dimensional complex algebraic closure. At no pole can the three maximal-order lengths be exactly the edges of a path.

This continues the calculation in [curve-path.md](curve-path.md). It uses the next-order interaction of inertia and potential, following the idea of [Mitra and Cao for a planar path, lines 10952–10976](https://github.com/am610/SAARI/blob/21839197f0655d19de8b1946da9b9667c884da37/manuscript/main.tex#L10952-L10976). The scalar computation below also controls the possible normal component of center velocity in three dimensions.

Write $u=q_2-q_1,\ d=q_3-q_2,\ v=q_4-q_3$. The normalized zero lengths are the path $12,23,34$. The center displacement is $w=d+a u+c v$ with
$$
 M_1=m_1+m_2,\quad M_2=m_3+m_4,\quad a=m_1/M_1,\quad c=m_4/M_2,\quad
 \mu_1=a m_2,\quad\mu_2=c m_3,\quad \nu=M_1 M_2/(M_1+M_2).
$$
Take $z$ the reciprocal of a maximal length. Use the moving frame, the physical derivative and the order with $\operatorname{ord}z=1$ from the earlier calculation. For a scalar with first term $C z^j$ and $j\ne0$ the first derivative starts with $\sigma j C z^j$, where $\sigma\ne0$. A subscript $j$ denotes a coefficient of order $j$. We recall the following necessary consequences from that calculation.

* Set $P=u^2,\ Q=v^2,\ l=r_{23}$. The limiting lengths of 12 and 34 are nonzero, with common frequency square $\Omega^2=M_1/(r_{12}^3)_0=M_2/(r_{34}^3)_0=-4\sigma^2$. We have $l\sim L z^{-\delta}$ where $\delta=4/5,\ L\ne0$. The first corrections to $P,Q$ have order $k=3\delta-2=2/5$.
* Write $U_{-2}$ for the initial nonzero leading coefficient of $u\cdot w$. Put $p=P_k,\ q=Q_k,\ \Delta=p/P_0-q/Q_0$. Then
$$
 \begin{split}
   \mu_1p+\mu_2q&=0,\\
   \sigma^2 k(k^2-4)p&=2m_3 L^{-3} U_{-2}(3\delta-6),\\
   -\sigma^2\big((k-2)^2-4\big)L^2/2
       &=\tfrac32\Omega^2 a U_{-2}\Delta .
 \end{split}                                                       \tag{1}
$$
* The scalar $Y=(a u+c v)\cdot w$ has leading term $-L^2 z^{-2\delta}/2$. The scalar $W=w^2$ is bounded by inertia. The leading frame matrix for inertial differentiation is skew with distinct eigenvalues $0,\pm\sigma$. Also $w'$ has order strictly greater than $-1$.

The exact center equation in this frame is
$$
              w''=-\frac{m_2m_3}{\nu l^3}d+O(z^2).
$$
As $d$ has order $-1$, the right side has order $3\delta-1>1$. If $w'$ has order $j<1$, then its leading coefficient is killed by the sum of the leading frame matrix and $j\sigma$ times the identity. Thus $j=0$ and that coefficient lies along the nonisotropic zero-eigenvalue axis. This is impossible. Indeed
$$
              W''=2(w')^2+2w\cdot w''
$$
has zero constant term and $w\cdot w''$ has positive order. It follows that $w'=O(z)$, so the velocity-square term has no effect through order $\delta$.

Now $w\cdot d=W-Y$ has leading term $L^2 z^{-2\delta}/2$. Write $S=m_2m_3/L$. The center equation gives
$$
               W''=-\frac{S}{\nu}z^\delta+o(z^\delta),
 \qquad (\mu_1P+\mu_2Q)_\delta=-\nu W_\delta
                 =\frac{S}{\sigma^2\delta^2}.
$$
The second equality uses the absence of any earlier nonconstant term in $W$, which follows from the first. Similarly the potential of the two binaries has coefficient $-S$ at $\delta$ because all remaining reciprocal lengths other than $1/l$ have order one. Therefore
$$
 V=\frac{m_1m_2}{r_{12}}+\frac{m_3m_4}{r_{34}}+
                        \frac{\Omega^2}{2}(\mu_1P+\mu_2Q)
\quad\text{satisfies}\quad
          \frac{V_\delta}{S}=-1-\frac2{\delta^2}=-\frac{33}{8}.
$$

But as a function of $P,Q$ with the prescribed signed branches, $V$ is stationary at $P_0,Q_0$. Since $\delta=2k$, the quadratic Taylor terms give
$$
 \frac{V_\delta}{S}
 =\frac{3\Omega^2}{8 S}\left(\frac{\mu_1 p^2}{P_0}
                                  +\frac{\mu_2 q^2}{Q_0}\right)
 =\frac{3\Omega^2\mu_1 p\Delta}{8S}
 =\frac{(3\delta-6)(4-(k-2)^2)}{4k(k^2-4)}=\frac{27}{32}.
$$
The penultimate equality uses (1), so arbitrary phases at the complex limit cancel. This contradicts the first value and rules out the path.
