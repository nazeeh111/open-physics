# Excluding the star at a pole of a spatial four-body distance curve

This argument concerns Newtonian positive masses in three dimensions and constant scalar inertia. It uses the one-dimensional reduced phase field and the leading full-rank calculation in [curve-rank.md](curve-rank.md). It does not assume a single-valued continuation of the physical coordinates.

**Claim.** At a pole of a signed distance curve, it is impossible for the three lengths of one triangle to have common maximal pole order and for the three complementary lengths to have strictly smaller pole order. In fact in this situation the three normalized edge vectors from the fourth body have nonsingular Gram matrix, since all three limiting squares vanish but all three pairwise products are nonzero. This eliminates the entire triangle alternative of the full-rank calculation, including its exceptional mass ratios.

## Clock and linear identities

Call the center of the complementary star body 0. Use physical time derivative $\delta$, with gravity normalized to one. Write $I$ for scalar inertia and $U$ for the positive potential. We need two consequences of the leading calculation. The drift of the reciprocal pole scale is nonzero at its leading order. If its logarithmic derivative has negative order, there is a local finite time coordinate $t$, up to constant rescaling, with $\delta=v^{-1}\partial_t$. If the order is zero there is a coordinate with $\delta=\sigma t\partial_t$. Here $v,\sigma$ are nonzero constants. Indeed in the first case integrate the time differential, which has no residue and vanishes to nonnegative order in a uniformizer. In the second case integrate its simple-pole part separately and exponentiate. All reduced functions have convergent expansions on a discrete rational lattice of powers of $t$, after finite base change. In the second case choose $t$ of the same order as the reciprocal maximal length.

Use a fixed real orthonormal basis of centered mass labels for the moment. With the centered mass-weighted position matrix $X$, the force operator $A$ is given by $\delta^2 X=-XA$, and the scalar Gram data are
$$
 P=X^T X,\qquad J=X^T\delta X-(\delta X)^TX.
$$
These are reduced functions. The equations below are identities in that field, regardless of whether the physical positions themselves have Puiseux expansions. In any **constant** basis, write $\{B,Q\}=B^TQ+QB$ and $[B,Q]=B^TQ-QB$. Then
$$
 \delta J=[A,P],\qquad
 \delta^3P+\{\delta A,P\}+2\{A,\delta P\}+[A,J]=0.
 \tag{1}
$$
The operator transforms by similarity, the Gram data by congruence. These identities follow by differentiating twice and three times.

First suppose the clock is finite. Write the pole order of a maximal length as $d/2>0$ in $t$ and set
$$
 k=d+1,\qquad c=d(d+2)/4,\qquad R=9+2/c,\qquad
 B=v^2t^2 A,\quad Q=t^d P/C,\quad H=v t^k J/C,
$$
where $C\ne0$ is a complex normalization. The leading calculation gives a common nonzero coefficient of the three star inverse cubes in $v^2t^2 A$, the three star lengths of order $2/3$, and equal outer masses. Normalize the outer masses to one by changing the units of mass and time. The central mass is $m=3/(R-1)$. In the splitting of the real label space into the two-dimensional space of centered outer labels and its orthogonal line,
$$
 B_0=\operatorname{diag}(-c,-c,-Rc).
$$
For clarity, the exponent in the leading calculation there is $\gamma=2/d$, so the root ratio $9+2\gamma^2/(1+\gamma)$ is $R$. The two indicial roots on the low plane are $-d/2,1+d/2$. In the logarithmic case put instead
$$
 k=2,\quad c=1,\quad R=9,\quad B=A/\sigma^2,\quad
 Q=t^2P/C,\quad H=t^2J/(\sigma C).
$$
Then the same leading operator holds and the outer masses need not yet be equal.

In both cases the series $Q,H,B$ have nonnegative orders by the normalized first derivative bounds in the leading calculation. For a positive order $j$ set $w=j-k$. With $\chi=1$ for the finite clock and $\chi=0$ for the logarithmic clock, substitution in (1) gives the exact coefficient equations
$$
 \begin{split}
 w H_j&=\sum_{a+b=j}[B_a,Q_b],\\
 0&=w(w^2-\chi)Q_j+
  \sum_{a+b=j}\big((2w-a)\{B_a,Q_b\}+[B_a,H_b]\big).
 \end{split} \tag{2}
$$
In particular $H_0=-[B_0,Q_0]/k$. In the orthonormal splitting,
$$
 Q_0=\begin{pmatrix}nn^T&u\\u^T&0\end{pmatrix},\qquad n^T n=0,\quad n\ne0 .
 \tag{3}
$$
Indeed the high line maps to a null line, and the low plane maps to a plane with rank-one Gram restriction, as in the full-rank calculation. Its trace must vanish. Invertibility gives $n^Tu\ne0$.

Here is a useful inversion of (2) for an order at which all lower forcing terms vanish. Write
$$
 s=w/k,\qquad B_j=\begin{pmatrix}D&b\\ b^T&e\end{pmatrix},\qquad
 Q_j=\begin{pmatrix}T&q\\q^T&p\end{pmatrix}.
$$
For $-1<s<0$ one gets
$$
 \begin{split}
 k^2T&=-\frac{Dnn^T+nn^TD}{s(s+1)}-\frac{bu^T+ub^T}{s(s-1)},\\
 k^2q&=-\frac{Du}{(s+1)(s+2)}-\frac{nn^Tb}{(s-1)(s+2)}
              -\frac{eu}{(s+1)(s-2)},\\
 k^2p&=-\frac{2b^Tu}{s(s+3)}.
 \end{split} \tag{4}
$$
To check this directly, eliminate $H_j$ by the first equation. The factors multiplying a low-low, high-high, or low-high entry of $Q_j$ are, respectively,
$$
 w(w^2-k^2),\quad w(w^2-9k^2),\quad
 (w^2-k^2)(w^2-4k^2)/w .
$$
Here $4c+\chi=k^2$, $(R-1)c=2k^2$. Substitute (3) and $H_0$. This derivation also works when $0<s<1$.

## Equal outer masses and a finite clock

Write $\zeta=e^{2\pi i/3}$, and index the outer bodies by $i=0,1,2$ modulo three, independently of the name for the central body. Use a constant complex basis in which the three star edge directions and the label metric are
$$
 p_i=(\zeta^i,\zeta^{-i},1)^T,\qquad
 G=\tfrac13\begin{pmatrix}0&1&0\\1&0&0\\0&0&R\end{pmatrix}.
$$
Their mutual pairings are $\mathbf1_{i=j}+1/m$, as required. The first two axes are null coordinates on the low plane. Exchanging them and relabeling the outer bodies if needed, choose $C$ so (3) and the three leading zero squares give
$$
 Q_0=\begin{pmatrix}1&0&0\\0&0&-1/2\\0&-1/2&0\end{pmatrix}.
$$
In this basis $\operatorname{tr}(G^{-1}Q)=6Q_{12}+3Q_{33}/R$.

Use the Fourier convention $f_i=f^0+f^+\zeta^i+f^-\zeta^{-i}$, with exponents understood modulo 3. If the star lengths are $r_i$, write
$$
 1/r_i=\alpha t^{-2/3}\epsilon_i f_i^{1/3},\qquad
 f_i(0)=1,\quad \alpha^3=-c/(m v^2).
$$
The phases $\epsilon_i$ can be taken to be either $\zeta^i$ or $\zeta^{-i}$, since their sum is zero by the potential. The force from these lengths is
$$
 B_{\rm star}=-c\begin{pmatrix}
 f^0&f^+&R f^-\\ f^-&f^0&R f^+\\ f^+&f^-&R f^0
 \end{pmatrix}.
 \tag{5}
$$
Write $W=2/3+d/2$. The other force terms first enter at order $3W$, and
$$
 p_i^T Q p_i=(C\alpha^2)^{-1} t^{2W}\epsilon_i f_i^{-2/3}.
 \tag{6}
$$
The complementary edge opposite outer index $i$ is represented by $p_{i+1}-p_{i-1}$. Its normalized squared length is $-3\zeta^{-i}g_i$, where
$$
 g_i=Q_{11}-2Q_{12}\zeta^i+Q_{22}\zeta^{-i}.
$$
Thus its reciprocal length is $\beta t^{d/2}\eta_i g_i^{-1/2}$, where $\beta^2=-1/(3C)$ and $\eta_i=\pm\zeta^{-i}$ independently. The potential identity is
$$
 \sum_i\epsilon_i f_i^{1/3}+h t^W\sum_i\eta_i g_i^{-1/2}
       =\frac{U}{m\alpha}t^{2/3},\qquad h=\frac{\beta}{m\alpha}\ne0 .
 \tag{7}
$$

We first determine the possible lowest exponents. Define the three coefficients of the left hand side of (6), in Fourier order $-,+,0$, by
$$
 \mathcal P(Q)=(Q_{11}+2Q_{23},\ Q_{22}+2Q_{13},\ 2Q_{12}+Q_{33}).
$$
If all lower forcing terms vanish, for $0<j<k$ the effect of unit coefficients of $(f^0_j,f^+_j,f^-_j)$ in (2) and (5) is diagonal up to a permutation. The respective nonzero slots of $\mathcal P(Q_j)$ are the first, third and second, with multipliers
$$
 \begin{split}
 M_0&=\frac{-2 k^2(j-1)(j+1)}{j(j-3k)(j-k)(j+k)},\\
 M_+&=\frac{-2 k^2(j-d)(j-d-2)}{j(j-2k)(j-k)(j+2k)},\\
 M_-&=\frac{k^2(8j^2-8kj-d(d+2))}{2 j(j-2k)(j-k)(j+k)}.
 \end{split} \tag{8}
$$
These follow by direct elimination in (2), or (4). Only $j=d$ and $j=1$ are resonances in this interval. In particular for $j\le2/3$, no correction can enter except one generated by the first free coefficient $f^+_d=y$. Indeed the terms on the right of (6) and the non-star forces enter later. Induct on the discrete Puiseux lattice, using the linear homogeneous problem at each order not generated by earlier products. The potential requires $d\le2/3$, and at order $d$ we get
$$
 Q_d=y\begin{pmatrix}0&-(3d+4)/8&0\\-(3d+4)/8&0&0\\0&0&(3d+4)/4\end{pmatrix},
 \quad \operatorname{tr}(G^{-1}Q_d)=-6k^2 y/(3d+2)=I/C\ne0 .
 \tag{9}
$$
Change the constant scale of $t$ to make $y=1$, allowing complex scaling. If $\epsilon_i=\zeta^{-i}$, the coefficient of order $d$ on the left of (7) is 1. Therefore $d=2/3$.

If $\epsilon_i=\zeta^i$, we must have $d\le1/3$, since there is no further possible coefficient through order $2/3$ otherwise. The coefficient at order $2d$ is now forced by the square of the first perturbation. For detail, $(H_d)_{12}=-3d(d+2)/8$ is its only nonzero upper entry. Substituting these data in (2) with zero new force coefficient gives the residual in the second slot of $\mathcal P(Q_{2d})$,
$$
 \frac{3(d+1)^2(15d^2+2d-16)}{32(d-1)(3d+1)}.
$$
The other slots vanish. Dividing its negative by $M_-(2d)$ gives
$$
 f^-_{2d}=\frac{15d^2+2d-16}{4(5d-6)},\qquad
 [t^{2d}]\sum_i\epsilon_i f_i^{1/3}
 =f^-_{2d}-1/3=\frac{45d^2-14d-24}{12(5d-6)}\ne0.
$$
Thus $d=1/3$. Now $W=5/6$, $k=4/3$. By (8) all coefficients below $k$ have orders in $\tfrac13\mathbb Z$, including the possible resonance at 1. At $5/6$ equation (7) forces $\sum\eta_i=0$, hence all three signs are the same. Absorb the common sign in $\beta$. At $7/6$ the first correction of $g_i^{-1/2}$ gives $3h(Q_d)_{12}\ne0$ with no possible cancelling star term. This excludes that orientation.

### The remaining finite resonance

Let $d=2/3$. We have $W=1$, $k=5/3$, $m=6/25$, $R=27/2$, $\epsilon_i=\zeta^{-i}$. At order 1 the homogeneous force coefficient has only the zero Fourier mode, by (8). Thus (7) again makes $\eta_i=\zeta^{-i}$ up to the common sign absorbed in $\beta$. The leading potential and trace yield
$$
 m\alpha=U,\qquad C=-6I/25,\qquad
 h^2=-1/(3CU^2)=25/(18IU^2)>0.
 \tag{10}
$$
Only powers of $t^{1/3}$ can occur through order $8/3$. To check this, outside that lattice the denominators and multipliers in (8) remain nonzero. The two roots of the numerator of $M_-$ are irrational here, and the possibly singular step $j=k$ is itself on the lattice. Apply the same induction to (2), using its inversion for $k<j<2k$ also. The right hand side of (6) is now $-3m^2 h^2 t^2\epsilon_i f_i^{-2/3}$. Non-star forces have not entered through order $8/3$.

For reproducibility, the following is the coefficient elimination using the twelve scalar equations consisting of (2) and (6). These are three skew, six symmetric and three star-square equations. At each step solve for the three entries of $f$, the six entries of $Q$, and the three entries of $H$. Keep any free variables until applying the potential and trace. Let $n=3j$. Put $x=(H_1)_{23}$ at $n=3$ and $y=(Q_{5/3})_{12}$. At orders $n=1,2,3,4,5$ the force triples are respectively
$$
 (0,0,0),\quad(0,1,0),\quad(-18x/25,0,0),\quad(0,0,3/4),\quad(0,-24x/25,0).
$$
The only other free quantity through these orders is $(H_{5/3})_{12}$. The coefficient of (7) at $n=5$ is $-3(16x+75h)/100$, and that of the trace is $50y/9$. Consequently $x=-75h/16$, $y=0$. The next two steps have unique solutions. At $n=8$ write $z=(H_{8/3})_{12}$ for the remaining new free entry. The potential and trace residuals there are
$$
 \begin{split}
 P_8&=(243000000z-1727462457h^2+273625000)/162000000,\\
 T_8&=(108000000z+319324923h^2+158500000)/25920000.
 \end{split}
$$
They must both vanish, but
$$
 T_8-\tfrac{25}{9}P_8=\tfrac{2684163}{64000}h^2+\tfrac{2075}{1458}>0
$$
by (10). The symbolic replay in [star1.py](star1.py) constructs these systems directly from (2) and (6); [star0.py](star0.py) gives the generic multipliers and first two perturbations. This is an obstruction for an actual algebraic curve germ, independent of any bound on the number of vanishing real-time derivatives.

## Logarithmic clock

Here $R=9$. For the moment normalize the sum of the three outer masses to one, writing them as $m_i$. The central mass is $1/8$. In the orthonormal splitting of (3) the three star directions are $(p_i,3)$, with
$$
 p_i\cdot p_j=\mathbf1_{i=j}/m_i-1,\qquad
 \sum m_i p_i=0,\qquad \sum m_i p_ip_i^T=1.
$$
Put $q_i=n^T p_i$. These three nonzero complex values are distinct and noncollinear, since the real and imaginary parts of $n$ are a scaled orthonormal basis. They have weighted first and second moments zero. Also $p_i\cdot u=-q_i^2/6$ by the leading star squares. Write the normalized inverse cubes as $f_i$, with leading coefficient one, so
$$
 B_{\rm star}=-\sum_i m_i f_i(p_i,3)(p_i,3)^T.
$$
The non-star force starts at order 3 and the star squares start at order 2.

There is no correction at any order $0<j<2$. To see this, take the first such term and write $f_i$ temporarily for its three coefficients. Put $F_l=\sum_i m_i f_i q_i^l$. We have $b^Tu=F_2/2$ and $n^TDn=-F_2$. The trace must vanish. Thus (4) gives $F_2=0$, as its multiplier in $k^2\operatorname{tr}Q_j$ is
$$
 \frac{2}{s(s+1)}-\frac1{s(s-1)}-\frac1{s(s+3)}
 =\frac{-8}{s(s+1)(s-1)(s+3)}\ne0 .
$$
Substituting (4) into the three star squares, with $F_2=0$, gives
$$
 0=A(f_i-F_0)q_i^2+C_0 F_0 q_i^2+B F_1 q_i,
$$
where
$$
 A=\frac{-6}{s(s-1)(s+1)(s+2)},\quad
 C_0=\frac{-8(s+1)^2}{s(s+1)(s+2)(s-2)},\quad
 A+B=\frac{16s(s+1)-2}{s(s-1)(s+1)(s+2)}.
$$
For instance $p_i\cdot Dn=-f_iq_i+F_1$ and $p_i\cdot Du=(f_i q_i^2-F_2)/6$. Interpolate $f_i=F_0+a q_i+b_* q_i^2$, and write $s_l$ for the elementary symmetric functions of the three $q_i$. The weighted third moment is $s_3\ne0$, the fourth $s_1s_3$, so $F_2=0$ gives $a=-s_1 b_*$ and $F_1=b_* s_3$. Therefore $(f_i-F_0)q_i^2=-b_*s_2 q_i^2+F_1 q_i$. Since $A+B\ne0$ and $C_0\ne0$ for $-1<s<0$, all corrections vanish.

The potential at order one now requires
$$
 \sum_{\rm cyclic}\frac{\pm m_i m_j}{q_i-q_j}=0.
$$
Taking conjugate differences, this is a real linear relation whose coefficients are $\pm m_i m_j/|q_i-q_j|^2$. Since the triangle is noncollinear, the coefficients are equal. But $|q_i-q_j|^2$ is proportional to $1/m_i+1/m_j$, so strict monotonicity of $(m_i m_j)^2/(m_i+m_j)$ forces the three outer masses equal.

Renormalize the outer masses to one, so $m=3/8$. Use the same Fourier basis and $Q_0$ as for the finite clock. The star reciprocals are now $\alpha\epsilon_i f_i^{1/3}$, with $\alpha^3=-\sigma^2/m$ and arbitrary cube roots $\epsilon_i$ of 1. Set $u=\sum\epsilon_i/3$, so $U=3m\alpha u\ne0$. Normalize $t$ by a constant multiplier so $C=\alpha^{-2}$. As before the outer reciprocals are $\beta t\zeta^{-i}g_i^{-1/2}$ and $h=\beta/(m\alpha)$, now with $h^2=-1/(3m^2)$. Then $p_i^TQ p_i=t^2\epsilon_i f_i^{-2/3}$, and the trace at order 2 is $T=I\alpha^2$.

At order 2, (2) with $\chi=0$ and the star-square equations give $f_2=0$, $(Q_2)_{13}=(Q_2)_{23}=0$, and
$$
 (Q_2)_{12}=(3T-u)/16,\qquad (Q_2)_{33}=3(3u-T)/8.
$$
At order 3 the outer force contributes just $h\operatorname{diag}(1,1,0)$. This follows from the three outer directions and $-3m^2 h^3=h$. The same coefficient equations give $f^0_3=3h/8,\ f^+_3=f^-_3=0$. The order-three potential condition divided by $m\alpha$ is thus
$$
 0= u f^0_3 +3 h(Q_2)_{12}=3h(3T+u)/16 .
$$
The calculation uses no intermediate powers, because lower corrections before order two vanish and the order-three equation uses only products of lower orders. It follows that $IU^2=-3m^2u^3$. Yet $|u|\le1$, whereas the positive real orbit gives by convexity
$$
 IU^2\ge\frac{(3+3m)^3}{3+m}>3m^2.
$$
This is the last contradiction. Together with the previous full-rank reduction, the only full-rank pole graph still requiring treatment is a matching.
