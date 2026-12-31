# The active middle force for all positive masses

In the setting of [the three-zero path](surface-path.md), suppose the middle force coefficient $f_2$ is nonzero at the generic point. The two endpoint null conditions then let us use a square root of the projective shape parameter. A linear and a quadratic equation suffice. In particular this step does not require algebraic independence of the masses.

Use the order $12,23,34$ for the three limiting relative vectors, assembled as columns of $X$. Put $V=X'$, $G=X^{\mathsf T}X$, $H=X^{\mathsf T}V$, and write
$$
    a=\frac{m_1}{m_1+m_2},\qquad c=\frac{m_4}{m_3+m_4},\qquad r=\frac{m_2}{m_3}.
$$
The mass metric $T$ of the linked calculation divided by its positive entry $T_{13}$ is
$$
 T=\begin{pmatrix}
 (1+r(1-c))/c & 1/c & 1\\
 1/c & 1/(ac) & 1/a\\
 1 & 1/a & (1+(1-a)/r)/a
 \end{pmatrix}.
$$
Normalize $G_{12}=1$ by a common scaling of positions and velocities. Let $R=G_{23}$, $Q=G_{13}$. Then $Q=-1/c-R/a$ by zero inertia and $R$ is transcendental over the mass field, since the projective pairings sweep the entire line. All three pairings are nonzero. The two matrices $G,H$ have zero diagonals by the null-square constraints. The leading squared speed and angular momentum square vanish. With $Z=H^{\mathsf T}G^{-1}H=V^{\mathsf T}V$ these identities read
$$
 \operatorname{tr}(T Z)=0,\qquad
 \operatorname{tr}(T G T Z)-\operatorname{tr}((T H)^2)=0 .
$$
We also have $\operatorname{tr}(TH)=0$.

The endpoint equations and their first derivatives give
$$
 Z_{11}=-m_3 f_2,\qquad Z_{33}=-m_2 R f_2,\qquad
       3H_{21}+H_{12}=(3H_{23}+H_{32})/R .
$$
Adding any multiple of $X$ to $V$ preserves the identities by the zero diagonal, inertia and its derivative, and because a radial addition has zero angular momentum. Subtract the multiple making $H_{21}=0$. Since $Z_{11}\ne0$, the entry $H_{31}$ is nonzero. Rescale $V$ to make $H_{31}=Q$. This preserves the homogeneous tests and scales $f_2$ in the two endpoint identities by the same nonzero square. Write $H_{23}=R b$ and $H_{13}=Q(b+h)$. Directly from $G^{-1}$,
$$
        Z_{11}=-Q/(2R),\qquad Z_{33}=-Q R h^2/2 .
$$
Thus $h^2=r/R$ and $h$ is transcendental over the mass field. Put $l=a h^2+c r$. Then $Q=-l/(ac h^2)$. The last endpoint identity and $\operatorname{tr}(TH)=0$ give
$$
 H=\begin{pmatrix}0&d&Q(b+h)\\0&0&R b\\Q&R(d-3b)&0\end{pmatrix},
       \qquad d=1+h+b(1+2c r/l) .
$$

Let
$$
 \begin{split}
 J&=(1+r)l-acr(h+1)^2,\qquad K=c r-a h,\qquad B=ac h r\, b/l,\\
 S&=1-a+r(1-c)>0 .
 \end{split}
$$
Substituting into the squared speed and angular identities gives respectively
$$
                       J-2KB+B^2=0,\qquad J-KB=0.                  \tag{1}
$$
All factors removed here are nonzero. For a denominator-free check put $T_1=acrT$, $G_1=ac h^2G$, $H_1=ac h^2 l H$, $Z_1=H_1^{\mathsf T}\operatorname{adj}(G_1) H_1$. Then the two exact numerators are
$$
 \begin{split}
 \operatorname{tr}(T_1 Z_1)
  &=-a^2 c^2 h^2 r\,l^4 (J-2KB+B^2),\\
 \operatorname{tr}(T_1 G_1 T_1 Z_1)-\det(G_1)\operatorname{tr}((T_1 H_1)^2)
  &=2a^3 c^3 h^3 r^2 l^4 S(J-KB).
 \end{split}
$$
See [the polynomial check](check_path_active.py). Subtracting (1) gives $B(B-K)=0$. The branch $B=0$ forces $J=0$, impossible since the coefficient of $h$ in $J$ is $-2acr\ne0$. The other branch forces $J-K^2=S l=0$, also impossible. This excludes the active middle force.
