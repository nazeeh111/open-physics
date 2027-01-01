# How four derivatives of the distance array detect rotation

Let $N\ge2$ Newtonian bodies have arbitrary positive masses. Suppose the barycentric scalar inertia is constant on a collision-free real interval of positive length. In three physical dimensions the following alternative holds at **every** instant.

* The motion is a relative equilibrium.
* At least one of the first four derivatives of at least one squared distance is nonzero.

The four derivatives here are of the **full distance array**. Scalar inertia alone can stay flat through many more orders. We prove a quantitative estimate, uniform in the number of bodies when expressed in terms of the extremal force eigenvalues and one geometric factor. It allows coplanar and collinear instants. All quantities in it can be obtained from one state.

## 1. Units and result

Work in the barycentric inertial frame. Denote twice the kinetic energy by $K$, scalar inertia by $I$, angular momentum by $L$ and total mass by $M$. They are constant, with $I>0$ and $K=U>0$ for positive Newtonian potential $U$, by the virial identity and energy conservation. Put
$$
     \tau=t\sqrt{K/I},\qquad d=1-\frac{|L|^2}{I K}.
$$
Primes denote $\tau$ derivatives. Write $X$ for the matrix with columns $\sqrt{m_i/I}\,q_i$ where $q_i$ are the centered physical positions. Put $V=X'$. The squared Frobenius norms of $X,V$ both equal one. Both annihilate the mass vector with entries $\sqrt{m_i/M}$. Restrict all label matrices to its orthogonal complement using one fixed real orthonormal basis. With $s_{ij}=|q_i-q_j|^2$ in the original length units,
$$
 X''=-X A,\qquad A=\frac{GI}{K}\sum_{i<j}
        m_i m_j s_{ij}^{-3/2} b_{ij}b_{ij}^{\mathsf T},
 \qquad b_{ij}=e_i/\sqrt{m_i}-e_j/\sqrt{m_j}.
$$
The letter $G$ denotes the physical gravitational constant. Write $a,b$ for the minimum and maximum eigenvalues of $A$ on the centered space at the instant tested. The matrix is positive definite there. The trace of $X A X^{\mathsf T}$ is $U/K=1$, so $0<a\le1\le b$.

Put
$$
   D_0=\max\left(1,\frac{(\sum_{i,j}m_i m_j s_{ij}^2)^{1/2}}{2I}\right),\qquad
   x=\max_{\substack{i<j\\1\le k\le4}}
           \left(\frac{|s_{ij}^{(k)}|}{s_{ij}}\right)^{1/k}.
$$
**Theorem.** At every instant
$$
                    \boxed{\quad d\le\frac{19 D_0 b}{a^2}\,x .\quad}             \tag{1}
$$
No separation of eigenvalues is required. One may use $D_0\le\sqrt{M/m_{\min}}$, since $s_{ij}\le 2I/m_{\min}$ by weighted Cauchy–Schwarz and $\sum m_i m_j s_{ij}=2MI$. The identity
$$
 I K-|L|^2=I\sum_i m_i
    \big(|\dot q_i-\Omega\times q_i|^2+(\Omega\cdot q_i)^2\big),
                 \qquad \Omega=L/I
$$
in physical time shows that $d=0$ forces rotation with this one constant vector. Conversely the centrifugal acceleration has no axial component, so on a relative equilibrium the extreme axial position has to equal every other one by strict attraction. Centering puts the motion in the plane through zero perpendicular to the axis. Thus $d=0$.

## 2. A matrix estimate with no equations of motion

For this part assume only the three norm and trace conditions on real three-row matrices $X,V$ and a real positive definite symmetric matrix $A$. Write
$$
 \begin{aligned}
  Q&=X^{\mathsf T}X,& P&=X^{\mathsf T}V,& C&=V^{\mathsf T}V,\\
  E&=P+P^{\mathsf T},& S&=(P-P^{\mathsf T})/2,&
  F&=C-(AQ+QA)/2.
 \end{aligned}
$$
Use $\|\,\cdot\,\|$ for the Frobenius norm, $[A,B]=AB-BA$, and put
$$
   e=\|\sqrt A E\|,\quad f=\|F\|,\quad
   h=\|[A,S]\|,\quad j=\|[A,[A,Q]]\| .
$$
Let $x_i,v_i$ now be the columns of $X,V$ in an eigenbasis of $A$, with eigenvalues $\alpha_i$. Put $\ell=\sum_i x_i\times v_i$. The sum is independent of the label basis and in the physical application equals $L/\sqrt{IK}$. Then
$$
    1-|\ell|^2\ \le\ \frac{13 f}{4a}+\frac{2e}{a}
                    +\frac{9 h}{8 a^{3/2}}+\frac{11 j}{32a^2}.                  \tag{2}
$$

To prove it set $Z=X\sqrt A+\mathrm i V$, $B=Z^* Z$, $R=\|Z^{\mathsf T}Z\|$. The star means conjugate transpose and the transpose has no conjugation. First,
$$
               R\ \le\ f+e+h/(2\sqrt a)+j/(8a).                                 \tag{3}
$$
Indeed the real part is $-F$ minus the matrix with entries $(\sqrt{\alpha_i}-\sqrt{\alpha_j})^2 Q_{ij}/2$. The imaginary part is $(\sqrt A E+E\sqrt A)/2+[\sqrt A,S]$. Divide eigenvalue differences by $\sqrt{\alpha_i}+\sqrt{\alpha_j}\ge2\sqrt a$ to obtain (3).

Define $l_i=\sqrt{\alpha_i}\,x_i\times v_i$, $s_i=B_{ii}/2$ and $D=1-|\sum_i l_i|^2$. Here the single-index $s_i$ is a weight, distinct from the squared distances. We have $|l_i|\le s_i$ and $\sum s_i=1$. The three-dimensional step gives
$$
                   0\le D\le R,\qquad
           \sum_{i,j}(B_{ii}B_{jj}-|B_{ij}|^2)=4D-R^2 .                           \tag{4}
$$
In fact $ZZ^*=T+\mathrm i[\sum l_i]_\times$ for a real positive semidefinite symmetric matrix $T$ of trace 2, with the bracket denoting cross product. Taking traces gives $R^2=\operatorname{tr}(T^2)-2|\sum l_i|^2$ and $\operatorname{tr}(B^2)=\operatorname{tr}(T^2)+2|\sum l_i|^2$. Choose the third physical axis along $\sum l_i$, arbitrary if zero, and put $c=T_{33}$. Positivity of the upper principal block of $ZZ^*$ gives $T_{11}T_{22}-T_{12}^2\ge|\sum l_i|^2$, hence $R^2\ge c^2$. Also
$$
    R^2\ge (2-c)^2/2+c^2-2|\textstyle\sum l_i|^2
               =2D-2c+3c^2/2 .
$$
For $R\le1$ this yields $D\le c+(R^2-c^2)/2\le R$, using $0\le c\le R$. For $R\ge1$ it is automatic. This proves (4).

To remove the unequal frequencies write $p_i=1/\sqrt{\alpha_i}$, $W=\operatorname{diag}(p_i)$, and $\mu=\sum p_i s_i$. Then
$$
 \begin{aligned}
 \mu^2-|\ell|^2
    &=\sum_{i,j} p_i p_j(s_i s_j-l_i\cdot l_j)\le D/a,\\
 1-\mu^2
    &=-\tfrac12\operatorname{tr}(A^{-1}F)
                +\tfrac12\sum_{i,j}(p_i-p_j)^2s_i s_j .
 \end{aligned}
$$
For the second identity use $\sum p_i^2 s_i=1+\operatorname{tr}(A^{-1}F)/2$ and the pair formula for variance. Since $F$ has rank at most nine, the absolute value of its trace pairing with $A^{-1}$ is at most $3f/a$, by summing on an eigenbasis of $F$ and using Cauchy–Schwarz. In the variance replace $4s_i s_j$ by $|B_{ij}|^2$ plus the nonnegative minor in (4). Since $(p_i-p_j)^2\le1/a$, the total minor contribution is at most $D/(2a)$. The rest is at most $\|[W,[W,B]]\|/4$ by Cauchy–Schwarz and $\|B\|\le\operatorname{tr}B=2$. Consequently
$$
    1-|\ell|^2\le\frac{3f}{2a}+\frac{3D}{2a}+\tfrac14\|[W,[W,B]]\| .              \tag{5}
$$

Finally,
$$
 B=2\sqrt A Q\sqrt A-2\mathrm i P^{\mathsf T}\sqrt A
                         -\overline{Z^{\mathsf T} Z}.
$$
The operation $[W,[W,\cdot]]$ multiplies entry $ij$ by $(p_i-p_j)^2$. Use
$$
 \begin{aligned}
 (p_i-p_j)^2\sqrt{\alpha_i\alpha_j}&\le(\alpha_i-\alpha_j)^2/(4a^2),\\
 (p_i-p_j)^2\sqrt{\alpha_j}&\le|\alpha_i-\alpha_j|/(2a^{3/2}).
 \end{aligned}
$$
The second follows by bounding one difference by $1/\sqrt a$. Split $2P^{\mathsf T}=E-2S$, using the crude multiplier bound $1/a$ on $E\sqrt A$. This gives
$$
 \|[W,[W,B]]\|\le j/(2a^2)+e/a+h/a^{3/2}+R/a .
$$
Substitute in (5), use $D\le R$ and then (3). Collecting terms proves (2).

## 3. Reading the four derivatives

Now impose $X''=-X A$. Write $\{B,C\}=BC+CB$. Differentiating the Gram matrix gives
$$
 \begin{aligned}
    Q'&=E,\qquad Q''=2F,\\
    Q'''&=2[S,A]-2\{E,A\}-\{Q,A'\},\\
    Q^{(4)}&=-[A,[A,Q]]+2[S,A']-2\{Q'',A\}
                      -3\{E,A'\}-\{Q,A''\}.
 \end{aligned}                                                                  \tag{6}
$$
Indeed $P'=C-QA$, $C'=-AP-P^{\mathsf T}A$ and $2S'=[A,Q]$.

We may suppose $x\le1$, since otherwise (1) follows from $d\le1$. By double centering, $Q$ is the compression of the matrix $(-\sqrt{m_i m_j}\,s_{ij}/(2I))_{ij}$ to the centered label space. Hence $\|Q^{(k)}\|\le D_0 x^k$ for $1\le k\le4$. Write $\|\,\cdot\,\|_{\rm op}$ for the operator norm. The pair formula for $A$ and the two derivatives of $s^{-3/2}$ give
$$
         \|A'\|_{\rm op}\le\tfrac32 b x,\qquad
         \|A''\|_{\rm op}\le\tfrac{21}4 b x^2 .
$$
These follow by bounding the absolute value of each scalar coefficient by the given factor times its positive weight, and then testing quadratic forms. Also $\|Q\|,\|S\|\le1$. Using (6) yields
$$
 \begin{aligned}
 e&\le\sqrt b D_0 x,\qquad f\le D_0 x^2/2,\\
 h&\le D_0 x^3/2+2 b D_0 x+\tfrac32 b x\le4 D_0 b x,\\
 j&\le D_0 x^4+6 b x+13 b D_0 x^2+\tfrac{21}2 b x^2
                         \le\tfrac{61}2 D_0 b x .
 \end{aligned}
$$
Substitution in (2) proves (1), since
$$
            13/8+2+9/2+(11/32)(61/2)=1191/64<19 .
$$
The estimate uses the full array of pair data. It makes no assumption on the size of a particular tetrahedron or on how close the masses are to equality.
