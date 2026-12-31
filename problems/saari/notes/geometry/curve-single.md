# A lone bounded pair at a pole of a distance curve

**Claim.** For a four-body spatial constant-inertia solution whose signed distances have algebraic closure a curve, no place at infinity has just one zero homogeneous length. This includes limiting normalized configurations of rank one or two.

Suppose $12$ is the sole zero. Use $z=1/r_{34}$ as scale, with valuation $\nu(z)=1$, and $w_{ij}=m_i m_j$. Thus all the other five physical lengths have order $-1$. By the potential identity the physical $r=r_{12}$ tends to $b=w_{12}/U>0$, with $r-b=O(z)$. Throughout, $O(z^k)$ means valuation at least $k$. Put
$$
 m=m_1+m_2,\quad M=m+m_3+m_4,\quad
 \alpha=m_2/m,\quad\beta=m_1/m,\quad
 \mu=m_1m_2/m,\qquad \rho=\mu/m\le1/4.
$$
Use the relative vectors
$$
 u=q_2-q_1,\qquad W_j=q_j-(m_1q_1+m_2q_2)/m,\quad j=3,4.
$$
Their mass metric is $\mathcal M=\operatorname{diag}(\mu,K)$, where
$K=\operatorname{diag}(m_3,m_4)-(m_i)_{i=3,4}(m_i)_{i=3,4}^{\mathsf T}/M$ is positive definite.

## Reduced scalar field and the time derivation

Use the field of all pairings and oriented triple products of relative positions and velocities, together with the signed lengths. It is a differential field under physical differentiation $\delta$, by Newton's equation. It is finite over the distance field by the [velocity argument](two-zeros.md). That argument applies also to generic rank two. Reconstruct each velocity in a representative frame, without assuming the inertial orientation is algebraic. More precisely, if $a,b$ are two relative positions with nonsingular Gram matrix $G_2$, then the first two coefficients of any vector $v$ in $(a,b,a\times b)$ are $G_2^{-1}(a\cdot v,b\cdot v)^{\mathsf T}$ and the third is $(a\times b)\cdot v/\det G_2$. Derivatives of these scalar quantities recover differentiation in the frame. At a real noncollinear configuration two relative vectors and their cross product give a frame over a finite extension of the length field. The argument at infinity in a velocity fiber only requires that the real configuration have no nonzero complex null vector orthogonal to all its differences, which holds already for real rank two. For persistent collinearity write $q_i=x_i n$ for a real unit direction $n$. The perpendicular acceleration equations are $2x_i'n'+x_i(n''+|n'|^2 n)=0$. Wherever $n'\ne0$, constant inertia implies $x_i'=0$ by multiplying by $m_i x_i$ and summing. If the line is fixed, the outermost body has strictly negative acceleration bounded away from zero in the line coordinate, impossible on the complete bounded solution. Completeness follows from constant $I,U$ and kinetic energy. Thus a distance curve is noncollinear on an open interval.

Extend the valuation to the finite field. At each place its series have complex constant coefficients with a single fractional lattice of powers of $z$. Let $\eta=\nu(\delta z/z)$, finite because $z$ varies. Differentiation raises the order of any element of nonzero order by exactly $\eta$. It raises the order of the nonconstant part of a unit by the same amount, by differentiating Puiseux series. Primes below are physical derivatives.

Write the equations in the form
$$
 u''=-a u+\sum_j e_j W_j,\qquad
 W_i''=f_i u+\sum_j D_{ij}W_j,\qquad
 a=m/r^3+O(z^3),\qquad e,f,D=O(z^3).
$$
The Gram matrix of all six vectors $u,W_3,W_4,u',W_3',W_4'$ satisfies a linear differential system with bounded coefficients. It has entries with poles, since $(W_4-W_3)^2=z^{-2}$. Thus $\eta<0$ is impossible by differentiating an entry of lowest order.

If $\eta=0$, all Gram entries have order at least $-2$. Indeed the position block has this property by the squared lengths. The velocity block follows by differentiating the position block twice and using the bounded acceleration matrix. Differentiating the mixed block then bounds its derivative, hence that block itself. But three derivatives of $(W_4-W_3)^2$ now have order at least one by the factors $O(z^3)$ in the equations for $W_j$. This contradicts $\eta=0$. Thus $\eta>0$.

## The binary selects a normal line

Define
$$
 \begin{gathered}
 P=u^2=r^2,\quad Q_{ij}=W_i\cdot W_j,\quad C_i=u\cdot W_i,\quad
 J_{ij}=W_i\cdot W_j',\quad T_{ij}=W_i'\cdot W_j',\\
 E_i=u'\cdot W_i,\qquad F_i=u\cdot W_i',\qquad
 G_i=u'\cdot W_i'.
 \end{gathered}
$$
The order of a vector or matrix of scalars denotes the least component order. Initially $\nu C,\nu Q\ge-2$. The second derivative of $P$ gives $(u')^2=m/b+O(z)$ and $u\cdot u'=O(z^{1+\eta})$. Hence $u,u'$ span a nondegenerate plane with unit Gram determinant in the valuation ring. The second derivative of $Q$ gives $\nu T\ge\min(-2+2\eta,1)$. The symmetric part of $J$ has order at least $-2+\eta$, and the derivative of the skew part has order at least one. Thus $\nu J\ge\min(-2+\eta,0,1-\eta)$.

The mixed equations are
$$
 \begin{split}
 C'&=E+F,\\
 C''&=-a C+Qe+2G+D C+fP,\\
 F'&=G+D C+fP,\\
 G'&=-a F+J^\mathsf T e+D E+f P'/2 .
 \end{split}                                                       \tag{1}
$$
In particular $\nu G\ge\min(\nu C,1)$. Eliminating $E$ from the last line and using invertibility of $a\mathrm{Id}+D$ gives
$$
        \nu F,\nu E\ \ge\min(\nu C+\eta,1+\eta,3,4-\eta).
$$
If $\nu C<1$, the third line of (1) would give $\nu G>\nu C$, contradicting the second line. Hence $\nu C\ge1$.

For $\eta>3/2$ we need a better estimate on $J$. In this case $\nu T,\nu G\ge1$. Let $\mathcal P,\mathcal V,\mathcal B$ denote the position, velocity and mixed blocks of the full Gram matrix. The scalar square of conserved angular momentum is
$$
          \operatorname{tr}(\mathcal M\mathcal P\,\mathcal M\mathcal V)
                    -\operatorname{tr}((\mathcal M\mathcal B)^2).
$$
The first trace has order at least $-1$. If $\nu J<-1/2$, only its skew part contributes at that lowest order, and (1) gives $\nu E,\nu F>\nu J$ directly using $\nu G\ge1$. The skew leading block gives a nonzero term of order $2\nu J$ in the second trace, since for a nonzero two-dimensional skew matrix $S$ one has $\operatorname{tr}((KS)^2)=-2\det(K)S_{12}^2\ne0$. This contradicts conservation. Thus $\nu J\ge-1/2$ for $\eta>3/2$. It follows that $\nu E,\nu F\ge5/2$ in this case. For $0<\eta\le3/2$ the preceding estimates already give $\nu E,\nu F\ge1+\eta$.

Take the unit normal $n=(u\times u')/\sqrt{P(u')^2-(P'/2)^2}$ after adjoining a square root. Let $X=n\cdot W_3,\ Y=n\cdot W_4$. The projections of $W_i$ on the binary plane have order at least one in its basis $u,u'$, by the bounds on $C,E$. The projections of $W_i'$ have the same bound by $F,G$. Thus $X,Y,Y-X$ all have order $-1$, since the corresponding external lengths have that order. Write
$$
      A=m m_3,\qquad B=m m_4,\qquad C_*=m_3m_4 .
$$
The inertia identity in these coordinates is
$$
 A X^2+B Y^2+C_*(Y-X)^2
                 = M(I-\mu r^2)+O(z^2).                            \tag{2}
$$
Consequently $y=(Y/X)_0$ is a nonreal root of $(B+C_*)y^2-2C_* y+A+C_*=0$, having real part strictly between zero and one.

The normal satisfies $n'\cdot u=0$ and $n'\cdot u'=-e_3 X-e_4Y=O(z^2)$. Hence its derivative lies in the binary plane with coefficients $O(z^2)$. Differentiating once more, the plane coefficients of $n''$ have order at least two, and its normal component has order at least four by $n''\cdot n=-(n')^2$. Therefore
$$
                       (X,Y)''=D(X,Y)+O(z^3)                      \tag{3}
$$
in column notation. Indeed $n''\cdot W_i$ and $n'\cdot W_i'$ have order at least three.

Write $\epsilon_{ij}=\pm1$ for the leading sign of $r_{ij}$ relative to $X$ for $j=3$, to $Y$ for $j=4$ with $i=1,2$, and relative to $Y-X$ for 34. Define the real constants
$$
 a_1=m_3(m_1\epsilon_{13}+m_2\epsilon_{23}),\quad
 a_2=m_4(m_1\epsilon_{14}+m_2\epsilon_{24}),\quad
 a_3=C_* \epsilon_{34}.
$$
The degree-two leading terms on the right of (3), after multiplication by the invertible mass matrix $K$, are the leading terms of the gradient in $X,Y$ of $a_1/X+a_2/Y+a_3/(Y-X)$. This follows by projecting each Newtonian interaction on the normal, or by differentiating the external signed reciprocal potential in the two center-relative coordinates. They cannot both vanish. Even the first component would require $(y-1)^2=a_3/a_1$ real, impossible, or $a_3=0$ if $a_1=0$. Thus the right side has order exactly two. As $X,Y$ have order $-1$, the left side has order $-1+2\eta$ except when $\eta=1$ cancels the first derivative's leading power. Therefore $\eta=1$ or $3/2$.

## The first two potential coefficients are incompatible

Put $H=\sum_{e\ne12} w_e/r_e$ for the full physical external potential. Write the exterior part of $u''$ as $R=\lambda u+\sum_j e_j W_j$, with
$$
                 \lambda=-\sum_{j=3,4}m_j
                         (\beta/r_{2j}^3+\alpha/r_{1j}^3).
$$
The radial third derivative is
$$
         P'''=2m(1/r)'+2u\cdot R'+6u'\cdot R
              =2m(1/r)'+2b^2\lambda'+O(z^{4+\eta}).              \tag{4}
$$
The final equality uses $\nu C\ge1$, $\nu E,\nu F\ge1+\eta$ and $e,\lambda=O(z^3)$. Initially $P'''=O(z^{1+3\eta})$, so (4) implies $r-b=O(z^3)$ since $\eta\ge1$. Using this again gives $P'''=O(z^{3+3\eta})$. Integration of (4) by orders, together with $w_{12}/r+H=U$, yields
$$
                  H=\mu b^2\lambda+O(z^4)
                    =-b^2(d_1/X^3+d_2/Y^3)+O(z^4).             \tag{5}
$$
The two constants $d_1,d_2$ are
$$
       d_1=m_3(m_1\alpha^2\epsilon_{13}+m_2\beta^2\epsilon_{23}),
 \qquad d_2=m_4(m_1\alpha^2\epsilon_{14}+m_2\beta^2\epsilon_{24}).
$$
For clarity $m_1\alpha^2=\mu\alpha$ and $m_2\beta^2=\mu\beta$.

Independently, expanding the lengths gives
$$
 H=\frac{a_1}{X}+\frac{a_2}{Y}+\frac{a_3}{Y-X}
            -\frac{b^2}{2}(d_1/X^3+d_2/Y^3)+O(z^4).             \tag{6}
$$
Indeed $r_{13}^2=X^2+\alpha^2 b^2+O(z)$ and $r_{23}^2=X^2+\beta^2 b^2+O(z)$, with the same expressions for body 4 using $Y$. The difference $r_{34}^2-(Y-X)^2$ has order at least two.

The leading coefficient in (6) must vanish by (5). Multiplication by $y(y-1)$ shows that the real polynomial $a_1 y^2+(-a_1+a_2+a_3)y-a_2$ vanishes at the nonreal root from (2). It must therefore be proportional to the quadratic in (2). With $k=a_3/(A+B)\ne0$ this gives
$$
       a_1=k(B+C_*),\qquad a_2=-k(A+C_*).
$$
Consequently the first three terms of (6) combine exactly to
$$
          \frac{k[A X^2+B Y^2+C_*(Y-X)^2]}{XY(Y-X)} .
$$
Subtract (5) from (6), multiply by $XY(Y-X)$ and take leading values using (2). For $D_*=M(I-\mu b^2)$ this gives
$$
          k D_*=-\frac{b^2}{2}\left[
                      d_1 y(y-1)+ d_2(y-1)/y^2\right].
$$
For any two signs $|d_i|=\rho |a_i|$ for $i=1,2$. This follows by separating equal and opposite signs. Also $|y|^2=(A+C_*)/(B+C_*)$ and $|y-1|^2=(A+B)/(B+C_*)$. Hence
$$
 \frac{|D_*|}{b^2}
 \le\frac{\rho}{2}
       \left(\sqrt{(A+B)(A+C_*)}+\sqrt{(A+B)(B+C_*)}\right)
 \le \rho (A+B+C_*).
$$
On the real orbit Jensen's inequality gives $MI\,U^2\ge(\sum w_e)^3$. Since $b=w_{12}/U$ and $M\mu=w_{12}+\rho(A+B)$, it follows that
$$
 \frac{D_*}{b^2}\ge
      \frac{(w_{12}+A+B+C_*)^3}{w_{12}^2}-M\mu
          \ge (3-\rho)(A+B)+3C_* .
$$
This contradicts $0<\rho\le1/4$ and proves the claim.
