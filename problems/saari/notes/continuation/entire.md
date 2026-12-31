# Entire trajectories in the spatial four-body problem

**Claim.** Suppose a real collision-free Newtonian four-body motion with positive masses in three dimensions has constant barycentric scalar inertia on an open interval. If the Cartesian positions extend to entire functions of complex time, all pairwise distances are constant. The same conclusion holds in any dimension under this hypothesis. In three dimensions constant distances give a relative equilibrium.

The hypothesis of entire continuation is substantial. Compactness and analyticity of the real motion give a uniform open strip around the real axis. They do not by themselves give the whole plane.

## Setup

Let $Y_{ij}=q_i-q_j$, $w_{ij}=m_i m_j$, and $r_{ij}=|Y_{ij}|$ on the given real interval. Center the motion at its barycenter. The usual energy and inertia identities make both
$$
 J=\sum_{i<j} w_{ij}r_{ij}^2,\qquad H=\sum_{i<j} w_{ij}/r_{ij}
$$
constant. In fact $J=M I$, $M=\sum_i m_i$, and with $K=\sum_i m_i|q_i'|^2$ one has $I''/2=K-GH$ and constant energy $K/2-GH$. Write $W=\sum_{i<j}w_{ij}$. Convexity of $s^{-1/2}$ on the positive reals gives $H\sqrt J\ge W^{3/2}$.

Use the complex bilinear extension of the dot product. All $Y_{ij}^2=Y_{ij}\cdot Y_{ij}$ are entire. Continue the local square roots around a loop avoiding all zeros, starting at a real base time. Since $H$ is constant, no nonempty subset can flip signs, as its contribution at the base point is strictly positive. Thus every $r_{ij}$ has a single-valued entire square root interpretation, namely $r_{ij}^2=Y_{ij}^2$. The identities for $J,H$ hold meromorphically. No real $r_{ij}$ vanishes since at a first zero a positive term of $H$ would diverge. Hence each is positive and bounded on the whole real line.

The key use of the equations of motion is that the meromorphic vector forces
$$
 F_{ij}=w_{ij}Y_{ij}/r_{ij}^3=-F_{ji}
$$
have holomorphic divergence at each vertex, since $\sum_{j\ne i} F_{ij}=-m_i q_i''/G$.

## Which distances can vanish simultaneously?

At a zero, let $\tau$ denote complex time measured from the zero. Draw an edge for every vanishing distance. An edge with vanishing order $l>0$ has a force pole of order $m\in[2l,3l]$, since the smallest order of a coordinate of $Y_{ij}$ lies in $[0,l]$. Also $F_{ij}^2=w_{ij}^2/r_{ij}^4$. The graph has no bridge, by summing the divergence over one side of a bridge. The full graph is impossible since $J\ne0$. Thus the choices are a triangle with one isolated vertex, a four-cycle, and the complete graph minus one edge.

Orient two consecutive edges through a degree-two vertex. Then $F_e-F_f=O(1)$, so their pole orders agree, say $m$, and $F_e^2-F_f^2=O(\tau^{-m})$. Since $m$ is at most three times either vanishing order, the vanishing orders are equal, say $l$, and
$$
 \frac{r_e/\sqrt{w_e}}{r_f/\sqrt{w_f}}=\zeta+O(\tau^l),\qquad \zeta^4=1.
$$
Moreover $Y_e\cdot Y_f=O(\tau^{2l})$, by multiplying $F_e\cdot F_f=F_e^2+O(\tau^{-m})$ by $r_e^3r_f^3/(w_e w_f)$. A four-cycle would therefore make both diagonals vanish.

For the complete graph minus edge 12, the degree-two vertices are 1 and 2. At the event $Y_{13}$ and $Y_{14}$ are proportional by the force cancellation and the nonzero limiting length ratio. The same holds for $Y_{23},Y_{24}$. If $Y_{34}\ne0$, all those vectors lie in a single null line and $r_{12}=0$, a contradiction. Thus $q_3=q_4$ there, and $Y_{13}=Y_{14}\ne0$, $Y_{23}=Y_{24}\ne0$, since otherwise $r_{12}=0$. For $a=\lim r_{14}/r_{13}$ and $b=w_{14}/w_{13}>0$, the force cancellation gives $a^3=-b$ and its square estimate gives $a^4=b^2$. Hence $b=1,a=-1$. The order estimate above shows $w_{13}/r_{13}+w_{14}/r_{14}=O(1)$. The same holds at vertex 2. This leaves the uncancelled pole of $w_{34}/r_{34}$ in $H$, impossible.

## A triangle zero forces derivatives of distance ratios to vanish

Suppose the triangle is 123. Orient the edges cyclically and use a single subscript $e$ for an oriented triangle edge. They have a common vanishing order $l$. Their leading lengths are proportional to $\sqrt{w_e}$ times fourth roots of unity. Cancellation of the leading pole in $H$ gives a sum of three fourth roots of unity with strictly positive real coefficients equal to zero. The three must be collinear, so we may take real signed numbers $d_e=\pm\sqrt{w_e}$ with
$$
 \sum_e d_e=0,\qquad \rho_e=r_e/d_e,\qquad \rho_e/\rho_f=1+O(\tau^l).
$$
In particular one of the three numbers $1/\sqrt{m_i}$ equals the sum of the other two.

Take a real mass-centered triple $(a_i)$ with $a_i-a_j=d_e$ and another nonzero real mass-centered triple $(b_i)$ orthogonal to $(a_i)$ in the mass inner product. For the triangle center $Q$ write
$$
 q_i=Q+a_i y+b_i z,\qquad \lambda_e=(b_i-b_j)/d_e.
$$
The three slopes $\lambda_e$ are distinct, since equality of two would give collinearity of the three points $(a_i,b_i)$. We have $\sum d_e\lambda_e=0$ and $\sum d_e\lambda_e^2\ne0$ by Vandermonde invertibility. The identities
$$
 F_e=(y+\lambda_e z)/\rho_e^3,\qquad
 \rho_e^2=y^2+2\lambda_e y\cdot z+\lambda_e^2 z^2
$$
hold exactly. From $F_e-F_f=O(1)$, multiplying by $\rho_e^3$ and solving for $z$, we obtain
$$
 z=\alpha y+O(\tau^{3l}),\qquad \alpha=O(\tau^l).
$$
The squared identities and Vandermonde inversion give $y^2=\rho_1^2+O(\tau^{3l})$ and $y\cdot z=O(\tau^{3l})$. Choose $\rho^2=y^2$ with $\rho/\rho_1\to1$, and set
$$
 \beta=(y\cdot z)/\rho^2=O(\tau^l),\qquad
 \gamma=z^2/\rho^2=2\alpha\beta-\alpha^2+O(\tau^{4l})=O(\tau^{2l}).
$$
The last identity follows by squaring $z-\alpha y$. The triangle contribution to $H$ is
$$
 H_T=\rho^{-1}\sum_e d_e(1+2\lambda_e\beta+\lambda_e^2\gamma)^{-1/2}=O(\tau^l).
$$
Here and below the powers use the germs taking value 1 at the event.

Write $D=Q-q_4$, $R_i=r_{i4}$, $W_o=\sum_{i\le3} w_{i4}$. If $D(0)\cdot y(0)=0$, then all $R_i(0)^2=J/W_o$ since $z(0)=0$ and $y(0)^2=0$. This would give $H\sqrt J\le W_o^{3/2}< W^{3/2}$. Hence $e_0=y(0)\ne0$ and $D(0)\cdot e_0\ne0$.

The next term is important. We have
$$
 \rho^3 F_e=y\left[1+\lambda_e(\alpha-3\beta)+\lambda_e^2\left(-\tfrac32\gamma+\tfrac{15}2\beta^2-3\alpha\beta\right)\right]+O(\tau^{3l}).
$$
The three expressions on the left agree modulo $O(\tau^{3l})$, so both nonconstant coefficients in brackets are $O(\tau^{3l})$ by interpolation and $e_0\ne0$. Substitution of $\alpha=3\beta+O(\tau^{3l})$ and the formula for $\gamma$ into the quadratic coefficient gives $3\beta^2=O(\tau^{3l})$. Therefore
$$
 \alpha,\beta,z=O(\tau^{l+1}),\qquad
 \gamma=O(\tau^{3l}),\qquad
 \rho_e/\rho_f=1+O(\tau^{l+1}),\qquad H_T=O(\tau^{2l}).
$$

To control the exterior lengths, dot the equation for $z''$ with $y$ at the event. In detail,
$$
 \left(\sum_{i\le3}m_i b_i^2\right)z''
 =-G\left[\sum_e d_e\lambda_e F_e+
 m_4\sum_{i\le3}m_i b_i(q_i-q_4)/R_i^3\right].
$$
Since $z=\alpha y+O(\tau^{3l})$ and $\alpha=O(\tau^{l+1})$, $e_0\cdot z''(0)=0$. Also $y\cdot F_e=\rho^{-1}(1+O(\tau^{l+1}))$, so the first sum dotted with $y$ tends to zero. As $D(0)\cdot e_0\ne0$, this yields $\sum_i m_i b_i R_i(0)^{-3}=0$. Equivalently $R_i(0)^{-3}=A+B a_i$ for complex constants $A,B$.

Mass centering and constant $J$ give $D^2=J/W_o+O(\tau^{2l})$. Consequently
$$
 R_i^2=J/W_o+a_i t+O(\tau^{l+1}),\qquad t=2D\cdot y,\qquad t(0)\ne0.
$$
We must have $B\ne0$, since otherwise three distinct complex numbers $R_i(0)^2$ on a real affine line would have equal moduli. The analytic function $L(t)=\sum_i w_{i4}(J/W_o+a_i t)^{-1/2}$, with the corresponding local branches, has derivative
$$
 L'(t(0))=-\tfrac12 m_4 B\sum_i m_i a_i^2\ne0.
$$
But $L(t(\tau))=H+O(\tau^{l+1})$ by the estimate for $H_T$. Thus every exterior length satisfies $R_i=R_i(0)+O(\tau^{l+1})$.

## Entire functions without zeros

Call a triangle active if its distances vanish together somewhere. At most three triangles can be active. Indeed, sort $1/\sqrt{m_i}$ as $a\le b\le c\le d$. If all four were active, then $c=d=a+b$ and $d=a+c$, impossible. For each active triangle $T$, choose a private edge belonging to no other active triangle. This is possible because two distinct triangles share exactly one edge. Let $x_T$ denote its distance. Then
$$
 u_e=\frac{r_e}{\prod_{T\ni e} x_T}
$$
is entire and never zero. At a triangle event of order $l$, the estimate for the internal ratios and the estimates for all exterior lengths show
$$
 u_e(\tau)=u_e(0)+O(\tau^{l+1})
$$
for **every** edge. Thus if one $u_e$ is nonconstant, the entire function $u_e'/u_e$ is nonzero as a function and its zero divisor dominates that of every distance. The elementary growth lemma below forces constant distances in that case.

It remains to treat constant $u_e$. With at most two active triangles, constant $J$ alone confines the private distances to an algebraic set of dimension at most one. With three, denote the private distances by $x,y,z$. The others are $A yz,B xz,C xy$ for positive constants $A,B,C$. Multiplication of the equation for $H$ by $xyz$ gives a polynomial of degree one in each variable, with zero constant term and three nonzero linear terms. It is irreducible over the complex numbers. Any factorization partitions the variables between the factors and the factor with vanishing constant must contain every variable. The equation for $J$ does not vanish at the origin, so it cuts the dimension to at most one.

A nonconstant entire distance map with image in an affine algebraic curve lifts to the normalization of its irreducible Zariski closure. The corresponding punctured compact Riemann surface must have genus zero and at most two punctures, by uniformization and Liouville, since it has at least one puncture. Conjugation preserves the curve because the distances are real on the real axis. The punctures are exactly those points with a pole of some coordinate. A conjugation-fixed point cannot be a puncture, since in a real local parameter the leading pole coefficients of the positive weighted squares in $J$ cannot cancel. Thus there are two conjugate punctures. Every nonconstant coordinate has poles at both. Taking the meromorphic identity for $H$ at one of them leaves only the constant distances, contradicting the strictly positive contribution of the others on the real interval. This proves the claim about the distances.

## Elementary growth lemma

Suppose $f_j$, for finitely many indices, are entire and positive on the real axis, with $\sum c_j f_j^2=1$ for positive constants $c_j$. Suppose a nonconstant zero-free entire function $u$ is a Laurent monomial in the $f_j$, and the zeros of $u'/u$ dominate those of each $f_j$, counting multiplicities. Then all $f_j$ are constant, so in fact this case cannot occur.

Here are details to avoid a finite-order assumption. Put
$$
 m(r,f)=\frac1{2\pi}\int_0^{2\pi}\log^+|f(re^{i\theta})|\,d\theta,\qquad T(r)=2+\sum_j m(r,f_j).
$$
Write $N(r,f)$ for the integrated count of poles, so a pole $a\ne0$ of order $d$ contributes $d\log^+(r/|a|)$, and a pole at zero contributes $d\log r$ for $r>1$. Jensen's formula gives $m(r,1/f)+N(r,1/f)=m(r,f)+N(r,f)+O_f(1)$. The quantity $m+N$ is subadditive for products, and subadditive up to a constant for sums.

There are arbitrarily large $R$ with $T(R+1/T(R))\le2T(R)$, since iterating the reverse inequality would force blowup at a finite radius. Fix such an $R$, let $T=T(R)$, $h=1/T$, and take an outer radius $S\in(R+3h/4,R+7h/8)$ with no zeros on its circle. Jensen bounds the total number of zeros of the $f_j$ in $|z|<S$ by $O(RT^2)$ using the larger radius $R+h$. Also the integral mean of $|\log |f_j||$ on the outer circle is $O(T)$ by Jensen and $f_j(0)>0$.

Choose $s\in(R+h/4,R+h/2)$ whose distance from all these zero moduli is at least $c/(RT^3)$ for a sufficiently small fixed $c>0$, possible by the count. For each fixed positive integer $k$, all $(\log f_j)^{(k)}$ are bounded by a polynomial in $R,T$ on $|z|=s$. Indeed, remove the zeros inside $S$ by dividing by the factors $S(z-a)/(S^2-\bar a z)$. The zero-free quotient has an analytic logarithm whose real part on the boundary is $\log|f_j|$. Differentiating the Schwarz integral with kernel $(S e^{i\theta}+z)/(S e^{i\theta}-z)$ gives a bound $O_k(ST/(S-s)^{k+1})$. The removed logarithmic terms contribute at most a fixed multiple of the number of zeros times $(RT^3/c)^k+(S-s)^{-k}$. These estimates also hold for a Laurent monomial in the $f_j$ by linearity.

Write $E=\log(RT)$. In particular $m(s,u'/u)=O(E)$. By Jensen and the assumed domination, $N(s,1/f_j)=O(E)$ for each $j$. For any nonzero constant times a Laurent monomial $g$ in the $f_j$, the functions $g^{(k)}/g$ therefore have $m+N=O(E)$ at radius $s$ for fixed $k$. Their boundary bounds follow by expressing them as polynomials in logarithmic derivatives, and their only poles occur at zeros of the $f_j$, of order at most $k$ each.

Take a vector-space basis over the constants of the functions $1,c_j f_j^2$ from this list, including 1. Join each nonbasis member $v$ to each basis member $b_i$ having a nonzero coefficient in its expansion. This graph is connected. Any component disjoint from 1 would give a vanishing sum of its positive functions upon projecting $\sum c_j f_j^2=1$ onto its independent basis directions.

For the expansion $v=\sum_{i=1}^d a_i b_i$ with all $a_i\ne0$, set $g_i=a_i b_i/v$. The equations $\sum_i (g_i^{(k)}/g_i)g_i=\mathbf1_{k=0}$ for $0\le k<d$ have a nonzero determinant as a meromorphic function, by the Wronskian criterion for the linearly independent $g_i$. Cramer's rule and Jensen show that each $g_i$ has $m+N=O(E)$ at $s$. Multiplying these ratios or their inverses along the paths to 1 gives $T(R)\le T(s)=O(\log(RT(R)))$, hence $T(R)=O(\log R)$ along arbitrarily large radii. The Poisson bound on the circle of radius $R/2$ gives $\log^+\max|f_j|\le 3m(R,f_j)$ there. Cauchy's estimates make every $f_j$ a polynomial. Boundedness on the real axis makes each constant.

## From constant distances to uniform rotation

Use the mass-weighted position matrix $X$ with columns $\sqrt{m_i}q_i$. Its Gram matrix $Q=X^T X$ is constant by the centered distance identities. The equation is $X''=-XB$ with a constant symmetric matrix $B$ positive definite on the centered label space. The kernel of $X$ is constant, hence preserved by $B$ on differentiating twice. Select an orthonormal eigenbasis for $B$ on its orthogonal complement, grouped by frequency $\omega>0$ with eigenvalue $\omega^2$. Each nonzero column in this basis traces a circle, since it solves the harmonic equation and has constant length. Two different frequencies give two orthogonal circle planes, since a constant dot product has zero coefficients at the two distinct sum and difference frequencies. This is impossible in three dimensions. For a single frequency, write $X=A\cos(\omega t)+C\sin(\omega t)$. Constant Gram gives $A^TA=C^TC$ and $A^TC+C^TA=0$. On the span of the columns of $[A\ C]$, the assignments $A\mapsto C$, $C\mapsto-A$ define an isometry since they preserve the full block Gram matrix, and its square is minus the identity. The span must be a two-plane in three dimensions, giving a uniform rotation there.
