# How long can a changing Newtonian orbit imitate constant inertia?

A fixed number of vanishing derivatives can give a remarkably misleading picture. Here is an analytic construction for **every** body count. It uses many nearby circular Kepler motions, followed by a small perturbation to strictly positive masses. The cancellation that controls the highest derivatives comes from the zeros of a single Legendre polynomial.

## Result

**Theorem proposed for review.** Let $N\ge3$ and prescribe a sign $\sigma\in\{-1,1\}$. There are positive Newtonian masses, collision-free spatial initial data and a solution on an open interval about zero for which

$$
 I^{(j)}(0)=0\quad(1\le j\le 4N-7), \qquad
 \sigma I^{(4N-6)}(0)>0.
$$

Here $I$ is the scalar moment of inertia about the moving center of mass. A mutual distance changes. For $N\ge4$ the initial positions can be taken to span three dimensions affinely. For fixed masses the map from initial positions and velocities to the first $4N-7$ derivatives has full row rank at the constructed data. In particular these cancellations can be achieved throughout an open set of positive mass vectors by adjusting the initial data.

This gives a lower bound $4N-6$ for a sufficient cutoff in the [finite derivative criterion](contact.md). No fixed finite list of inertia derivatives suffices for all body counts. It gives actual nonconstant motions, so none is a counterexample to Saari's conjecture. The independent [four-body examples](../checks/jets/finite-jets.md) have higher contact than this construction gives at $N=4$.

## 1. The low derivatives are independent controls

Write $r=N-2\ge1$, $p=r+1$ and use $G=1$. One primary has mass one. The other bodies, indexed by $i=1,\ldots,p$, have masses $\varepsilon\lambda_i$ with fixed $\lambda_i>0$. Write $y_i$ for their positions **relative to the primary**. With $f(y)=y/|y|^3$ the exact equations are

$$
 y_i''=-f(y_i)+\varepsilon\left[
 \sum_{j\ne i}\lambda_j f(y_j-y_i)-\sum_j\lambda_j f(y_j)\right].
 \tag{1}
$$

The last term includes the acceleration of the primary. In this note $U$ denotes the positive magnitude of potential energy. Use the two scaled functions

$$
 \begin{aligned}
 \mathcal I=I/\varepsilon
 &=\sum_i\lambda_i |y_i|^2
  -\frac{\varepsilon}{1+\varepsilon\sum_i\lambda_i}
          \left|\sum_i\lambda_i y_i\right|^2,\\
 \mathcal U=U/\varepsilon
 &=\sum_i\lambda_i/|y_i|
   +\varepsilon\sum_{i<j}\lambda_i\lambda_j/|y_i-y_j|.
 \end{aligned} \tag{2}
$$

At distinct nonzero initial positions all these expressions, the solution germs and their time derivatives are real analytic in the data near $\varepsilon=0$. The right sides of (2) define the extensions at zero. Since $I''=4E+2U$ with $E$ the conserved energy in the center-of-mass frame,

$$
 D^j\mathcal I=2D^{j-2}\mathcal U,\qquad j\ge3,\qquad D=d/dt. \tag{3}
$$

Only at $\varepsilon>0$ do we use the data as a physical system. Equations (1) lift to the ordinary barycentric motion by taking the primary position to be $-\varepsilon\sum\lambda_i y_i/(1+\varepsilon\sum\lambda_i)$.

Take distinct radii $a_i>0$ and orthonormal pairs $e_i,b_i$ in real three-space. Start each light body at $a_i e_i$ with velocity

$$
 a_i^{-1/2}(1+u_i)b_i+v_i e_i.
$$

At $\varepsilon=u_i=v_i=0$ the orbits are circles
$C_i(t)=a_i(e_i\cos(\nu_i t)+b_i\sin(\nu_i t))$, $\nu_i=a_i^{-3/2}$. In the decoupled problem the first variation of the squared radius under the two velocity parameters is

$$
 4a_i^2(1-\cos\nu_i t)\,\delta u_i+
       \frac{2a_i}{\nu_i}\sin(\nu_i t)\,\delta v_i. \tag{4}
$$

Indeed the scalar radius $R$ satisfies $R''=h_i^2/R^3-1/R^2$ with $h_i^2=a_i(1+u_i)^2$. Its first variation solves an oscillator of frequency $\nu_i$, with constant forcing $2\delta u_i/a_i^2$ and initial radial derivative $\delta v_i$.

Put $J_j=D^j\mathcal I(0)$. For $1\le j\le 2p$ the derivatives of $J_j$ in $(u,v)$ form two invertible blocks. After nonzero row and column scalings the odd and even blocks both have entries $(\nu_i^2)^k$ for $0\le k<p$. This is a Vandermonde matrix. The analytic implicit function theorem gives unique small controls $u,v$ setting $J_1,\ldots,J_{2p}$ to zero. They vanish at $\varepsilon=0$, also when the circular base data vary locally.

## 2. Removing the sensitivity of the controls

Write

$$
 B(D)=\prod_{i=1}^p(D^2+\nu_i^2),\qquad
 T_\ell=\left[D^\ell B(D)\mathcal I\right]_{t=0},\qquad \ell\ge1.
$$

These operators kill all the functions in (4), including their constant terms. Consequently the derivative of $T_\ell$ in $\varepsilon$ at zero, **after** solving for $u,v$, equals its partial derivative with $u=v=0$ held fixed. The coefficients of $B$ depend on the chosen initial positions and are held constant in time. There is no differentiation of those coefficients with respect to $\varepsilon$.

Every $T_\ell$ vanishes at $\varepsilon=0$. At fixed distinct radii its quotient by $\varepsilon$ is analytic after the controls have been solved. Also $T_\ell=J_{2p+\ell}$ plus a linear combination of preceding positive-order derivatives. Thus the equations $T_1=\cdots=T_s=0$ after the low derivatives vanish are equivalent to vanishing of the next $s$ consecutive derivatives. The transformation is triangular with ones on its diagonal.

This step allows nearly equal radii. The inverse of the first Vandermonde matrix need not be uniformly bounded as the radii coalesce. No such bound is used. We take the first variation in $\varepsilon$ at each **fixed** positive separation, eliminate the controls in that variation, and only then take a separation limit.

## 3. A group of close encounters

Use an orthonormal basis $E_1,E_2,E_3$. Give body 1 radius one with $e_1=E_1,b_1=E_3$ and set $\lambda_1=1$. For the $r$ remaining bodies write $j=1,\ldots,r$ and start body $j+1$ at

$$
 C_{j+1}(0)=E_1+\delta\,\rho_j n_j,\qquad
 n_j=\sqrt{1-z_j^2}\,(\cos\phi_j E_1+\sin\phi_j E_2)+z_j E_3.
$$

The parameters satisfy $\rho_j>0$, $-1<z_j<1$ and $\delta>0$. Take $a_{j+1}=|C_{j+1}(0)|$, $e_{j+1}=C_{j+1}(0)/a_{j+1}$. For $b_{j+1}$ use the unit vector along the projection of $-E_3$ perpendicular to $e_{j+1}$. In the limiting calculation all $\rho_j=1$ and the $z_j$ will be distinct. Choose the fixed azimuths $\phi_j$ so the first components of $\rho_j n_j$ are nonzero and pairwise distinct there. Then all radii are distinct for small positive $\delta$ in a neighborhood of those parameters. If $r\ge2$, choose also that $E_1,n_1,\ldots,n_r$ span space. This is possible since at most one of the distinct $z_j$ is zero. A small change of two azimuths makes their projections onto the $E_2,E_3$ plane independent. These are all open conditions.

For $\ell\ge1$ put $k=2p+\ell-2$. We claim the following expression extends real analytically in $(\delta,\rho,z)$ across $\delta=0$, with the indicated value there.

$$
 \begin{aligned}
 G_\ell&=\frac{\delta^{k+1}}{2^{k+1} k!}
            \left.\partial_\varepsilon T_\ell\right|_0,\\
 G_\ell(0,\rho,z)&=\sum_{j=1}^r
       \lambda_{j+1}\,\rho_j^{-k-1}P_k(z_j)=:M_k.
 \end{aligned}\tag{5}
$$

The Legendre polynomials are defined by
$(1-2zs+s^2)^{-1/2}=\sum_{k\ge0}P_k(z)s^k$.

**Proof of (5).** Use just the circular base solutions and the variation at fixed velocities from Section 2. Set $t=\delta s$. Then

$$
 \frac{C_{j+1}(\delta s)-C_1(\delta s)}{\delta}
     \ \longrightarrow\ \rho_j n_j-2sE_3.
$$

The quotient is analytic at zero by division of a vanishing numerator. For two companions the corresponding limit is a constant nonzero difference $\rho_j n_j-\rho_i n_i$, since their limiting velocities agree. The quotients stay nonzero for small $s$ uniformly in a neighborhood of the fixed parameters.

Let $Z_i(s)=\partial_\varepsilon y_i(\delta s)|_0$ with velocities fixed. Their initial values and first derivatives vanish. In the scaled equation for $Z_i$, the linear term is $-\delta^2 Df(C_i)Z_i$. Every singular forcing term has the form $\delta^2 f(C_j-C_i)$, equal for positive $\delta$ to $f((C_j-C_i)/\delta)$, an expression analytic across zero. Terms from the acceleration of the primary are regular. Thus $Z_i$ and every fixed finite list of its $s$ derivatives at zero extend analytically. This also follows by differentiating the linear equation a finite number of times.

In $\delta\,\partial_\varepsilon\mathcal U(\delta s)|_0$ the terms involving $Z_i$ hence tend to zero. The direct pair terms from two companions tend to constants. The terms involving body 1 give

$$
 \sum_{j=1}^r\frac{\lambda_{j+1}}{|\rho_j n_j-2s E_3|}
 =\sum_{k\ge0} 2^k M_k s^k.
$$

All limits here are of expressions extended analytically at zero from the positive side. In particular all fixed derivatives in $s$ are legitimate. By (3) the leading term in $T_\ell$ contributes twice the $k$th derivative of this expression after multiplying by $\delta^{k+1}$. Lower derivatives of order $\ge3$ in $T_\ell$ gain positive powers of $\delta$. The unscaled variations of $J_1,J_2$ at fixed velocities grow at most as $O(1/\delta)$, with at worst a simple pole. This follows directly from (2) for $J_1$ and the virial formula and initial energy for $J_2$. In particular they disappear under the scaling, with analytic remainders. This proves (5).

## 4. Consecutive nodes and a full-rank moment system

Here is the algebraic step, stated more generally. Let $m\ge r$ and choose $r$ consecutive zeros $z_1<\cdots<z_r$ of $P_m$. Let $W(z)=\prod_{j=1}^r(z-z_j)$. At $\rho_j=1$ set

$$
 \lambda_{j+1}=\frac{c}{P_{m-1}(z_j)W'(z_j)}. \tag{6}
$$

Choose $c=1$ or $-1$ so that every weight is positive. Such a choice is possible since $P_{m-1}$ alternates in sign on consecutive roots and $W'$ alternates at its simple real roots. For completeness, the three-term recurrence and derivative identity are

$$
 (k+1)P_{k+1}=(2k+1)zP_k-kP_{k-1},\qquad
 (1-z^2)P_k'=(k+1)(zP_k-P_{k+1}).
$$

They follow by differentiating the generating function. Starting with $P_0=1,P_1=z$ the recurrence at the roots and the endpoint values $P_k(\pm1)=(\pm1)^k$ prove strict interlacing by induction. At successive roots of $P_k$ the next polynomial has opposite alternating values to $P_{k-1}$, and it also changes sign in each of the two remaining endpoint intervals. Degree gives exactly one simple root in each interval.

**Cancellation.** At any root $z_j$ of $P_m$, for $1\le s\le r$ the values $P_{m+s}(z_j)$ and $P_{m-s}(z_j)$ are each $P_{m-1}(z_j)$ times the value of a polynomial of degree exactly $s-1$ independent of $j$. This follows by the recurrence in either direction. For $s=1$ the two multipliers are $-m/(m+1)$ and $1$. Each further step multiplies the preceding leading term by $z$ and a nonzero constant.

The interpolation identity for polynomials of degree at most $r-1$ reads

$$
 \sum_{j=1}^r\frac{F(z_j)}{W'(z_j)}=[z^{r-1}]F(z).
$$

It follows by comparing leading coefficients in Lagrange interpolation. Thus (6) yields

$$
 M_{m-r+1}=\cdots=M_{m+r-1}=0,\qquad M_{m+r}\ne0. \tag{7}
$$

Indeed $M_m$ vanishes termwise. The last moment is $c$ times a nonzero leading coefficient which depends only on $m,r$. If $m>r$, shifting the consecutive block by one root reverses the sign of $c$ and hence the sign of this first surviving upper moment.

**Rank.** Keep the masses in (6) fixed as the variables $(\rho,z)$ change. The Jacobian of the $2r-1$ vanishing moments in (7) has row rank $2r-1$. To see it, divide row $k$ by $k+1$, then apply invertible column changes in the two columns at each $j$. The $\rho_j$ derivative is $-(k+1)\lambda_{j+1}P_k(z_j)$ at $\rho_j=1$. The derivative identity above converts the other column to evaluations of $P_{k+1}$. Thus the resulting rows are the two lists of evaluations of $P_k,P_{k+1}$ at the chosen nodes.

Divide both columns at each node by $P_{m-1}(z_j)$. Each row is now the evaluation of a **pair** of polynomials of degree at most $r-1$, recovered uniquely from the $r$ evaluations in each coordinate. The middle row $k=m$ has first polynomial zero and second a nonzero constant. For $k=m-s$, $1\le s\le r-1$, the two degrees are $(s-1,s-2)$, with degree $-1$ denoting zero. For $k=m+s$ they are $(s-1,s)$. Taking the rows in order

$$
 m,\ m-1,\ m+1,\ m-2,\ m+2,\ \ldots,\ m-(r-1),\ m+(r-1)
$$

introduces a new highest degree alternately in the first and second coordinates. This proves row independence, including $r=1$.

In fact one can discard **any one radial column** before testing row independence. A linear relation on the remaining columns produces two polynomials $A,B$ of degrees at most $r-2,r-1$ respectively in the evaluation argument. The $r-1$ retained radial columns force $A=0$ (for $r=1$ it is already zero). The angular columns at all $r$ nodes then give $z_j A(z_j)-B(z_j)=0$, so $B=0$. The increasing degrees just proved make the relation trivial.

## 5. Restoring positive masses

Take $m=3r$. The first index of (7) is $m-r+1=2r+1=2p-1$, exactly the index in (5) at $\ell=1$. The last vanishing moment has index $4r-1$ and the next one has index $4r$. Choose the block of roots so the latter has the prescribed sign. Fix the weights in (6).

At $\delta=0$ the analytic functions $G_1,\ldots,G_{2r-1}$ have a zero of full row rank by Section 4. Hold $\rho_1$ fixed. The remaining columns form an invertible minor. The implicit function theorem continues the zero to all sufficiently small positive $\delta$. The minor stays invertible, $G_{2r}$ retains its nonzero sign, and the distinct-radius conditions from Section 3 hold. Now fix one such $\delta$.

At this fixed separation use the solved controls from Section 1 and replace $G_\ell$ by

$$
 \widehat G_\ell(\varepsilon,\rho,z)=
   \frac{\delta^{k+1}}{2^{k+1}k!}\frac{T_\ell}{\varepsilon},
 \qquad k=2p+\ell-2 .
$$

These functions are analytic across $\varepsilon=0$, with values $G_\ell$ there by Section 2. A second use of the implicit function theorem, on the same columns, continues the first $2r-1$ equations to small **positive** $\varepsilon$. The next function stays nonzero with the prescribed sign. All masses are now positive. The relative positions are distinct and nonzero, so local Newtonian existence gives a collision-free open interval.

The first $2p$ derivatives vanish by the choice of velocities. The triangular identities of Section 2 give vanishing through order $2p+2r-1=4N-7$. At order $2p+2r=4N-6$ all preceding terms are zero, so the sign of the physical derivative is exactly that of $\widehat G_{2r}$, as both scale factors and $\varepsilon$ are positive. The second derivative of the squared separation of body 1 from any companion tends to $8$ for the circular base as $\delta$ tends to zero. The relative speed tends to $2$, the displacement tends to zero and both accelerations are bounded. After fixing a small $\delta$, continuity preserves its positivity for sufficiently small $\varepsilon$. This also witnesses changing shape directly.

Finally the full Jacobian has the invertible block from Section 1 and, after eliminating those columns, the invertible minor in the remaining variables. This is ordinary block elimination of the derivative of the solved equations. At the common zero the triangular changes to the original derivatives remain invertible even when their coefficients vary, since terms from differentiating those coefficients multiply vanishing lower derivatives. The controls and the chosen shape parameters give actual variations of the initial data. Hence the unrestricted initial-data Jacobian has the asserted row rank, also after barycentric centering. The implicit function theorem then permits small changes in **all** the positive masses. No uniform size of that neighborhood as $\varepsilon$ tends to zero is asserted.

## What the cancellation explains

A single Kepler circle gives an independent radial frequency. An array of nearly coincident circles introduces a second mechanism. In the first-order perturbation by positive masses, one body passes the others with a nonzero limiting relative speed. The short-time expansion of each reciprocal separation is the generating function of an orthogonal polynomial. Selecting consecutive roots cancels a long block of derivatives, with enough independent parameters to make the cancellation exact after restoring the interactions.

The [coefficient check](../checks/contact/legendre.py) exercises the interpolation and Jacobian claims in small cases and checks the frequency count. The argument above works for arbitrary $r$ by induction and implicit functions. Neither the small cases nor a time integration is needed to infer the general existence statement.
