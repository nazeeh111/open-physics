# Long contact at a transverse collinear instant

**Theorem proposed for review.** For every $N\ge4$ there are strictly positive Newtonian masses and a nonrigid collision-free solution on an interval about zero for which
$$
 I^{(j)}(0)=0\quad(1\le j\le 6N-13),\qquad
 (-1)^{N-3} I^{(6N-12)}(0)>0 .
$$
At zero the bodies lie on a line and every centered velocity is perpendicular to it. The motion is planar with nonzero angular momentum. The constant-inertia conjecture would concern cancellation at **all** orders. Here the first change is explicitly nonzero.

This raises the necessary cutoff for a test detecting constancy of inertia at one time. The construction uses nearly circular Kepler motions with successively doubled angular frequencies. The tuning includes a term from the acceleration of the primary and the correction to inertia for the moving center of mass. Dropping either changes the expansion.

## 1. The exact equations and the first controls

Let $r=N-2\ge2$ and $k=r+1$ be the number of satellites. Use units $G=1$, primary mass one. Denote the satellite masses by $\epsilon w_i$ for $0\le i\le r$, with $w_0=1$. The primary is separate from this list. Satellite 0 starts at radius one and the other signed initial coordinates are
$$
       b_0=1,\qquad b_j=\sigma_j\delta x_j^{-1/3}
       \quad(1\le j\le r),\qquad \sigma_j\in\{1,-1\}.
$$
Here $\delta>0$ is small, $x_1=1$ and
$$
                    x_{j+1}=4x_j+\delta \alpha_j\qquad(1\le j<r).
$$
The numbers $\alpha_j$ will stay bounded as $\delta$ goes to zero. Write $\tau=t/\delta^{3/2}$, $D=d/d\tau$, $n_0=\delta^{3/2}$ and $n_j=\sqrt{x_j}$ for $j\ge1$. Thus $n_i^2=\delta^3/|b_i|^3$. For satellite positions $y_i$ relative to the primary take
$$
        y_i(0)=(b_i,0),\qquad D y_i(0)=(0,b_i(n_i+v_i)).
$$
The $v_i$ are the first set of controls. All odd derivatives of inertia vanish identically at zero by reflection and time reversal. For fixed small positive $\delta$ and positive $w_i$ the positions are distinct. The solution and its finite jets are analytic in the parameters near $\epsilon=0,\ v=0$. With $s_i=|y_i|^2$ and $f(y)=y/|y|^3$,
$$
 \begin{aligned}
 D^2 y_i&=-\delta^3 f(y_i)+\epsilon g_i,\qquad
 g_i=\delta^3\left(\sum_{j\ne i}w_j f(y_j-y_i)-\sum_jw_j f(y_j)\right),\\
 \mathcal I=I/\epsilon&=\sum_i w_i s_i-
           \frac{\epsilon}{1+\epsilon\sum_i w_i}\left|\sum_i w_i y_i\right|^2,\\
 (D^3+\delta^3 s_i^{-3/2}D)s_i
           &=\epsilon(6D y_i\cdot g_i+2 y_i\cdot Dg_i).
 \end{aligned}                                                       \tag{1}
$$
The last formula follows by differentiation of $s_i$. At zero mass and zero controls the satellite orbits are the circles $Y_i=b_i(\cos n_i\tau,\sin n_i\tau)$. The initial $D^2 s_i$ has derivative $4 b_i^2 n_i$ with respect to $v_i$ there. At such a circle the linearization of the last equation for an initial speed perturbation has operator $(D^2+n_i^2)D$ since $D s_i=0$. Hence the Jacobian of
$$
                 D^{2h}\mathcal I(0)=0\qquad(1\le h\le k)
$$
in the $v_i$ is given by $4w_i b_i^2 n_i (-n_i^2)^{h-1}$. It is invertible by the Vandermonde determinant. Solve these $k$ equations by the analytic implicit function theorem at small $\epsilon$, with the other parameters free near fixed positive data. The solution is $v=0$ at $\epsilon=0$.

## 2. Eliminating the first responses

Use the monic operator $P(D^2)=\prod_{i=0}^r(D^2+n_i^2)$ and the remaining tests
$$
             R_m=(-1)^m D^{2m}P(D^2)D^2\mathcal I(0),\qquad m\ge0 .
$$
After the first $k$ equations have been imposed, successively setting $R_m=0$ is equivalent to vanishing of the next even derivatives in order. Each $R_m$ is zero at $\epsilon=0$ and the coefficient of $\epsilon$ does not depend on the derivative of the controls, by the same linearized Kepler equation.

Here is the pair contribution to this coefficient. For a pair $i,j$ abbreviate
$$
 \begin{aligned}
 \omega&=n_i-n_j,\qquad h=(b_i^2+b_j^2-2b_i b_j\cos(\omega\tau))^{-1/2},\\
 C&=(n_i^2-n_j^2)(b_j^2-b_i^2),\qquad
 S=n_i^2+n_j^2,\qquad p=n_i n_j,\\
 T_{ij}&=\delta^3\big[2D^2 h-C h^3-(S+4p)h\big]
                         +6 n_i^2 n_j^2 b_i b_j\cos(\omega\tau).
 \end{aligned}
$$
Then
$$
   [\epsilon]R_m=(-1)^m D^{2m}
      \sum_{i<j}w_i w_j
           \prod_{\ell\ne i,j}(D^2+n_\ell^2)\,D^2 T_{ij}(0),          \tag{2}
$$
where every differentiation is taken before evaluation at zero.

To check this, start with $P(D^2)D\mathcal I$. The direct force in the last equation of (1) uses
$$
 V_{ij}=(Y_j-Y_i)h^3,\qquad
 A_{ij}=6D Y_i\cdot V_{ij}+2 Y_i\cdot D V_{ij}.
$$
Since $2Y_i\cdot V_{ij}=(b_j^2-b_i^2)h^3-h$ and $A_{ij}+A_{ji}=2Dh$, the pair after applying its other factor gives
$$
  (D^2+n_j^2)A_{ij}+(D^2+n_i^2)A_{ji}
         =D[2D^2h-C h^3-(S+4p)h].
$$
Indeed the remaining first-velocity term is $4(n_j^2 DY_i-n_i^2 DY_j)\cdot(Y_j-Y_i)h^3=-4pDh$. The indirect term coming from the acceleration of the primary is
$$
 B_{ij}=-n_j^2(6D Y_i\cdot Y_j+2Y_i\cdot D Y_j)
             =2 b_i b_j n_j^2(3n_i-n_j)\sin(\omega\tau).
$$
Combining $(D^2+n_j^2)B_{ij}+(D^2+n_i^2)B_{ji}$ with the center correction $-2(D^2+n_i^2)(D^2+n_j^2)D(Y_i\cdot Y_j)$ gives exactly $6 n_i^2 n_j^2 b_i b_j D\cos(\omega\tau)$ by expansion. The self terms vanish. This proves (2).

## 3. A resonance and two smaller harmonics

Use weights $w_j=\eta\lambda_j$ for $1\le j<r$, with $\lambda_1=1$, and $w_r=\eta\delta\lambda_r$. Eventually all $\lambda_j$ are positive and $\eta>0$ is small. At fixed $\delta$, dividing (2) by $\eta$ and setting $\eta=0$ leaves only the pairs $0,j$. We analyze this expression at $\delta=0$ using $z=\sqrt\delta$ as analytic parameter.

Write $x=x_j,\ b=b_j,\ \phi=(\sqrt x-z^3)\tau$. With $h=(1-2b\cos\phi+b^2)^{-1/2}$ the exact pair formula becomes
$$
 \delta^{-3}T_{0j}=2D^2 h-(x-z^6)(1-b^2)h^3
                   -(x+z^6+4z^3\sqrt x)h + 6x b\cos\phi .
$$
The linear term in $b$ cancels identically since
$$
       -2(\sqrt x-z^3)^2-3(x-z^6)-(x+z^6+4z^3\sqrt x)+6x=0 .
$$
The quadratic and cubic terms at $z=0$, treating $b$ temporarily as an independent variable, give
$$
 \begin{aligned}
 \delta^{-3}D^2 T_{0j}={}&42 x^2 b^2\cos(2\sqrt x\,\tau)\\
   &+x^2 b^3\left(\tfrac{15}{4}\cos(\sqrt x\,\tau)
                       +\tfrac{585}{4}\cos(3\sqrt x\,\tau)\right)+O(z^7).
 \end{aligned}                                                        \tag{3}
$$
For example $h=1+b\cos\phi+b^2(1+3\cos 2\phi)/4+b^3(3\cos\phi+5\cos3\phi)/8+O(b^4)$. A check on all three coefficients is the identity $(1-b^2)h^3=(1+2b\partial_b)h$ at fixed angle. At $z=0$ a harmonic of frequency $q\sqrt x$ in degree $d\ge2$ of $h$ therefore receives the multiplier $x^2q^2(2q^2+2d+2)$ in the formal expansion of the right side after the two time differentiations. The terms omitted by taking $z=0$ in the angular frequency and the explicit coefficients start at $z^3 b^2$. As $b=\sigma_j z^2 x^{-1/3}$, the remainder in (3) is analytic after taking any fixed number of time derivatives at zero.

Set $a_j=4^{j-1}$ for $1\le j\le r+1$ and
$$
       P_j(y)=\prod_{\substack{1\le l\le r\\ l\ne j}}(a_l-y).
$$
In (2) at the harmonic $2\sqrt{x_j}$ with $j<r$, the operator for label $j+1$ contributes the factor $x_{j+1}-4x_j=\delta\alpha_j$. For the last label the additional mass factor $\delta$ has the same order effect. Thus, after the preceding division by $\eta$ and evaluation at $\eta=0$, the result in (2) is divisible by $\delta^6$ as a series in $z$. At $z=0$ the quotient is a moment
$$
                          \sum_{y\in S} c_y y^m ,
       \qquad S=\{a_1,\ldots,a_{r+1}\}\cup\{9a_1,\ldots,9a_{r-1}\}.
                                                                    \tag{4}
$$
There are $2r$ distinct nodes. The coefficient $c_y$ is the sum of the contributions at node $y$ in the following table.
$$
 \begin{array}{ll}
 a_{j+1},\ 1\le j<r &
       42\lambda_j a_j^{4/3}\alpha_j
           \displaystyle\prod_{\substack{1\le l\le r\\ l\ne j,j+1}}(a_l-a_{j+1}),\\
 a_{r+1} &42\lambda_r a_r^{4/3} P_r(a_{r+1}),\\
 a_j,\ 1\le j<r &\tfrac{15}{4}\sigma_j\lambda_j a_j P_j(a_j),\\
 9a_j,\ 1\le j<r &\tfrac{585}{4}\sigma_j\lambda_j a_j P_j(9a_j).
 \end{array}                                                          \tag{5}
$$
In particular the third row can contribute at a node already listed in the first row. This overlap is included.

## 4. Solving the moment conditions

Write $Q(y)=\prod_{t\in S}(y-t)$. The vectors
$$
                        c_y=\frac{A y+B}{Q'(y)}                    \tag{6}
$$
annihilate the powers $m=0,\ldots,2r-3$. Their moment at $m=2r-2$ equals $A$. These identities follow by taking the leading coefficient in Lagrange interpolation at the $2r$ nodes. Conversely the displayed vectors exhaust the kernel by the Vandermonde rank.

Only two coefficients are fixed once the sign $\sigma_1$ is chosen. At $a_1=1$ and $9a_1=9$ these have ratio
$$
                        c_9/c_1=39P_1(9)/P_1(1)<0 .
$$
Indeed only the factor with $a_l=4$ in $P_1$ changes sign. Also $Q'(1)$ and $Q'(9)$ are both negative, since the only node strictly between 1 and 9 is 4. Thus these two fixed coefficients uniquely specify $A,B$, with $A\ne0$ and the zero of $Ay+B$ strictly between 1 and 9. Reversing $\sigma_1$ reverses both $A,B$. Choose it so $\operatorname{sgn} A=(-1)^{r-1}$.

All required coefficients at nodes larger than 9 are nonzero. The coefficient of $\lambda_r$ at $a_{r+1}$ has sign $(-1)^{r-1}$ by the product formula, matching (6) since this node is largest. Thus $\lambda_r>0$. For each $2\le j<r$ the last row of (5) determines a nonzero signed weight $\sigma_j\lambda_j$, so choose the sign and a positive $\lambda_j$ accordingly. Take $\sigma_r=1$, which does not enter (5). The coefficients at $a_2,\ldots,a_r$ now determine all the $\alpha_j$, since the first row has nonzero multiplier for each one after the third row has been subtracted.

The Jacobian to the first $2r-2$ moments in the $2r-2$ variables
$$
                  \lambda_2,\ldots,\lambda_r,\quad
                  \alpha_1,\ldots,\alpha_{r-1}
$$
is invertible. In fact the change to the coefficients at the nodes other than 1 and 9 is block triangular with the nonzero diagonal entries just used. The map from these coefficients to the moments has an ordinary square Vandermonde matrix on the remaining nodes. This also covers $r=2$, where there are no intermediate weights.

## 5. From the boundary calculation to positive masses

The implicit steps are sequential. This avoids any need for joint regularity at a configuration with coincident positions.

1. In (2) retain the outer pairs as in Section 3, including their $\lambda_j$ and the final factor $\delta$. Divide by $\delta^6$ and use the analytic extension at $z=0$ proved above. The moment Jacobian gives a real analytic solution of the $2r-2$ equations for all sufficiently small positive $z$. The weights are positive, the Jacobian stays invertible and the next test has sign $(-1)^{r-1}$.
2. Fix such a positive $z$. All leading radii are now distinct and nonzero, and all satellite positions are distinct. The quotient $[\epsilon]R_m/\eta$ from (2) is analytic at $\eta=0$, since every pair involves at least one inner satellite. After the same fixed positive scale division the implicit function theorem permits small positive $\eta$. Keep one such choice, with the same strict conditions.
3. With $z,\eta$ fixed positive, all masses except for their common factor $\epsilon$ are positive and the $k$ speed equations in Section 1 are regular in a neighborhood of these data. Use the already solved speeds as analytic functions of the other variables and $\epsilon$. The tests $R_m/(\epsilon\eta\delta^6)$ extend analytically to zero in $\epsilon$, where their values were calculated in the previous step. A final application of the same theorem permits strictly positive $\epsilon$. All initial positions remain distinct. There is a common interval for the last analytic perturbation on which all solutions are regular.

Hence $k+2r-2=3r-1$ successive even derivatives of $I$ vanish at zero. The next test $R_{2r-2}$ has positive operator sign $(-1)^{2r-2}=1$, and all its lower derivatives vanish. Thus it gives the sign of $D^{6r}I$. Changing from scaled time to physical time and undoing the inertia normalization use positive factors. All odd derivatives vanish by the initial reflection. The directions were chosen so that every limiting satellite circulates in the positive sense, hence the angular momentum divided by $\epsilon$ has a positive limit in the last step. This proves the theorem.

The argument concerns a short real interval and exact local jets. In particular, it does not provide a nonrigid motion of constant inertia.

## 6. The same inertia at prescribed symmetric times

**Corollary.** For each $N\ge4$, let $m=3(N-2)$. Prescribe any $m$ distinct positive numbers $t_j$. There exists a nonrigid positive-mass Newtonian solution, regular on an interval containing all the times $\pm t_j$, whose inertia is the same at these $2m=6N-12$ times. Each crossing has nonzero slope. The origin of time may be translated freely. The masses can depend on the times.

Here is why the needed rank statement survives the limiting construction. The first $k$ speed equations have invertible speed Jacobian. After solving them, the remaining $2r-2$ equations have invertible Jacobian in the weights and detunings by the three implicit steps. The Schur complement therefore gives a nonsingular full Jacobian. The operator combinations defining the $R_m$ are triangular changes of the even derivative list with nonzero diagonal. At a common zero, derivatives of the change-of-basis coefficients multiply zero. The resulting rank is hence also full for the even derivatives of the physical inertia through order $2m-2$. The parameters used include masses as well as initial conditions.

By evenness, in a neighborhood of the constructed data write $I(t)=f(t^2)$ with $f$ real analytic jointly in its argument and the parameters. Let $c\ne0$ be the coefficient of $t^{2m}$ in the example. Use the first $m-1$ nonconstant Taylor coefficients of $f$ as local coordinates on our parameter domain, by the full rank just proved. Include also an unknown common level $h$, using $f(0)-h$ as the last coordinate. Write these $m$ coordinates as $b_0,\ldots,b_{m-1}$ in order of power. Then
$$
                  f(s)-h=\sum_{i=0}^{m-1} b_i s^i+s^m g(s,b),
                 \qquad g(0,0)=c .
$$
Put $s=\rho T,\ b_i=\rho^{m-i}d_i$ and divide by $\rho^m$. At $\rho=0$, requiring zeros at $T=t_j^2$ amounts to choosing the lower coefficients of $c\prod_j(T-t_j^2)$. The Jacobian in the $d_i$ is the invertible Vandermonde matrix. For small positive $\rho$ the implicit function theorem retains all these zeros and they remain simple by continuity. Thus the times $\pm\sqrt\rho\,t_j$ have the same inertia with nonzero derivative. The transformation $q(t)\mapsto\rho^{-1/3} q(\sqrt\rho\,t)$ preserves the masses and Newton's law and gives the prescribed times. The reflection at zero, nonzero angular momentum and positivity are preserved.

The symmetry of the observation times is important here. [A different construction](observations.md) permits arbitrary distinct times with a smaller count and zero angular momentum.
