# Long contact in space with independent derivative controls

**Theorem proposed for review.** Let $N\ge4$ and $d=6N-10$. On a nonempty open set of positive mass vectors there are Newtonian solutions in three-space, regular about time zero, satisfying
$$
 I^{(j)}(0)=0\quad(1\le j<d),\qquad
                  (-1)^{N-2} I^{(d)}(0)>0 .
$$
At fixed masses the differentials of the first $d-1$ inertia derivatives with respect to initial position and velocity data are linearly independent there. The initial positions are in a plane and the velocities normal to it. At other nearby instants the configuration has full spatial rank. The angular momentum is nonzero.

In particular a test based on consecutive inertia derivatives through order $L$ at one instant requires $L\ge 6N-10$ to decide constancy for all states. At these same masses and inertia there is a planar relative equilibrium. Minimize the positive potential on the centered planar inertia sphere. The potential diverges at collisions, so there is a regular minimizer, and the multiplier equation gives a central configuration with positive multiplier $U/I$. Rotating it with angular speed $\sqrt{U/I}$ realizes the constant motion. Thus even the level and all derivatives up to order $d-1$ can agree between a rigid motion and a changing one.

For each mass vector in the open set and any prescribed $6N-10$ distinct real times there are nonconstant motions with exactly the same inertia at all those times and with nonzero derivative there. The interval of existence can be taken to contain their entire span.

The construction starts with [the transverse collinear calculation](transverse-contact.md). The key additional variable is the angle between two circular orbit planes. It separates the coefficients at frequencies one and three times the angular speed. Then a second set of rotation variables separates the odd derivatives. The second step is needed for the rank claim and arbitrary observation times. It is not a consequence of the first.

## 1. Tilting the circles

Keep $r=N-2\ge2$, $k=r+1$, the primary of mass one, the $k$ satellites of masses $\epsilon w_i$, scaled time $\tau$, $D=d/d\tau$, $\mathcal I=I/\epsilon$, and the parameters $x_j,\alpha_j,b_j,\sigma_j,n_j$ and $z=\sqrt\delta$ of the collinear construction. In particular
$$
 \begin{aligned}
 b_0&=1,\qquad b_j=\sigma_j z^2 x_j^{-1/3},\qquad n_0=z^3,\qquad n_j=\sqrt{x_j},\\
 x_1&=1,\qquad x_{j+1}=4x_j+z^2\alpha_j,\qquad
 w_0=1,\quad w_j=\eta\lambda_j\ (1\le j<r),\quad w_r=\eta z^2\lambda_r,\quad
 \lambda_1=1.
 \end{aligned}
$$
At zero mass let $Y_0=(\cos n_0\tau,\sin n_0\tau,0)$. For $j\ge1$, write
$$
 Y_j=b_j\,\mathcal R(\psi_j)
 \big(c_j\cos(n_j\tau+\phi_j),\
       \sin(n_j\tau+\phi_j),\
       \sqrt{1-c_j^2}\cos(n_j\tau+\phi_j)\big),
$$
where $0<c_j<1$ and $\mathcal R$ rotates the first two coordinates counterclockwise, leaving the third fixed. Use these circles for the initial data at all parameters, with two additional velocity controls per satellite. At zero time add
$$
            v_i\,\partial_{\phi_i}Y_i+u_i Y_i
$$
to $D Y_i$, with $\partial_{\phi_0}Y_0$ meaning the derivative in the argument of the outer circle. The primary-relative positions and velocities define the centered state by subtracting the barycenter and its velocity. After initialization solve the full equations (1) of the collinear calculation.

The base choices are $u_i=\phi_j=\psi_j=0$. These are the data invariant under time reversal followed by reflection of the second coordinate. The other parameters are unchanged by this involution. At the base choices all odd derivatives of inertia vanish. In fact the even derivatives are even under simultaneous negation of the $u,\phi,\psi$ variables and the odd derivatives are odd. The two Jacobian blocks decouple.

Solve for $v_i,u_i$ by setting the first $k$ even and first $k$ odd derivatives to zero. At $\epsilon=0$ the speed block is the Vandermonde block from the collinear calculation. The radial block for $D^{2h-1}\mathcal I$ is
$$
               2w_i b_i^2(-n_i^2)^{h-1},\qquad 1\le h\le k .
$$
This follows from the initial derivative of $|Y_i|^2$ and the same third-order scalar Kepler equation. These blocks are invertible at fixed small positive $z,\eta$ for the parameters under consideration. At $\epsilon=0$ the solution of the low equations is $u=v=0$ even when the phases and angles vary. Uniqueness preserves the stated reflection when the phases vanish and $\epsilon$ changes.

Write $P(D^2)=\prod_{i=0}^r(D^2+n_i^2)$. As in the collinear proof, after solving the low equations test the remaining even and odd derivatives with
$$
 R_m=(-1)^m D^{2m} P(D^2)D^2\mathcal I(0),\qquad
 O_m=(-1)^m D^{2m} P(D^2)D\mathcal I(0).
$$
They vanish at $\epsilon=0$. Their coefficients of $\epsilon$ use only the unperturbed circles, since the linearized speed and radial responses are annihilated by $P(D^2)D$. This holds also when taking derivatives in the phase variables. After dividing the first-order coefficients by $\eta$ and setting $\eta=0$ at fixed $z>0$, only outer-inner pairs remain. Write $\Lambda_j=\lambda_j$ for $j<r$ and $\Lambda_r=z^2\lambda_r$ for the remaining weight factors.

## 2. The exact response to a single pair

For a pair $0,j$ set $b=b_j,\ c=c_j,\ n=n_j,\ \nu=n_0$, and use angles $s=\nu\tau-\psi_j,\ t=n\tau+\phi_j$. Introduce
$$
 F=c\cos s\cos t+\sin s\sin t,\qquad
 h=(1-2b F+b^2)^{-1/2},\qquad D=\nu\partial_s+n\partial_t .
$$
Thus $Y_0\cdot Y_j=b F$. Before applying the remaining factors $\prod_{\ell\ne j,\ 1\le\ell\le r}(D^2+x_\ell)$, the first-order term of $P(D^2)D\mathcal I$ for this pair, after removal of its weight $\Lambda_j$ and the common factor $z^6=\delta^3$, is
$$
 \begin{aligned}
 H={}&2D^3h-(n^2+\nu^2)Dh
            +4(n^2\nu\partial_s+\nu^2 n\partial_t)h\\
     &-(n^2-\nu^2)D\big((1-b^2)h^3\big)+6n^2 b D F .              \tag{1}
 \end{aligned}
$$
The even tests use $DH$ instead. To verify (1), the direct pair calculation of the collinear proof is unchanged through $A_{0j}+A_{j0}=2Dh$. Its additional first-velocity term is now
$$
   4(n^2 DY_0-\nu^2 DY_j)\cdot(Y_j-Y_0)h^3
              =4(n^2\nu\partial_s+\nu^2 n\partial_t)h .
$$
For the indirect and center correction, the calculation is linear in $F$ and its partial derivatives. Decompose $F$ as $(c+1)\cos(s-t)/2+(c-1)\cos(s+t)/2$. The identity for the difference of arguments used in the collinear proof applies to their sum by replacing $n,t$ by $-n,-t$. The coefficient before division by $\delta^3$ is $6n^2\nu^2 b D F$ and $\nu^2=\delta^3$.

Write $h=\sum_{l\ge0}b^l h_l(F)$ near $b=0$. The identity $(1-b^2)h^3=(1+2b\partial_b)h$ holds at fixed angles. The constant and linear terms in (1) vanish identically, the latter by the two harmonics just considered. For degree $l\ge2$ the operator on $h_l$ is
$$
  \mathcal L_l=2D^3-\big[n^2+\nu^2+(2l+1)(n^2-\nu^2)\big]D
                              +4(n^2\nu\partial_s+\nu^2 n\partial_t).
                                                                    \tag{2}
$$
At zero phases $s=\nu\tau,\ t=n\tau$. To the first two nonzero orders of $DH$ we may use $\nu=0$ in (2) and $s=0$ in the harmonics. The error is $O(z^3 b^2)=O(z^7)$ in any fixed time jet. Since $h_2=(3F^2-1)/2$ and $h_3=(5F^3-3F)/2$, this gives
$$
 \begin{aligned}
 DH={}&42 n^4 c^2 b^2\cos(2n\tau)\\
      &+ n^4 b^3\left[
       \tfrac{15}{4} c(5c^2-4)\cos(n\tau)
       +\tfrac{585}{4} c^3\cos(3n\tau)\right]+O(z^7).             \tag{3}
 \end{aligned}
$$
Indeed $D\mathcal L_l$ at $\nu=0$ multiplies $\cos(qt)$ by $n^4 q^2(2q^2+2l+2)$. The time jets are analytic in $z$ including the dependence of $x_j$ on $z$.

## 3. Every even derivative through order $6r$

Use $a_j=4^{j-1}$ and the nodes
$$
 S=\{a_1,\ldots,a_{r+1}\}\cup\{b_j^*:1\le j<r\},\qquad b_j^*=9a_j .
$$
They have the order $1,4,9,16,36,64,\ldots,9a_{r-1},a_{r+1}$, ending at $a_{r+1}$. Put
$$
 Q(y)=\prod_{t\in S}(y-t),\qquad P_j(y)=\prod_{\substack{1\le l\le r\\l\ne j}}(a_l-y).
$$
For each $j<r$ the harmonic $2n_j$ in (3) receives the extra factor $z^2\alpha_j$ from the operator of label $j+1$. At $j=r$ the weight contains the extra $z^2$ instead. Consequently after dividing the first-order expression at $\eta=0$ by $z^{12}$, the limit of $R_m$ in the sense of Section 1 is a moment $\sum_{t\in S} A_t t^m$. More explicitly the input to this limit is $[\epsilon]R_m/\eta$ evaluated at $\eta=0$. The powers are $z^6$ from (1) times $z^6$ from the first nonzero surviving order of (3). The four contributions are
$$
 \begin{aligned}
 F_j&=\tfrac{15}{4}\sigma_j\lambda_j a_j c_j(5c_j^2-4)P_j(a_j)
                              &&\text{at }a_j,\quad j<r,\\
 B_j&=\tfrac{585}{4}\sigma_j\lambda_j a_j c_j^3 P_j(b_j^*)
                              &&\text{at }b_j^*,\quad j<r,\\
 T_j&=42\lambda_j a_j^{4/3} c_j^2\alpha_j
     \prod_{\substack{1\le l\le r\\l\ne j,j+1}}(a_l-a_{j+1})
                              &&\text{at }a_{j+1},\quad j<r,\\
 T_r&=42\lambda_r a_r^{4/3} c_r^2 P_r(a_{r+1})
                              &&\text{at }a_{r+1}.
 \end{aligned}                                                       \tag{4}
$$
At a shared node add the two contributions. Put $F_r=0$. The targets are
$$
              A_t=\frac{K}{Q'(t)}\quad(t\in S),\qquad
                     \operatorname{sgn} K=(-1)^{r-1}.               \tag{5}
$$
Lagrange interpolation then gives zero moments $m=0,\ldots,2r-2$ and moment $K$ at $2r-1$.

The first two special nodes $1,9$ receive only $F_1,B_1$, respectively. They fix $c_1$ by
$$
            \frac{B_1}{F_1}
             =39\frac{P_1(9)}{P_1(1)}\frac{c_1^2}{5c_1^2-4}
             =\frac{Q'(1)}{Q'(9)} .
$$
Here $P_1(9)/P_1(1)<0$, while $Q'(1)/Q'(9)>0$. On $0<c_1<2/\sqrt5$ the left ratio is strictly increasing from zero to infinity with nonzero derivative. Take this unique $c_1$. Since $\lambda_1=1$, the sign $\sigma_1$ can be chosen to give the required sign of $K=Q'(1)F_1$.

For the moment leave $0<c_j<1$ arbitrary for $2\le j\le r$. For $2\le j<r$ the sign $\sigma_j$ and positive $\lambda_j$ give the required $B_j$. At the largest node $P_r(a_{r+1})$ has sign $(-1)^{r-1}$, so $\lambda_r$ can be chosen positive and $\sigma_r$ is free. The values of $T_j$ for $j<r$ are prescribed after subtracting $F_{j+1}$ at their respective nodes. They determine real $\alpha_j$ with nonzero multipliers.

**The weights can now be fixed.** The variables for the higher even equations are just the $r$ cosines $c_i$ and the $r-1$ detunings $\alpha_j$. Their Jacobian to the $2r-1$ vanishing moments is invertible. In fact a variation keeping all those moments zero must give a variation of (5) for some variation of $K$, by the Vandermonde rank. The ratio at $1,9$ forces the variation of $c_1$ to vanish, and then that of $K$. The $B_j$ for $2\le j<r$ force all the corresponding cosine variations to vanish, and $T_r$ does the same for $c_r$. The $T_j$ for $j<r$ then force all detuning variations to vanish. This proves invertibility independently of the remaining choice of cosines.

## 4. Independent odd derivatives

The $2r$ higher odd tests are $O_m$ for $0\le m\le 2r-1$. We analyze their Jacobian in the $2r$ angles $\phi_j,\psi_j$ at zero phases. Work successively at $\epsilon=0$ after taking the coefficient of $\epsilon$, and at $\eta=0$ after division by $\eta$. For each $j$ use the independent directions
$$
          n_j\partial_{\phi_j},\qquad
          \mathcal T_j=\partial_{\phi_j}-c_j\partial_{\psi_j}.
$$
Scale the first direction's output by $z^{-12}$. To the needed order $n_j\partial_{\phi_j} H=DH+O(z^7)$ since $D-n_j\partial_{\phi_j}=\nu\partial_s$ on this term and $H=O(b^2)$. Thus the first direction gives exactly the moments from label $j$ in (4).

For the second direction we need the first dependence on $\nu$. On functions of the two angles $\mathcal T_j=\partial_t+c_j\partial_s$, so
$$
                 \mathcal T_j F=(1-c_j^2)\cos t\sin s .
$$
This commutes with (2) in the sense that the constant-coefficient differential operators commute before evaluation. At zero phases, for $l=2$ the differentiated coefficient $\mathcal T_j h_2$ starts at first order in $s$ with
$$
                  \frac{3c_j(1-c_j^2)}2 (1+\cos 2t)s .
$$
Applying (2), then setting $s=\nu\tau,\ t=n_j\tau$, gives
$$
 \mathcal T_j H=b_j^2\nu\,\frac{3c_j(1-c_j^2)}2
     \left(28 n_j^3 \tau\sin(2n_j\tau)
                -26n_j^2\cos(2n_j\tau)-2n_j^2\right)
         +O(z^9).                                                   \tag{6}
$$
Indeed the terms differentiating once in $s$ have operator $\nu n_j^2(6\partial_t^2-2)\partial_s$ to first order in $\nu$. Those not differentiating in $s$ have operator $n_j^3(2\partial_t^3-6\partial_t)$ at order zero. Higher degrees $l\ge3$ of $h$ have phase variation zero at $s=0$, so contribute $O(\nu b_j^3)$ or smaller. Terms of order $\nu^2 b_j^2$ are smaller too. These estimates hold after each fixed time differentiation.

Scale the second direction's output by $z^{-13}$ for $j<r$ and $z^{-15}$ for $j=r$. These exponents include $z^6$, $b_j^2\nu$ of order seven, and for $j=r$ the extra $z^2$ in $\Lambda_j$. The resulting leading columns have a convenient description by duality. A row combination is a polynomial $p$ of degree at most $2r-1$, where row $m$ corresponds to $y^m$. On a cosine at frequency $\omega$ it evaluates $p(\omega^2)$, after taking the sign $(-1)^m$ into account. On $\tau\sin(\omega\tau)$ it gives $-2\omega p'(\omega^2)$ by differentiating in the frequency. Before this evaluation we must multiply by $P_j$ for the other inner factors.

Suppose a polynomial $p$ annihilates every limiting column. From the first directions,
$$
  F_j p(a_j)+ B_j p(b_j^*) + T_j p(a_{j+1})=0\quad(j<r),\qquad
                 p(a_{r+1})=0 .                                    \tag{7}
$$
Summing with the last row multiplied by $T_r$ gives $\sum_{t\in S}p(t)/Q'(t)=0$, so $\deg p\le 2r-2$ by interpolation. From (6), with $g_j=P_j p$, we obtain
$$
       -112 a_j^2 g_j'(4a_j)-26a_j g_j(4a_j)-2a_j g_j(0)=0 .
$$
For $j<r$ this says
$$
 p(a_{j+1})=\beta_j p(0),\qquad
 \beta_j=\frac1{14}\prod_{\substack{1\le l\le r\\ l\ne j,j+1}}
                    \frac{a_l}{a_l-a_{j+1}} .                       \tag{8}
$$
In particular consecutive $\beta_j$ have opposite signs. Write $A=a_{r+1}$. For $j=r$ we have $p(A)=0$ from (7), and (6) gives
$$
                  p'(A)=-\frac{P_r(0)}{56 a_r P_r(A)}p(0).         \tag{9}
$$

### Choosing the remaining inclinations

Use Lagrange interpolation on the full $2r$ nodes. The following procedure uniquely determines the polynomial from $p(0)$ if it satisfies (7)–(8), even without (9). The values at $a_2,\ldots,a_{r+1}$ are fixed by (8) and $p(A)=0$. The equations (7) for $2\le j<r$ give the values at $b_j^*$. The remaining values are $p(1)$ and $p(9)$. They are determined by (7) for $j=1$ and by
$$
                  p(0)=-Q(0)\sum_{t\in S}\frac{p(t)}{t Q'(t)} .
$$
Indeed the two unknowns divided by their respective $Q'$ values enter with equal coefficients in the first equation after division by $K$, and with distinct coefficients in the second. In particular if $p(0)=0$ then $p=0$. Normalize any nonzero candidate by $p(0)=1$.

For $r=2$ the procedure gives
$$
           p(1)=325/448,\qquad p(4)=1/14,\qquad
           p(9)=-29/64,\qquad p(16)=0.
$$
Then $p'(16)=55/336$ whereas (9) requires $1/3360$. This is impossible.

For $r\ge3$ vary $c_2$ in $(0,1)$, always choosing the weights and detunings to achieve the same target (5) before taking the fixed-mass Jacobians. All $B_j$ and $T_r$ are fixed. The value of $F_2$ varies strictly since
$$
       F_2/B_2=\frac{P_2(a_2)}{39P_2(9a_2)}(5-4/c_2^2).
$$
The change of $F_2$ at $a_2$ is compensated by $T_1$. No other coefficient changes. The value $p(b_2^*)$ varies strictly by (7), because $p(a_2)=\beta_1\ne0$. Apart from this value only $p(1),p(9)$ can change. For two different choices consider the differences $d_t$ of $p(t)/Q'(t)$, supported on $1,9,36$. They are not all zero, while
$$
             \sum d_t=0,\qquad \sum d_t/t=0 .
$$
The first identity follows from (7), the second from the fixed $p(0)$. Hence $\sum d_t/(A-t)\ne0$. In fact the rational function $\sum d_t/(y-t)$ over the common cubic denominator has a numerator of degree at most one, vanishing at zero and not identically zero. Since $p(A)=0$, the interpolation formula for $p'(A)$ shows that its change is precisely $Q'(A)\sum d_t/(A-t)$.

The right side of (9) is fixed. Therefore at most one choice of $c_2$ can permit a nonzero annihilator. Take any other choice. The limiting matrix of the $2r$ odd columns is invertible. We may choose the remaining inclinations arbitrarily in the open range, and we can ensure that the unit vectors $(c_i,\sqrt{1-c_i^2})$ for $i=1,2$ are distinct by avoiding equality. For $r=2$ the value of $c_2$ is also free.

## 5. Positive masses and the rank of the full derivative map

Now fix the chosen positive $\lambda_j$ and the signs. As in the collinear proof, solve first at $\eta=0$ for small positive $z$ using the normalized first-order expressions and the even Jacobian from Section 3. Then keep $z$ fixed and continue to small positive $\eta$, and finally keep $z,\eta$ fixed and continue to small positive $\epsilon$ using the analytic speed and radial elimination from Section 1. The variables in these higher even solves are the $c_i$ and $\alpha_j$. The lower solutions keep $u=0$ on the reflection set. The higher odd equations vanish on it as well. The scaled odd Jacobian from Section 4 stays invertible by continuity at each step, since the leading expansions apply to the derivatives before evaluation. After choosing positive parameters all divisions of rows and columns have used nonzero scalars. The order of limits does not require analytic continuation at colliding data.

The first $k$ even and $k$ odd derivatives were eliminated directly. We have now set $2r-1$ additional even derivatives and $2r$ additional odd derivatives to zero. This makes $3r$ even and $3r+1$ odd derivatives, precisely orders 1 through $6r+1$. The next test $R_{2r-1}$ has leading normalized value $K$ from (5). Because of the sign $(-1)^{2r-1}$ in its definition, the first nonzero derivative at order $6r+2=6N-10$ has sign $(-1)^r$. All changes to physical units and the unscaled inertia have positive factors.

At the solution the first blocks and the two higher blocks are nonsingular, so the full Jacobian before low-order elimination is nonsingular by the Schur complement. The transformations from the actual derivatives are triangular and have nonzero diagonal, since terms differentiating a coefficient of the operator multiply a vanishing derivative. At fixed $\epsilon,\eta,z,\lambda$ the parameters in these Jacobians change positions and velocities only. Thus full row rank holds at fixed positive masses. Now the implicit function theorem allows masses to vary in an open neighborhood with the strict conditions preserved. Although the numerical values of the weights were chosen to locate a solution, the controls for continuing it use no changes of mass.

The angular momentum is nonzero at the chosen data. Indeed the outer mass gives a nonzero leading contribution after division by $\epsilon$, and the inner contributions tend to zero as $\eta\to0$ at fixed positive $z$. The center correction tends to zero as $\epsilon\to0$. To see spatial rank, use the three relative vectors of the outer satellite and inner labels 1 and 2. After dividing the columns by $b_0,b_1,b_2$, respectively, the derivative of their determinant at zero is, up to sign,
$$
    (n_1+v_1-c_1(n_0+v_0))\sqrt{1-c_2^2}
       -(n_2+v_2-c_2(n_0+v_0))\sqrt{1-c_1^2}.
$$
In the sequential limit this becomes $\sqrt{1-c_2^2}-2\sqrt{1-c_1^2}$. The choice of $c_2$ can avoid this additional single equation. The derivative remains nonzero for the positive data. Full spatial rank follows for all sufficiently small nonzero times. The implicit continuation in the masses may keep the reflection symmetry since the even variables already give full rank on that subset and the odd equations vanish there.

## 6. Arbitrary observation times

At any of the fixed mass vectors just obtained, the first $d-1$ nonconstant Taylor coefficients of $I$ can be used as independent local parameters. Add an unknown level $h$ and use $b_0=I(0)-h$ as one further coordinate. With these $d$ coordinates, near the chosen initial state,
$$
           I(t)-h=\sum_{j=0}^{d-1} b_j t^j+t^d f(t,b),\qquad f(0,0)\ne0 .
$$
For distinct prescribed real $T_1,\ldots,T_d$ put $t=\rho T$ and $b_j=\rho^{d-j}w_j$. Divide by $\rho^d$. At $\rho=0$ vanishing at the $T_i$ is the choice of the lower coefficients of $f(0,0)\prod_i(T-T_i)$, with invertible Vandermonde Jacobian. Continue to sufficiently small positive $\rho$ and retain simplicity by continuity. The common analytic interval contains the whole rescaled time span. The Newtonian transformation $q(t)\mapsto\rho^{-2/3}q(\rho t)$ now gives the requested times with the same masses. Each slope remains nonzero. This proves the observation statement and completes the construction.
