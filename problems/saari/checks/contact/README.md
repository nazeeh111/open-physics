# Two certificates for long contact in three dimensions

A trajectory may have high-order contact with a value of inertia while its shape changes rapidly. Here are two exact tests of the constructive argument. They do not use the implicit function theorem with unspecified small parameters. The input boxes and the error bounds are explicit.

## What the examples certify

**Five bodies.** There are five distinct positive masses with zero total angular momentum about the center of mass, full spatial rank initially and inertia derivatives 1 through 13 exactly zero at time zero. The Taylor coefficient of degree 14 lies strictly between $10^{-71}$ and $2\cdot10^{-71}$. In the time interval $0\le t\le1/500$ there is no collision, an edge more than triples in length between the two endpoints, and $|I(t)/I(0)-1|<10^{-20}$ throughout.

**Seven bodies.** The initial positions have full spatial rank. Inertia derivatives 1 through 21 vanish exactly at zero. The Taylor coefficient of degree 22 lies strictly between $8\cdot10^{-126}$ and $9\cdot10^{-126}$. A squared edge length has strictly positive second derivative there. The seven-body example does not impose zero angular momentum.

Both examples use $G=1$. The small coefficients depend on the units. Their nonvanishing and the number of preceding exact cancellations are the key information.

## Encoding the initial conditions

Number the primary 0 and set its mass to one and its initial position and velocity to zero before centering. The other masses equal $\varepsilon$ times the weights of the light bodies. Body 1 has weight one, position $E_1$ and unit tangent $E_3$ in the standard orthonormal basis of real three-space. The remaining bodies have positions

$$
 q_{j+1}=E_1+\delta\rho_j n_j,\qquad |n_j|=1,\qquad \rho_1=1 .
$$

Their unit tangents are obtained by projecting $s E_2-E_3$ onto the plane perpendicular to their position and normalizing. For each light body use its unit tangent $b_i$ to set

$$
 v_i=(1+u_i)b_i/\sqrt{|q_i|}+v_i^{\rm rad}\,q_i/|q_i| .
$$

For five bodies $\varepsilon=10^{-55}$. The three companion weights are the positive integers in [five.json](five.json) divided by $10^{32}$. Write $n_j=(\sqrt{1-y_j^2-z_j^2},y_j,z_j)$ with $y_2=-1/20$, $y_3=0$. The 16 unknowns in order are the four $u_i$, the four radial speeds, $\rho_2,\rho_3,z_1,z_2,z_3,\delta,s,y_1$. Take a closed box of radius $10^{-104}$ in the maximum norm about the listed decimal center.

For seven bodies $\varepsilon=10^{-95}$, $\delta=1/1000$, $s=0$. The five companion weights are specified in [seven.json](seven.json) with their common denominator. The first two entries of each $n_j$ are $\sqrt{1-z_j^2}$ times the respective unit direction

$$
 (-1,0),\quad (-3,4)/5,\quad (5,-12)/13,\quad (3,4)/5,\quad (1,0).
$$

The 21 unknowns are the six $u_i$, six radial speeds, four free radii $\rho_2,\ldots,\rho_5$ and five $z_j$. The closed box radius is $10^{-166}$. Each decimal center in these two data files is an exact rational number. The initial state that satisfies the equations is a root in the indicated box.

## The root and the Taylor coefficients

For each pair let $x_{ij}=q_i-q_j$, $v_{ij}=v_i-v_j$, $w_{ij}=m_i m_j$, and let $M$ be total mass. The equations are the vanishing of

$$
 \sum_{i<j}w_{ij}x_{ij}\cdot v_{ij},\qquad
 M^{-1}\sum_{i<j}w_{ij}|v_{ij}|^2-U_0,\qquad U_1,\ldots,U_d ,
$$

where $U_k$ denotes a Taylor coefficient of the positive potential $U$. Here $d=11$ or $19$, respectively. For five bodies add all three entries of $\sum_{i<j} w_{ij}x_{ij}\times v_{ij}=M L$. The first displayed sum equals $MI'/2$ and the second equals $I''/2$. Higher orders follow from $I'''=2U'$.

The recurrence in [check.py](../jets/check.py) computes ordinary Taylor coefficients from all pair forces, including the acceleration of the primary. For a squared distance $s$ and $b=s^{-3/2}$ use $a=sb=s^{-1/2}$ and $2a'=-s'b$. Thus at order $k>0$, $a_k=-\sum_{j=1}^k j s_j b_{k-j}/(2k)$. Recover $b_k$ by division by $s_0$. Convolution with the displacements gives the accelerations. Division by $(k+1)(k+2)$ gives the next position coefficients. Differentiating the recurrence by the product and chain rules encloses every partial derivative of the system.

Let the unknown vector be $x$, the box $B$ with center $c$ and radius $r$, and the equation map $F$. Form a rounded decimal approximate inverse $C$ of the midpoint derivative. Only the resulting finite rational matrix is used. The checkers use outward integer intervals with denominators $10^{385}$ and $10^{535}$, respectively. They check

$$
 \|CF(c)\|_\infty < r/32,\qquad
 \sup_{x\in B}\|1-C\,DF(x)\|_\infty<1/32 .
$$

The matrix norm is the maximum absolute row sum. These inequalities prove that $x\mapsto x-CF(x)$ contracts the box strictly into itself. They also prove $C$ and $DF$ invertible, so the fixed point is a unique exact root there. Both checks enclose the first nonzero coefficient directly from the inertia pair formula and again from $2U_{d+1}/((d+2)(d+3))$. In the five-body case this is the coefficient of degree 14, in the seven-body case degree 22. Nonzero determinants of position triples certify full spatial rank.

## A continuous-time bound for the five-body state

Let $T=1/500$. First follow the straight paths at the initial velocities. Their pair distances exceed $1/8000$ for all $0\le t\le T$. To verify it split the interval into 128 equal parts. On one part let $a,b$ be a pair displacement at the two endpoints. The square between them is a Bernstein polynomial with coefficients $|a|^2,a\cdot b,|b|^2$. The checker bounds all three coefficients below by $(1/8000)^2$ on every part. At the right endpoint $T$ the straight distance from 1 to 2 exceeds three times its initial value by more than $1/40000$.

On the true solution start with lower bounds $1/10000$ on pair distances and $99/100$ on distances to the primary. While these hold, all accelerations, including the primary's, have norm at most $(100/99)^2+4\cdot 10^{-55}\cdot 10000^2<2$. So each position differs from its straight path by at most $T^2$, and a pair distance changes from its straight prediction by at most $2T^2<1/40000$. For the primary distances use the initial position error at most $1/500$ from $E_1$, initial speed at most two, and the same pair error $2T^2$. The resulting lower bound exceeds $99/100$. Both assumed bounds improve strictly. By continuity and continuation the interval is covered. The endpoint comparison now proves growth by a factor greater than three.

It remains to bound the small change of inertia, where subtracting large rounded values would lose the signal. Compare the primary-relative displacements $y_i$ with the Kepler circles $C_i$ of the same initial positions and tangents, omitting both velocity corrections. The correction to each velocity has norm below $10^{-20}$ since each $u_i$ and radial speed has magnitude below $10^{-21}$. Both paths stay within $1/100$ of $E_1$ by the preceding estimates and the circle speeds. On this ball the norm of the derivative of $f(y)=y/|y|^3$ is at most $2/(99/100)^3<4$. The extra acceleration in the relative equation has norm below $10^{-45}$ by the mass and distance bounds, including the acceleration of the primary. Hence with $D=\max_{i,t}|y_i(t)-C_i(t)|$ for $0\le t\le T$,

$$
 D\le T\,10^{-20}+\tfrac12 T^2(4D+10^{-45}),\qquad D<3\cdot10^{-23}.
$$

In the scaled inertia $I/\varepsilon$ the sum of the radial square changes is bounded by $4\cdot3D$, since each light weight is at most one. The change from the center correction is bounded by $128\varepsilon$ by the triangle inequality. The initial scaled inertia exceeds one, as checked with the actual rational masses. This proves the relative bound. The proof leaves room for the positive Taylor coefficient and makes no assertion of monotonicity on this whole interval.

## Reproduce these certificates

From the repository root, run

~~~sh
cd problems/saari/checks/contact
python3 -B zero.py
python3 -B encounter.py
python3 -B legendre.py
~~~

No external packages are needed. Both certificate checkers accept an alternate input file via `--data`. The option `--find` followed by an unused path runs the optional decimal search and verifies the resulting candidate. The [arbitrary-body argument](../../notes/jet-families.md), its [zero angular momentum refinement](../../notes/zero-contact.md) and the [multiple-observation theorem](../../notes/observations.md) give the scope beyond the two concrete checks.
