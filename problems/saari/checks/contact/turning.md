# Checking long contact and local recovery

The calculations here are independent of the four-body classification. They concern real Newtonian initial states with strictly positive masses. The two integer interval calculations at each root serve different purposes. One proves that the required zero derivatives occur together at an actual state. The other encloses the first nonzero coefficient at that state. For the spatial examples a third step checks the full derivative rank at fixed masses.

## Variables and scales

Use $G=1$, one primary of mass one and $r+1$ satellites with $r=N-2$. Use the notation of the [collinear contact proof](../../notes/transverse-contact.md) and the [spatial construction](../../notes/spatial-contact.md). For the numerical check, take the first inner radius to be one rather than $\delta$. The outer radius is $L=1/\delta$ and the time is the scaled time in those proofs. The input fields `inv_delta`, `inv_eta` and `inv_eps` are reciprocals of $\delta,\eta,\epsilon$, respectively.

The satellite masses are $\epsilon$, followed by $\epsilon\eta\lambda_j$ for $1\le j<r$ and $\epsilon\eta\delta\lambda_r$ last. The first inner weight is one in the collinear problems. There are two choices of local variables.

* In all cases the first $r+1$ variables are tangential speed corrections $h_i$. The next $r-1$ are the positive inner radii after the fixed first radius.
* In the collinear examples the last $r-1$ variables are the remaining weights $\lambda_j$. In the spatial examples the weights are fixed rational numbers, stored with a common denominator, and the last $r$ variables are the inclination cosines $c_j$.

Place the primary at zero with velocity zero. For the satellites, with radii $R_i$, put
$$
 \begin{aligned}
    q_i&=\sigma_i R_i(c_i,0,\sqrt{1-c_i^2}),\\
    v_i&=(0,\sigma_i(1+\epsilon h_i)/\sqrt{R_i},0).
 \end{aligned}
$$
Here $\sigma_0=c_0=1$ and all $c_i=1$ in the line case. These are initial data in an inertial frame. The primary then accelerates. The computations include the full force on every body and use the barycentric formula for inertia. The primary is never kept fixed during a Taylor expansion.

## Existence inside each box

The program [turning.py](turning.py) reads rational centers $z$ from decimal strings. For $n=3r-1$ in the line case and $n=3r$ in the spatial case it solves $n$ equations in the indicated variables,
$$
                    K-U(0)=0,\qquad [t^{2j}]U=0\quad(1\le j<n),
$$
where $K$ is twice the initial barycentric kinetic energy, and $U$ the positive potential. With reflection eliminating odd derivatives, these equations are equivalent to $I^{(j)}(0)=0$ through order $2n+1$. Indeed $I''(0)=2(K-U(0))$ and $I^{(j+2)}=2U^{(j)}$ for $j\ge1$.

For efficiency the first series uses the variable $s=t^2$, with the middle position component equal to $t$ times a series in $s$. The first and third components are ordinary series in $s$. For a squared separation $a$ and $g=a^{-1/2},\ h=a^{-3/2}$, the recursions use $2g'=-a'h$ and $ah=g$. Acceleration coefficients then determine position coefficients two powers of $t$ later. Automatic differentiation through this expansion encloses all partial derivatives of the equation vector $F$.

Use the maximum norm on the closed box $B$ about $z$ of radius $\rho$. Every arithmetic operation on interval endpoints rounds outwards on a grid of spacing $10^{-p}$, and square roots use integer square roots. A decimal inverse of the interval Jacobian's midpoint gives a candidate matrix $C$. Each of its entries is enclosed as an exact rational decimal. The verifier checks
$$
  \|C F(z)\|_\infty<\rho/8,\qquad
  \sup_{x\in B}\|1-C\,DF(x)\|_\infty<1/8 ,
$$
with the matrix norm given by absolute row sums. The second bound implies invertibility of $C$ and of each Jacobian. Thus $x-CF(x)$ is a contraction from the box into its interior with a unique fixed point, also a unique zero of $F$ there. Only the interval inequalities are used in this argument. The stored center is not assumed to solve the equations.

Use the following settings in the five cases. The table reports the exponents $a,b,c$ for $L=10^a,\ \eta=10^{-b},\ \epsilon=10^{-c}$, then $p$ and the exponent $q$ for $\rho=10^{-q}$.

| Data | $a,b,c$ | $p,q$ | First change |
|---|---|---|---|
| [line6](line6.json) | 4, 26, 30 | 360, 112 | 24 |
| [line6wide](line6wide.json) | 8, 47, 55 | 440, 106 | 24 |
| [line7](line7.json) | 8, 55, 60 | 560, 165 | 30 |
| [space6](space6.json) | 5, 33, 38 | 430, 142 | 26 |
| [space7](space7.json) | 7, 48, 55 | 530, 166 | 32 |

## First change and spatial rank

The second calculation uses the existing [Cartesian recurrence](../jets/check.py) at every power of $t$. It verifies positive masses, strict mass order, separation, nonzero angular momentum and a nonzero quadratic term in the squared distance from the outer satellite to the first inner one. In space it also checks that the determinant of the first three satellite vectors relative to the primary has nonzero time derivative. A first-order departure from the initial plane occurs even with the very long delay before inertia changes.

For $d=2n+2$, the two series calculations enclose $2[t^{d-2}]U/(d(d-1))$. The Cartesian calculation also forms $[t^d]I$ directly by convolving all position differences in the weighted pair formula. The three enclosures must intersect, with all three strictly on the predicted side of zero. Approximate coefficients in the chosen units are
$$
 \begin{array}{lr}
 \text{line6}&-1.80804\,10^{-111}\\
 \text{line6wide}&-8.48423\,10^{-199}\\
 \text{line7}&+2.83257\,10^{-217}\\
 \text{space6}&+1.06453\,10^{-141}\\
 \text{space7}&-2.40616\,10^{-199}.
 \end{array}
$$
These magnitudes reflect the chosen scales and masses. The invariant assertion is the order and sign of the first change.

For each spatial state one can test the inverse problem independently of the controls used to locate the root. Hold the masses fixed. In the primary-relative coordinates keep the outer satellite's second and third position components and third velocity component fixed at zero. These are three constraints selecting a local rotation slice since the first position and second velocity components of the outer satellite are nonzero. Differentiate the full Cartesian expansion in the remaining $6N-9$ real coordinates. Reflection splits the calculation into two square blocks.

* In the odd block vary the second position component of each inner satellite, all satellite first velocity components and the inner third velocity components. Use the rows $I'/2$, followed by all odd potential coefficients through degree $d-3$.
* In the even block vary all satellite first position components, the inner third position components and all second velocity components. Use $I,K-U(0)$ and the even potential coefficients of positive degree through $d-2$.

The two blocks have sizes $3r+1$ and $3r+2$. For each block an inverse residual strictly below $1/8$ in the row-sum norm verifies invertibility on the enclosing data. Thus rank is proved at the exact root even though neither the inverse nor the root needs to be found in closed form. At the six-body root the two blocks have ranks $13+14=27$, with both residuals below $2\,10^{-64}$. At the seven-body root the ranks are $16+17=33$, with both residuals below $2\,10^{-54}$. These are ranks for the whole observation list including its level and last derivative.

## Additional exact rank checks

[resonance.py](resonance.py) checks the limiting moments at 4 through 20 bodies with rational arithmetic. [inclinations.py](inclinations.py) builds the two higher derivative matrices at the tilted limit for 4 through 14 bodies and checks both ranks at two choices of the second inclination. The proof for arbitrary $N$ uses interpolation, independent of the finite checks.

The [modular calculation](../../notes/check_observability.py) uses different, rational initial conditions for the observation map. Put $N-2$ points on a line at $(i^2-1)/(2i)$ for $1\le i\le N-2$, and two more at $(0,1,0)$ and $(0,7/25,24/25)$. Each initial length is rational. The checker verifies the positive square roots in rational arithmetic before reduction. With labels starting at zero, set the first velocity to zero. For label $i>0$ and component $j=0,1,2$ use $(((i+7)^{j+3}\bmod 97)-48)/13$.

The program works directly with the Cartesian variational equations and the barycentric inertia, including the mass derivative of the force and of the inertia when masses vary. The derivative of $x/|x|^3$ is $|x|^{-3}\mathrm{Id}-3|x|^{-5}xx^{\mathsf T}$. It suffices to differentiate $a^{-3/2},a^{-5/2}$ for $a=|x|^2$ by their scalar differential equations. A full-rank reduction modulo a prime, with every denominator invertible, proves a nonzero rational minor. All three infinitesimal rotations are also checked directly in the kernel. The default test covers equal masses for $4\le N\le8$ and one unequal six-body list. This tests specific states of the full dynamics. The generic local recovery theorem uses its own free-line limit.
