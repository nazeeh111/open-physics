# The fourth point leaves its predicted path

Four points start in a plane. The first three determine a unique prediction for the fourth if they keep the original affine relation. Two more bodies start on opposite sides of that plane. All six velocities at first look like one uniform rotation. How long does that prediction remain accurate?

In the example below the prediction is exact through the first three derivatives. It fails at order **four**. The scalar moment of inertia about the center of mass has its first change at order **six**. We give the exact initial data by a linear solve and two positive square roots. Time evolution uses all fifteen pair forces.

## Six bodies and two relations

Use $G=1$. Before centering take the positions in this order:
$$
 (-1,3,0),\ (1,1,0),\ (3,1,0),\ (-2,0,0),\ (0,0,2),\ (0,0,-2).
$$
Call these $b_i$. The first three points and the fifth form an affine frame. A basis of affine relations is
$$
        R_1=(1,-7,4,2,0,0),\qquad R_2=(1,-5,2,0,1,1) .
$$
In particular the predicted fourth position is $q_4^*=(-q_1+7q_2-4q_3)/2$.

Set the last two masses to one temporarily. Solve for the other four by the four linear equations
$$
    \sum_i R_{ki}\sum_{j\ne i} m_j
        \frac{b_{i,d}-b_{j,d}}{|b_i-b_j|^3}=0,
        \qquad k=1,2,\quad d=x,y .
$$
Reflection gives the remaining $z$ equations. Normalize the resulting masses to sum one. The [certificate](../../visualization/six.py) proves the matrix invertible and every normalized mass greater than $1/10$. To six decimal places the resulting list is
$$
       (0.294653,0.181711,0.122563,0.129597,0.135738,0.135738).
$$
Use the defining equations for reproduction. The rounded masses would lose the exact zeros.

Let $p_i$ be the centered positions and $a_i$ their accelerations. The accelerations obey both relations. In particular they are given by one affine map of the positions. The [one-point rank test](rank.md) here has six pivots after adding the inertia row, certified by interval elimination. The negative linear part of the acceleration map has columns
$$
 d_x=(a_2-a_3)/2,\qquad d_y=d_x+(a_2-a_1)/2,\qquad d_z=(a_6-a_5)/4 .
$$
By reflection its symmetric part has separate horizontal and vertical blocks. The certificate checks positive definiteness by the two horizontal leading minors and the vertical entry. This is a full-dimensional example of the sign test in [the finite-order argument](rank.md). Even if velocities were chosen differently, preserving both affine relations to order four with $I'=I''=0$ would be impossible here.

## Tilting the rotation axis

Write $I_0=\sum m_i |p_i|^2$, let $U_0$ be the initial positive potential, and put $D=\sum m_i |a_i|^2$. Define
$$
 B_d=I_0-\sum_i m_i p_{i,d}^2,\qquad
 C_d=U_0+\sum_i m_i p_{i,d}a_{i,d},\qquad
 H_d=D B_d-U_0 C_d,\qquad d=x,z .
$$
The strict inequality $D I_0>U_0^2$ certified in the code proves the forces are not central. Choose
$$
 h=\sqrt{-H_x/H_z},\qquad
 \Omega=\sqrt{U_0/(B_x+h^2B_z)}\,(1,0,h),\qquad
 v_i=\Omega\times p_i.
$$
Both radicands are positive. Numerically $\Omega$ is about $(0.1784421,0,0.1105181)$.

These choices explain the exact zeros. First $I'=0$ by orthogonality. Mixed $xz$ entries vanish under reflection, so $\sum m_i |v_i|^2=U_0$, giving $I''=0$. Write the force operator at the initial instant as
$$
 (A f)_i=\sum_{j\ne i}m_j(f_i-f_j)/|b_i-b_j|^3.
$$
It is symmetric in the mass inner product and commutes with any common linear map on physical vectors. Every squared distance has zero first derivative, so $U'=0$, $A'=0$, and $q_i'''=\Omega\times a_i$ at time zero. This proves (2) of the [rank argument](rank.md) through order three. For the fourth point it means $q_4-q_4^*$ and its first three derivatives all vanish.

At zero the second derivative of potential is
$$
 U''=D-\langle v,Av\rangle_m
     =D-\frac{U_0(C_x+h^2 C_z)}{B_x+h^2B_z}=0 .
$$
The first equality follows by differentiating inverse lengths with vanishing first derivatives. For the second, use $A p=-a$ and $\langle p,Ap\rangle_m=U_0$ together with reflection. The last equality is exactly the choice of $h$.

To check $U'''=0$, hold the force matrix fixed and solve $Y''=-A Y$ with the same data. The squared distances agree with the true ones through the third derivative because $A'=0$ initially. For each mass-orthonormal eigenvector of $A$ the corresponding position and velocity in this linear equation are perpendicular at zero. The squared norm of that mode is therefore even. Thus the weighted sum $\langle Y,A Y\rangle_m$ is even. Its third derivative, multiplied by $-1/2$, equals $U'''(0)$ by the formula for the derivative of an inverse square root with zero first input derivative. Finally $I''=4E+2U$ with conserved energy $E$, so all inertia derivatives from one through five are zero.

The certificate encloses the first deciding Taylor coefficients, including the factorials in their denominators:
$$
 -0.000736<[t^4]\,(R_1 q)_x<-0.000735,\qquad
       8.283\cdot10^{-6}<[t^4]\,U<8.284\cdot10^{-6}.
$$
Consequently $[t^6] I=[t^4]U/15>0$. The proof of exact vanishing used the equations above. An interval merely containing zero would not prove it.

## Following the actual trajectory

The [motion](../../visualization/six.gif) uses a fixed orthographic view in a barycentric inertial frame. The open ring is the affine prediction computed afresh from the other three positions. The plotted error and relative inertia change use three-dimensional values.

The [interval replay](../../visualization/six.py) encloses the motion through $t=6.5$ with steps of $1/10$ and integer interval endpoints on a $10^{-90}$ mesh. At a step starting from enclosed $(p,v)$ take $p+[0,1/10]v$ and widen each coordinate by $2(1/10)^2$. The acceleration enclosure has each component strictly below 4 in absolute value. Integrating twice excludes a first exit. The position box also certifies positive separation for every pair, and integrating the acceleration once bounds the velocity throughout the step.

Use the [Taylor recurrence](../../checks/jets/check.py) on the initial box for the polynomial part and on the full tube for the remainder. At degree 20 the position remainder uses the order-21 coefficient, and the velocity remainder uses 22 times the order-22 position coefficient. The same evaluation tests $U-U_0>0$ and the strict decrease of the $x$ coordinate of $q_4-q_4^*$ on the whole open time range. On the first step divide the Taylor polynomials with their remainders by $t^4$ and $t^3$ respectively, using the proven zeros. As $I''=2(U-U_0)$ and $I'(0)=0$, the inertia is strictly increasing.

At the last frame the prediction misses by between $0.99921$ and $0.99922$ length units while the relative change in inertia is between $0.9018$ and $0.9019$ percent. The [data](../../visualization/six.json) contain 66 samples. Each displayed numerical input to the renderer is checked to absolute error below $10^{-11}$. No interpolation is used to solve the equations between samples.
