# Rigidity with one dominant mass and three comparable light masses

Under the [dominant-primary hypotheses](dominant-primary.md) with three
light bodies, **all sufficiently late members of the sequence are relative
equilibria**. In particular the result excludes a sequence of genuine
counterexamples converging to separated finite initial data in this mass
regime. It gives no explicit mass threshold.

The common-circle and [planarity](planarity.md) arguments give a unit
circle as the limit after scaling, and exact planarity for all sufficiently
late members. We finish by analyzing the speed in a rotating frame.
The key distinction is between a velocity that turns while keeping its
length and one that keeps a fixed direction. A two-dimensional calculation
will rule out the former. The latter would have to leave a small
neighborhood of an isolated limiting configuration.

## 1. Constant speed and the angular potential

Use the rotating frame of the planarity proof. The initial data tend
to distinct unit vectors $Y_i$ in the plane perpendicular to the angular
momentum. Here $M=1+\epsilon\sum b_i$, $\mathcal I=I/\epsilon$,
$\mathcal C$ is angular momentum divided by $\epsilon$, and
$\omega=|\mathcal C|/\mathcal I\to1$. For any planar vectors $U_i$ set

$$
\|U\|_b^2=\sum_i b_i |U_i|^2
-\frac{\epsilon}{M}\left|\sum_i b_i U_i\right|^2.
$$

This is the barycentric squared norm divided by $\epsilon$ when the
primary-relative vectors are $U_i$. Cauchy-Schwarz gives
$\|U\|_b^2\ge M^{-1}\sum b_i |U_i|^2$.
For planar rotating positions $x_i$ the squared speed

$$
\sigma^2=\|x'\|_b^2=2T/\epsilon-|\mathcal C|^2/\mathcal I
$$

is constant. Indeed constant inertia gives constant kinetic energy $T$
by the energy and inertia identities. Here $\sigma\to0$ by the common
circle limit. Suppose a subsequence has $\sigma>0$. Throughout this proof
we work on that subsequence. Each solution extends for all real time.
The constant positive potential bounds every distance away from zero
for each fixed member, while constant inertia and kinetic energy bound
positions and velocities in the barycentric frame.

Use polar coordinates $x_i=r_i Y_i$,
$Y_i=(\cos\theta_i,\sin\theta_i)$, and let $J$ denote the positive
quarter turn. Angles now refer to the rotating frame. Put

$$
n_i=\omega+\theta_i',\qquad
A_i=r_i'/\sigma,\qquad B_i=\theta_i'/\sigma,\qquad
U_i=x_i'/\sigma=A_iY_i+r_iB_iJY_i.
$$

Thus $\|U\|_b=1$. Angular momentum of the rotating velocities is zero
by the choice of $\omega$, giving
$\sum b_i r_i^2 B_i=O(\epsilon)$ near the limiting data. Write $f_i$
for the perturbing force from the common-circle proof in this frame,
and define

$$
F_i=Y_i\cdot f_i,\qquad G_i=JY_i\cdot f_i/r_i.
$$

At unit radii with $b_i=a_i$, write $g_i$ for $G_i$. Then

$$
g_i=\frac{1}{a_i}\partial_i W
=\sum_{j\ne i}a_j\sin(\theta_j-\theta_i)
\left(|Y_j-Y_i|^{-3}-1\right),\qquad
W=\sum_{i<j}\frac{a_i a_j}{|Y_i-Y_j|}
-\frac12\left|\sum_i a_iY_i\right|^2.
\tag{1}
$$

Here $\partial_i$ means $\partial/\partial\theta_i$. Write $H$ for the
angular derivative of $g$ at the limiting angles. It is the Hessian
operator of $W$ for the constant metric $\sum a_i\,d\theta_i^2$.
The equation $g=0$ is equivalent to the tangential balance equation in
[Corbera, Cors and Llibre, Proposition 2.2](https://upcommons.upc.edu/server/api/core/bitstreams/ad0d0a06-2cfe-4560-a052-c8700a51c3f3/content#page=4).
We will derive this equation without assuming rigidity.

## 2. Estimates for normalized velocities

Primes denote physical time derivatives. We use the operator
$\mathcal D=\sum_j(A_j\partial_{r_j}+B_j\partial_{\theta_j})$, so the
time derivative of any position-dependent quantity is $\sigma\mathcal D$.
The polar equations and their radial derivative give the exact relations

$$
\begin{aligned}
r_i'' &= r_i n_i^2-r_i^{-2}+\epsilon F_i,\\
C_i &:= B_i'+2n_i A_i/r_i=(\epsilon/\sigma)G_i,\quad
C_i'=\epsilon\mathcal D G_i,\\
A_i''+\kappa_i A_i &= 2r_i n_i C_i+\epsilon\mathcal D F_i,\qquad
\kappa_i=3n_i^2-2/r_i^3.
\end{aligned}
\tag{2}
$$

At the initial instant, along any subsequence with $B\to B_0$, we claim

$$
\begin{gathered}
A\to0,\qquad \sum_i a_i B_{0i}=0,\qquad \sum_i a_i B_{0i}^2=1,\\
B'=O(\sqrt\epsilon),\qquad
B''/\epsilon\to-3 H B_0,\qquad
\sigma B'/\epsilon\to -3g,\qquad
\sum_i a_i B_{0i} g_i=0.
\end{gathered}
\tag{3}
$$

These assertions apply at any sequence of instants with
the same type of separated circular limit. We give details because
$\sigma$ may be arbitrarily small compared with $\epsilon$.

First check these estimates along any analytic arc of the allowed data
with $\sigma>0$. All Taylor coefficients of $x_i$ are polynomials in time
by [the preceding proof](planarity.md). This also holds for their
derivatives and analytic functions of the state at the constant limit.
The positive square root $\sigma$ is analytic from the right along the arc.
Its square is a positive definite analytic quadratic form in $x'$ with
positive definite limit, so its order is twice the least vanishing order
of the velocity components at time zero. Since $\|x'(t)\|_b=\sigma$ the
components at every nearby real $t$ vanish to at least that same order.
Thus $U,A,B$ extend analytically on the arc with polynomial time
coefficients, as do their fixed-order time derivatives.

At arc order zero, (2) gives $C_i'=0$ and $A_i''+A_i=2C_i$. Since the
coefficients are polynomials, $A_i=2C_i$ and $B_i'=-3C_i$ at that order.
The unit norm for all nearby real times forces the linear terms in $B$
to vanish. Thus $C,A\to0$ and $B$ has constant leading coefficient
$B_0$. The norm and angular momentum give the first line of (3).

Let $K_i=2r_i n_i/\kappa_i\to2$ and $Z_i=A_i-K_i C_i$. From (2),

$$
Z_i''+\kappa_i Z_i
=\epsilon\mathcal D F_i-(K_i C_i)''.
$$

In arc series $C_i'/\epsilon=\mathcal D G_i$ has constant leading
coefficient $(H B_0)_i$. Hence $C_i''=o(\epsilon)$.
Both $K_i'/\sigma$ and $K_i''/\sigma$ tend to zero because
$r_i'=\sigma A_i$, $n_i'=\sigma B_i'$ and the limiting coefficients
of $A_i$ and $B_i'$ vanish. Using $\sigma C_i=\epsilon G_i$ shows
$(K_i C_i)''=o(\epsilon)$ and $K_i' C_i=o(\epsilon)$.
The right side divided by $\epsilon$ therefore has a constant limit.
At orders below that of $\epsilon$, a first nonzero coefficient of $Z_i$
would solve $(D^2+1)Z=0$ on polynomials, which is impossible. At the
order of $\epsilon$ the polynomial solution is constant. Consequently
$Z_i=O(\epsilon)$ and $Z_i',Z_i''=o(\epsilon)$. In particular,

$$
A_i'=2\epsilon(H B_0)_i+o(\epsilon),\quad
A_i''=o(\epsilon),\quad
r_i'=\sigma A_i=O(\epsilon),\quad r_i''=o(\epsilon).
$$

Now $B_i'=C_i-2n_i A_i/r_i$ gives
$\sigma B_i'/\epsilon\to-3g_i$. Differentiation gives
$B_i''/\epsilon\to-3(H B_0)_i$, since
$(2n_i/r_i)' A_i=o(\epsilon)$ by $\sigma A_i=O(\epsilon)$ and
$A_i,B_i'\to0$.

Differentiate the norm
$1=\sum b_i(A_i^2+r_i^2B_i^2)-(\epsilon/M)|\sum b_i U_i|^2$.
The term $\sum b_i r_i^2 B_i B_i'$ is $O(\epsilon)$ by the bounds just
proved. Multiplying it by $\sigma/\epsilon$ proves the last identity in
(3). On differentiating the norm twice the term
$\sum b_i r_i^2(B_i')^2$ is $O(\epsilon)$, since all other terms are
$O(\epsilon)$ and $U_i$ and its first two derivatives are bounded.
This gives $B'=O(\sqrt\epsilon)$.

These arc estimates imply the sequence assertions. All quantities at
one instant, including time derivatives obtained from the ODE, are
analytic expressions in local data with denominators nonzero for
$\epsilon,\sigma>0$. A failed limit gives a fixed positive lower bound
on the discrepancy on a subsequence. A failed big-O bound gives a
subsequence where the reciprocal of the unbounded ratio tends to zero.
Use squared norms, introduce that reciprocal as an extra variable if
needed, and clear denominators. The resulting constraints together with
$B\to B_0$ (adjoin $B$ as a variable), $\sigma>0$, the equation for
$\sigma^2$ and the analytic constant-inertia condition are semianalytic.
Curve selection would give an arc violating the just-proved estimates.
This justifies (3) without assuming a differentiable sequence.

## 3. Motion on the slow time scale

Put $\rho=\max(\sigma,\sqrt\epsilon)$ and $\tau=\rho t$. Take a
subsequence with $\sigma/\rho\to h$ and
$\epsilon/\rho^2\to\lambda$, so $\max(h,\sqrt\lambda)=1$.
On a small fixed interval of slow time the rotating positions stay in a
compact separated neighborhood since $|x_i'|=O(\sigma)$.
At every converging sequence of states there, after a constant rotation,
the limiting inertial velocities are $Jx_i$ because $\omega\to1$.
The common-circle result then forces all limiting radii to be 1.
Thus (3) applies uniformly there, in the sense that each error tends
uniformly to zero with $g,H$ evaluated at the current angles. Otherwise
a sequence of offending instants would have a converging subsequence.

In slow time $\dot\theta=(\sigma/\rho)B$ and
$\dot B=B'/\rho$. Both first and second slow derivatives are uniformly
bounded by (3). Pass to a subsequence in $C^1$ and denote the limits by
$\theta,B$. The second derivatives converge by (3) and we obtain

$$
\dot\theta=hB,\qquad \ddot\theta=-3\lambda g(\theta),\qquad
\ddot B=-3\lambda H(\theta)B.
\tag{4}
$$

The vector $B$ has unit norm and zero weighted mean in the limiting
metric. Moreover $\sum a_i B_i g_i=0$, so $W(\theta)$ is constant.
If $\lambda=0$, then $h=1$ and $\theta$ is a straight line with a
nonzero relative angular velocity. Such a line reaches a first collision
in finite time. Constancy of $W$ extends along the line until that
collision by analyticity, contradicting divergence there.

## 4. The three-angle obstruction

For $\lambda>0$ the motion in (4) has acceleration
$-3\lambda\operatorname{grad} W$ in the plane of fixed weighted mean
angle. Suppose the angles move. Their squared speed $K=h^2$ is positive
and constant. The gradient cannot vanish on the whole arc by the same
straight-line argument. On a regular subarc put
$Q=\langle g,g\rangle$ in the weighted metric. The velocity is orthogonal to $g$ in a plane. Twice differentiating
$W$ gives $\langle\dot\theta,H\dot\theta\rangle=3\lambda Q$. Taking
the trace of $H$ on the plane in the orthonormal directions of the
velocity and gradient gives

$$
K\big(Q\operatorname{tr}H-\langle g,Hg\rangle\big)=3\lambda Q^2.
\tag{5}
$$

Choose cyclic order and relabel so that $x=\theta_2-\theta_1$
is nonconstant and $0<x<y=\theta_3-\theta_1<2\pi$. The metric in $(x,y)$
is still constant positive definite. Up to a constant,

$$
W=A F(x)+B_1 F(y)+C F(y-x),\qquad
F(z)=\frac1{2\sin(z/2)}-\cos z,
$$

with $A=a_1a_2$, $B_1=a_1a_3$, $C=a_2a_3$ all positive.
Both $W=\mathrm{constant}$ and (5) are rational equations in
$u=\exp(\mathrm i x/2)$ and $v=\exp(\mathrm i y/2)$, since the derivatives
act by $\mathrm i u\partial_u/2$ and $\mathrm i v\partial_v/2$.
Continue the inner products bilinearly.

There must be simultaneous complex solutions approaching $u=1$ with
$x>0$ tending to zero. Indeed, over the field $\mathbb C(u)$ the two
numerator polynomials in $v$ have a nonconstant common factor. Otherwise
a polynomial Bézout identity would allow only finitely many values of
$u$, contrary to the moving arc. The reduced numerator of the first
equation is coprime to $v(v^2-1)(v^2-u^2)$ because $0,\pm1,\pm u$ are
all genuine poles for generic $u$. These cover the possible finite poles
of both equations in $v$. Except at finitely many $u$, the common factor
retains its degree and is coprime to this pole polynomial, again by
Bézout. Choose one of its roots and pass to a subsequence on the Riemann
sphere.

Since $A F(x)\sim A/x$, the limit of $v$ must be $0,\infty,1$ or $-1$.

* If $v\to0$ or $\infty$, the two terms involving $y$ together have
  leading term $-(B_1+C)v^{-2}/2$ or $-(B_1+C)v^2/2$, respectively.
  Cancellation requires this term to have size $O(1/x)$. Any of its
  first two angular derivatives and those of the full two terms are
  also $O(1/x)$. Thus $x^2 dW\to(-A,0)$ and $H=O(x^{-3})$.
* If $v\to\xi=\pm1$, write $v=\xi\exp(\mathrm i Y/2)$ with
  $Y\to0$. The singular terms of the potential are
  $A/x+\xi B_1/Y+\xi C/(Y-x)$. The ratio $Y/x$ cannot approach
  $0,1$ or infinity since one term would dominate. At a subsequential
  limit $r$ it satisfies
  $A+\xi B_1/r+\xi C/(r-1)=0$. Both roots are real and simple.
  For $\xi=1$ the discriminant is
  $(B_1+C-A)^2+4AB_1>0$, and for $\xi=-1$ it is
  $(A+B_1+C)^2-4AB_1>0$. Thus $x^2 dW$ tends to a real vector with
  nonzero second component $-\xi(B_1/r^2+C/(r-1)^2)$.
  Again $H=O(x^{-3})$.

In both cases $x^4Q$ tends to a strictly positive real number by positive
definiteness of the original metric. The left side of (5) is $O(x^{-7})$,
whereas the right side has a nonzero term of order $x^{-8}$. This is a
contradiction.

The same pole argument shows that critical triples are isolated modulo
common rotation. An accumulation of critical triples would give a
nonconstant analytic arc in the two relative angles by curve selection.
Its potential would be constant and both rational equations would hold
with $g=0$, again contradicting the pole calculation.

Thus $\theta$ in (4) is constant. Since $B$ is a unit vector we have
$h=0$, $\lambda=1$, and $g(\theta)=0$.

## 5. The remaining direction cannot persist

On the mean-zero plane, $H$ cannot have a repeated positive eigenvalue.
Indeed it is self-adjoint. Equal eigenvalues would make it a scalar
multiple of the weighted orthogonal projection off the common rotation
line, considered on the full three-dimensional angle space. Comparing
the off-diagonal entries of this projection with those from (1) forces
all three $F''(\theta_j-\theta_i)$ to agree, using gaps in $(0,2\pi)$.
For chord length $d=2\sin(x/2)$,

$$
F''(x)=1-d^2/2+2/d^3-1/(4d).
$$

This decreases strictly for $0<d\le2$ since its derivative is
$-d-6/d^4+1/(4d^2)<0$. Equal chords imply an equilateral triple, where
$F''<0$, ruling out a repeated positive eigenvalue. A repeated zero
is ruled out as well.

At the fixed limiting angles, $\ddot B=-3HB$ with $|B|=1$ in the weighted
metric. Extend this constant coefficient equation to all real time.
Analyticity preserves the norm. Negative eigenvalues have no nonzero
bounded solution. Components for eigenvalue zero are constant. Each
positive eigenvalue is simple, and the square of its nonzero sinusoidal
component would contribute a nonzero harmonic at twice its frequency.
No other component can cancel it. Hence $B$ is a fixed unit vector in
the kernel of $H$ on the mean-zero plane. This already contradicts any
nonsingular Hessian.

It remains to treat a one-dimensional kernel. Choose a small closed
neighborhood in the radii and two relative angles about the limiting
configuration, with positive separation, with that point in its
interior, and containing no other unit-radius critical triple modulo
rotation. This is possible by isolation proved above. Let $b_*$ be a
unit vector in the kernel and choose a pair with $b_{*i}\ne b_{*j}$.

For any sequence of instants of the original solutions in this closed
neighborhood, pass to a convergent subsequence of states and normalized
velocities, allowing a common rotation. The inertial velocities approach
$Jx_i$ as in Section 3. Thus the radii must tend to one. Applying
Sections 2–4 at these instants puts the limiting angles at a critical
triple, necessarily the original one. The preceding spectral argument
then puts the limiting normalized angular velocity at $b_*$ or $-b_*$.
Consequently $|B_i-B_j|$ is uniformly bounded below by a positive
constant for all sufficiently late members at every such instant.

Starting in the interior, $\theta_i-\theta_j$ therefore has derivative
of fixed sign and absolute value at least a fixed positive multiple of
$\sigma$ until first exit. Use the bounded real lift of the gap in this
neighborhood. Since $\sigma>0$ is constant on each solution, exit must
occur in finite physical time. The boundary states would give a sequence
in the closed neighborhood whose subsequential limit lies on its boundary.
We just proved that every such limit is the original interior point.
This contradiction excludes the kernel case and proves the result.

If instead $\sigma=0$, positive definiteness gives $x_i'=0$ for every
body. Returning from the rotating frame and subtracting the moving
center of mass gives exactly uniform rigid rotation.
