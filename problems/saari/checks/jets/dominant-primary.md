# One dominant mass forces a common limiting circle

Suppose a sequence of collision-free Newtonian solutions in three dimensions
has constant barycentric scalar inertia on an interval about time zero.
Use units with $G=1$ and primary mass 1. The other $k\ge 2$ masses are
$\epsilon b_i$, with $\epsilon\to0^+$ and $b_i\to a_i>0$. In the primary's
translating, nonrotating frame suppose the initial positions and velocities
converge to finite limits, with all limiting positions distinct from one
another and the primary.

**Necessary condition.** The limiting motions are uniform circular motions
on a single circle centered at the primary, all going the same way. This
allows resonances, repeated frequencies, and any ranks at the finite
stages. It excludes, for instance, a separated limit of two or more
different circular radii. This is the first step toward [exact planarity](planarity.md) for all
fixed $k$ and [eventual rigidity](limiting-angles.md) for $k=3$.

The proof has two stages. At zero light mass the separate Kepler orbits
must be circular. In the first term involving their mutual forces, any
changing distance creates a singularity that the inertia constraint cannot
cancel.

## 1. Circularity of the Kepler limits

Write $y_i$ for position relative to the primary, $r_i=|y_i|$,
$d_{ij}=|y_i-y_j|$, $s_i=r_i^2$, and $D=d/dt$. Subtracting the acceleration
of the primary gives

$$
y_i''=-\frac{y_i}{r_i^3}+\epsilon f_i,\qquad
f_i=\sum_{j\ne i} b_j\frac{y_j-y_i}{d_{ij}^3}
      -\sum_j b_j\frac{y_j}{r_j^3}.
$$

Subtracting the center of mass in the inertia gives

$$
J=I/\epsilon=\sum_i b_i s_i-
\frac{\epsilon}{1+\epsilon\sum_i b_i}\left|\sum_i b_i y_i\right|^2.
$$

The right side extends analytically to $\epsilon=0$ on a uniform short
time interval by local analytic dependence for the collision-free ODE.
Even if the given intervals shrink, constancy extends to this interval
by real analyticity. Denote the limiting Kepler orbits by $Y_i$.
Then $\sum a_i|Y_i|^2$ is constant. The Kepler identity
$D^2|Y_i|^2=4E_i+2/|Y_i|$ with constant specific energy
$E_i=|Y_i'|^2/2-1/|Y_i|$ makes $\sum a_i/|Y_i|$ constant as well.
On the common continuation of the independent Kepler equations, these two
bounds keep every radius away from zero and infinity. Velocities stay
bounded by energy. Thus the independent equations extend for all real
time, regardless of crossings between different orbits.

Each such orbit is elliptic, with the circular case included. For clarity,
the radial energy equation is
$(r')^2=2E+2/r-L^2/r^2$ for angular momentum magnitude $L$. A radial orbit
cannot stay bounded away from zero, and nonnegative energy has no outer
turning point. With $A=-1/(2E)$ and $e=\sqrt{1-L^2/A}$ the radial equation
therefore gives

$$
r=A(1-e\cos u),\qquad u-e\sin u=nt+\phi,\qquad n=A^{-3/2},\quad 0\le e<1.
$$

For $0<e<1$ the harmonic of $1/r$ at each positive integer multiple $mn$
has nonzero coefficient of the same sign after removal of its phase.
Indeed, changing variables from $nt+\phi$ to $u$ gives the coefficient
$A^{-1}\exp(\mathrm i m\phi) B_m(me)$, where

$$
B_m(x)=\frac1{2\pi}\int_0^{2\pi}
\exp\bigl(\mathrm i(x\sin u-mu)\bigr)\,du.
$$

This is [Bessel's integral](https://dlmf.nist.gov/10.9.E2). For a direct
sign check expand the two exponentials in
$\exp(x(e^{\mathrm i u}-e^{-\mathrm i u})/2)$. The constant Fourier term gives
$B_m(x)=\sum_{j\ge0}(-1)^j(x/2)^{2j+m}/(j!(j+m)!)$.
Termwise differentiation yields
$(xB_m')'=(m^2/x-x)B_m$. Both $B_m$ and $B_m'$ start positive for small
positive $x$, so $B_m$ stays positive up to $x=m$.

If any elliptic orbit is eccentric, take its class of eccentric orbits
whose frequencies have rational ratios to its own. Pick a positive common
integer multiple $N$ of their frequencies, writing $N=m_i n_i$. For a
positive integer $l$, the time mean against $\exp(-\mathrm i lNt)$
receives contributions only from this class. This follows by summing
periods as a geometric series for each orbit. By the pigeonhole principle
on a torus, some $l>0$ makes every $lm_i\phi_i$ within $\pi/3$ of zero
modulo $2\pi$. Subdivide the torus into boxes of side less than $\pi/3$
and subtract two multiples in the same box. At this frequency every
contributing coefficient has positive real part. This contradicts the
constant weighted sum of reciprocal radii. All limiting radii $R_i$ are
therefore constant, and $Y_i''=-n_i^2Y_i$ with $n_i=R_i^{-3/2}$.

## 2. Isolating the first mutual force

Initial data may converge much more slowly than the masses. To handle this,
use an analytic arc through the same limiting data. In a neighborhood of
the limit, on a common short interval $[-T,T]$, the function

$$
(\epsilon,b,y(0),y'(0))\longmapsto
\int_{-T}^T (D J)^2\,dt
$$

is real analytic. One may shrink the neighborhood and interval so its
power series can be integrated uniformly. Its zero set with $\epsilon>0$
and $b_i>0$ is semianalytic, meaning locally described by finitely many
analytic equalities and inequalities. The sequence puts the limiting data
in the closure. By [Ruiz, Curve Selection (7.2)](https://www.numdam.org/article/PSMIR_1986___4_29_0.pdf#page=13)
there is an analytic arc in these variables, parametrized by $u$ and
starting at the same limit, with constant $J$ in time for each small $u>0$.
Along it $\epsilon(u)=c u^L+O(u^{L+1})$ for some $c>0$ and positive
integer $L$. This step makes no assumption of differentiability with
respect to $\epsilon$ itself.

Up to degree $L-1$ in $u$, each coefficient of $y_i$ is an entire
function of complex time. To see this, expand the uncoupled term
$-y_i/r_i^3$ about $Y_i$. Its linearization has coefficients
$-R_i^{-3}\mathrm{Id}+3R_i^{-5}Y_iY_i^T$, entire in time. At each order
the lower-order forcing is entire by induction since the base squared
radius is a positive constant. The resulting linear ODE extends to the
whole complex plane. All complex dot products here are bilinear.

Put $X_i=[u^L]D s_i$, the coefficient of $u^L$ in the time derivative of
$s_i$. From $D J=0$ we obtain that $\sum a_i X_i$ agrees locally with
an entire function. Direct differentiation gives the identity

$$
D^3s_i+r_i^{-3}D s_i
=\epsilon(6y_i'\cdot f_i+2 y_i\cdot D f_i).
$$

The base $D s_i$ vanishes. Thus at order $L$ only the constant part of
$r_i^{-3}$ multiplies the highest unknown. Discarding terms that agree
locally with entire functions, indicated by $\equiv$, gives

$$
(D^2+n_i^2)X_i\equiv c\sum_{j\ne i}a_j A_{ij},\qquad
A_{ij}=6Y_i'\cdot V_{ij}+2Y_i\cdot D V_{ij},\qquad
V_{ij}=(Y_j-Y_i)H_{ij}^{-3/2},
$$

where $H_{ij}=(Y_i-Y_j)\cdot(Y_i-Y_j)$ and the positive branch is chosen
at zero. The indirect force from the primary is entire at this order.
Apply $\prod_i(D^2+n_i^2)$ to $\sum a_i X_i$ and divide by $c$. Consequently the expression in (1) must agree locally with an entire function.

$$
\sum_{i<j} a_i a_j
\prod_{\ell\ne i,j}(D^2+n_\ell^2)
\left[ D^2(A_{ij}+A_{ji})+n_j^2 A_{ij}+n_i^2 A_{ji}\right].
\tag{1}
$$

No division by a frequency difference was used.

## 3. A changing separation is impossible

For one pair abbreviate $H=H_{ij}$, $g=H^{-1/2}$,
$\Delta=R_j^2-R_i^2$, $C=(n_i^2-n_j^2)\Delta\ge0$.
From $2Y_i\cdot V_{ij}=\Delta g^3-g$ and
$A_{ij}=2D(Y_i\cdot V_{ij})+4Y_i'\cdot V_{ij}$ we get
$A_{ij}+A_{ji}=2Dg$. The bracket in (1) is exactly

$$
2D^3g-C D(g^3)-(n_i^2+n_j^2)Dg+
4(n_j^2 Y_i'-n_i^2Y_j')\cdot(Y_j-Y_i)g^3.
\tag{2}
$$

The two circle planes through the origin share a line in three dimensions.
Using it for the first unit axis in both planes gives

$$
H(t)=R_i^2+R_j^2-A\cos(pt+\alpha)-B\cos(qt+\beta),
\qquad p=|n_i-n_j|,\quad q=n_i+n_j.
\tag{3}
$$

Here $A=R_iR_j(1+\gamma)$, $B=R_iR_j(1-\gamma)$ with $\gamma$ the dot
product of the oriented second unit axes. Terms of zero frequency may be
merged into the constant. Thus there are at most two distinct positive
frequencies.

First exclude real zeros. At a first real collision reached in either time
direction, each vanishing $H$ has a double zero because equal positions
and velocities would make two Kepler orbits identical. The radii of each
colliding pair agree, hence $C=0$. With $s>0$ the time remaining along
this approach, $g\sim K/s$ for $K>0$. In (2) the term $2D^3g$ dominates.
After the remaining monic operator of even order $2k-4$ in (1), every
colliding pair has a nonzero leading pole of order $2k$, with the same
sign for all pairs. Positive weights prohibit cancellation.

A nonconstant $H$ must have a complex zero. Otherwise it has an entire
logarithm $h$ with $\Re h(z)\le C_0+q|z|$ by (3). On a circle of radius
$r$, the coefficient of $z^m$ in $h$ for $m>0$ is twice the $m$-th
Fourier coefficient of $\Re h$ divided by $r^m$. Subtract the upper
bound from $\Re h$ and use the mean value property. The magnitude is at
most $2(C_0+qr-\Re h(0))/r^m$. Letting $r\to\infty$ shows $h$ is
affine. Positivity and boundedness on the real line then force $H$ constant.

Choose the real part $x$ of any upper half-plane zero. Along $x+\mathrm i y$
take the first height $y_*>0$ where any pair vanishes. Continue (1) from
zero along the real axis and then up this segment. For each pair vanishing
at its endpoint, the imaginary part of (3) on the segment is a real
linear combination of $\sinh(py)$ and $\sinh(qy)$. If it is nonzero as a
function, its only positive zero is simple, since
$\sinh(qy)/\sinh(py)$ is strictly increasing for $0<p<q$.
Indeed $r\coth(ry)$ increases with $r>0$. This shows that $H$ has a
simple zero there, and approaches zero strictly from one half-plane
with a nonreal leading coefficient. The continued reciprocal square
root therefore has positive real part in its leading coefficient.
If the imaginary part vanishes identically, $H$ is positive along the
approach. Its zero is at most double. A single cosh term has nonzero
derivative, and with two terms the first two derivatives cannot both
vanish since $p\coth(py_*)\ne q\coth(qy_*)$.

Set $s=y_*-y$, so $D=\mathrm i\,d/ds$. For a simple zero
$g\sim K s^{-1/2}$ with $\Re K>0$. The leading term in (2) is
$2\mathrm i(1/2)(3/2)(5/2) K s^{-7/2}$. For a double zero
$g\sim K/s$ with $K>0$, and the leading term is
$\mathrm i(12 K+3 C K^3)s^{-4}$. These expansions follow by factoring
out the order of the zero and expanding the nonvanishing analytic factor,
so they can be differentiated. In (1) the remaining monic operator
multiplies the leading coefficient by a positive factor times
$(-1)^{k-2}$ and increases its pole exponent by $2k-4$.
Double zeros dominate if present. Among the dominant terms the imaginary
parts of the leading coefficients have one strict sign. The positive
weights again prevent cancellation, contradicting the entire continuation
required by (1).

All pair separations must therefore be constant. In (3), unequal
frequencies would require $A=B=0$, impossible. Equal frequencies require
$B=0$, hence the same oriented plane. Kepler's frequency law gives the
same radius. This proves the necessary condition.

The [next step](planarity.md) shows that the original solutions must
eventually lie in a plane, even before passing to the limiting circle.
