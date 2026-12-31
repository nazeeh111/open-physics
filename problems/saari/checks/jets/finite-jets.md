# How long can inertia look constant?

Two collision-free Newtonian four-body solutions in three dimensions have
**zero derivatives of scalar inertia through order 19** at time zero. The
twentieth derivative is positive for one and negative for the other.
Both tetrahedra already have a changing edge at time zero. Thus even nineteen
vanishing derivatives at a single instant cannot force relative equilibrium.
Neither solution refutes Saari's conjecture, which assumes constancy on an
interval.

Run `python3 -B check.py` in this directory. The proof uses integer interval
arithmetic and rational matrix inversion in the Python standard library.
The small boxes in [roots.json](roots.json) specify the initial data by
unique roots. Substituting the printed decimal centers alone would lose the
exact cancellations.

## Initial conditions

Take gravitational constant one. In the order
$(a,b,c,p,q,x,y,z,w)$ used in the data file, set

| Body | Mass | Position | Velocity |
| --- | --- | --- | --- |
| 1 | $1$ | $(0,0,1)$ | $(x,y,0)$ |
| 2 | $1$ | $(0,0,-1)$ | $(-x,-y,0)$ |
| 3 | $p$ | $(a,0,0)$ | $(0,0,z)$ |
| 4 | $q$ | $(b,c,0)$ | $(0,0,w)$ |

Subtract the mass-weighted mean position and velocity for barycentric
coordinates. Pair differences do not change. The absolute determinant of
the three edge vectors based at body 1 is $2ac>0$. The derivative of half
the squared distance between bodies 1 and 3 is $-ax-z<0$. The table gives
a symmetry of the equations and initial state under time reversal together
with reflection in the horizontal plane and exchange of bodies 1 and 2.
Local uniqueness makes scalar inertia and the positive Newtonian potential
even functions of time.

Let $M$ be total mass, $r_{ij}$ the distance between bodies $i,j$,
$I=\sum_{i<j}m_i m_j r_{ij}^2/M$, and $U=\sum_{i<j}m_i m_j/r_{ij}$.
Write $T$ for barycentric kinetic energy. Differentiating $I$ twice and
pairing the internal forces gives $I''=4T-2U=4E+2U$, with conserved
$E=T-U$. Write $U_n$ for the ordinary coefficient of $t^n$ in $U(t)$,
so its derivative of order $n$ at zero is $n!U_n$. Impose the nine equations

$$
F=(2T(0)-U_0,\ U_2,\ U_4,\ U_6,\ U_8,\ U_{10},\ U_{12},\ U_{14},\ U_{16})=0.
$$

Together with evenness this gives exactly the claimed zero derivatives.
The script computes the next coefficient $I_{20}$ directly from the
squared distances and cross-checks $I_{20}=2U_{18}/(20\cdot19)$.

| Root | $p$ approximately | $q$ approximately | Strict bounds for $I_{20}$ |
| --- | ---: | ---: | --- |
| increasing | 0.874091 | 7.405476 | $(2.09700975,2.09700977)\,10^{-15}$ |
| decreasing | 0.099996 | 10.470374 | $(-6.5575787,-6.5575786)\,10^{-12}$ |

These examples use their displayed mass and time units. To normalize the
total mass to one, divide all masses by $M$ and evaluate positions at
$t/\sqrt M$. This preserves the orders of vanishing. The examples lie
outside the proposed narrow distance shell.

## Recomputing the proof

The search used reflection symmetry to reduce the number of pair force
series. A damped Newton iteration located approximate roots. The checker
starts afresh with all six pairs, with no numerical solver in its proof.

For each pair put $d=q_i-q_j$, $s=d\cdot d$, $r=s^{-1/2}$ and $b=s^{-3/2}$.
The products in $r'=-s'b/2$ and $sb=r$ give successive coefficients by
convolution. At each degree $n$, the acceleration contribution to body $i$
is the degree-$n$ coefficient of $-m_jdb$. Divide the summed acceleration
by $(n+1)(n+2)$ to obtain the degree-$(n+2)$ position coefficient. This
recurrence follows the actual local solution since every initial distance
is positive and the vector field is smooth there.

For each stored center $c_0$, let $B$ be its closed coordinate box of
radius $10^{-60}$. Every interval endpoint is an integer divided by
$10^{90}$. Products and divisions round outwards, and integer square roots
bound the positive square roots. The same recurrence carries derivatives
with respect to all nine parameters, giving an interval matrix $J$
enclosing $DF(B)$. Compute the exact rational inverse $C$ of the midpoint
of $J$. In the maximum vector norm and corresponding maximum absolute row
sum norm, the script verifies

$$
\lVert C F(c_0)\rVert_\infty < 10^{-70},\qquad
\lVert 1-CJ\rVert_\infty < 10^{-40}.
$$

Here $1$ denotes the identity matrix. Hence $x\mapsto x-CF(x)$ maps $B$
strictly into itself and is a contraction. Its unique fixed point is a
zero of $F$ since $C$ is invertible. All other bounds are checked over
the enclosing box. The proof relies on the mathematics and the supplied
code, without a proof assistant.

## A check at positive time

For the increasing example a separate integration proves

$$
10^{-15}<I(1)-I(0)<3\cdot 10^{-15},\qquad
1.12207\cdot10^{-9}<I(2)-I(0)<1.12211\cdot10^{-9}.
$$

Use twelve steps of length $h=1/6$. Given starting position and velocity
boxes $Q,V$, first enclose positions by
$P=Q+[0,h]V+[-h^2,h^2]$ in each coordinate. The checker proves every
distance exceeds 1 throughout $P$ and each acceleration component has
magnitude strictly below 2 there. Twice integrating this bound prevents
a first exit before the end of the step. The velocity box is
$V+[0,h]A(P)$ for acceleration enclosure $A(P)$. These compact
collision-free bounds also give continuation.

For positions and velocities the script sums through degree 18 at the
step's start. Taylor's theorem bounds the degree-19 remainder by evaluating
the corresponding coefficient over the whole position and velocity
enclosure and multiplying by $h^{19}$. For velocity the coefficient is
20 times the degree-20 position coefficient. This repeats without assuming
that the initial cancellations hold later.

## Arbitrarily large mass ratios

Run `python3 -B families.py` in this directory. The two uniform certificates
use the exact decimal data in [families.json](families.json). Here the heavy
bodies start at $(0,0,\pm1)$ and move with velocities $\pm(V,0,\epsilon y)$,
where $V=\sqrt{(2+\delta)/8}+\epsilon x$. Their masses are $1$ and
$1+\delta$. The remaining bodies have the following data.

| Mass | Position | Velocity |
| --- | --- | --- |
| $\epsilon$ | $(a,b,h)$ | $(i,j,z)$ |
| $\lambda\epsilon$ | $(c,d,k)$ | $(u,v,w)$ |

* **Symmetric family.** For every $0<\epsilon\le10^{-16}$ take $\delta=0$
  and $h=k=i=j=u=v=y=0$. The root in the box of radius $10^{-9}$ about
  `symmetric` in coordinates $(a,b,z,c,d,w,\lambda,x)$ sets the virial
  equation and $U_2$ through $U_{14}$ of even degree to zero. Inertia is even,
  so the first departure is $I_{18}/\epsilon\in(7.85,7.89)\,10^{-14}$.
* **Four distinct masses.** Independently take $0<\epsilon\le10^{-25}$,
  $\delta$ within $10^{-25}$ of `delta` and $\lambda$ within $10^{-25}$ of
  `ratio`. The root about `distinct` has radius $10^{-13}$ in coordinates
  $(a,b,z,c,d,w,x,h,k,i,j,u,v,y)$. The fourteen equations are $I'(0)/2=0$,
  $2T(0)-U_0=0$, and $U_1=\cdots=U_{12}=0$. The first departure is
  $I_{15}/\epsilon\in(1.33738,1.33739)\,10^{-12}$. Thus even an open set
  of mass ratios admits fourteen vanishing derivatives at one instant.

Both boxes have nonzero tetrahedral volume and a shortening edge 13.
The limiting binary at $\epsilon=0$ is circular, so every equation and
the reported departure coefficients vanish identically there, for all
unknowns in their respective boxes. To retain information as the light
masses shrink, divide each equation by $\epsilon$. For any scalar entry
$f$ the identity

$$
f(\epsilon)/\epsilon=\int_0^1 \partial_\epsilon f(t\epsilon)\,dt
$$

permits a uniform enclosure by evaluating the derivative over the whole
parameter interval including zero. Smoothness holds because the initial
distances are positive and total mass stays positive. Nested differentiation
carries the parameter gradients of these divided equations as well. For
each fixed choice of allowed external parameters the same contraction
argument applies. Its central correction is below $1/32$ of the box radius
and its contraction factor is below $1/32$. The positive-mass conclusions
use strictly positive $\epsilon$.

[The dominant-primary limit](dominant-primary.md) considers a separate
regime where just one mass stays large, and uses constancy on an interval.

## Independent enclosure of the time interval

[crosscheck.py](crosscheck.py) reconstructs all four initial systems from
the decimal data with balls whose centers and radii are integer multiples
of $2^{-384}$. It evaluates the force series from the inverse-cube
relation $2s B'+3s' B=0$ for $B=s^{-3/2}$ and $s=r^2$. Its independent
root tests use the direct coefficients of inertia. The file does not
import the arithmetic or integration routines in the other checkers.

For the increasing root, the independent propagation uses 32 steps of
length $1/16$. It bounds the orientation of the tetrahedron away from
zero and the scalar product of edge 13 with its velocity strictly below
zero throughout every step. For the inertia it proves $I'''(t)>0$ on
$0<t\le2$. In the first step one can divide by $t^{17}$, because the
nineteen initial zero derivatives were proved exactly. On later steps
the sign test applies to $I'''$ itself.

For clarity, on a step $t=t_0+h s$, $0\le s\le1$, let $a_k$ be the
enclosures of the power coefficients of this test expression including
a final enclosure for the Taylor remainder divided by its power of $s$.
At each fixed $s$, take the actual value of that last coefficient.
The corresponding polynomial of degree $n$ has Bernstein coefficients
$$
 b_j=\sum_{k=0}^j a_k\binom{j}{k}/\binom{n}{k},\qquad 0\le j\le n .
$$
All lower endpoints are strictly positive. The Bernstein basis is
nonnegative and sums to one on this interval, giving the claimed strict
sign also between output frames. Integration using $I'(0)=I''(0)=0$
gives strict increase. The check uses two independent scales of time
for the initial jet and the subsequent propagation. The numerical
strings printed in its terminal summary are for display only.
