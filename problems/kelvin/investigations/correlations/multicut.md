# A quantitative two-point formula for Kelvin's constant

A chord tests whether its endpoints have different labels. We construct a
distribution of chord lengths for which a **single finite weighted graph
partition problem** brackets Kelvin's constant to any prescribed accuracy.
The number of vertices grows at most polynomially in inverse accuracy.
Finding the minimum can still require exponentially many choices.

The obstacle in converting a grid assignment into Euclidean perimeter is
directional bias. A staircase surface can cost much more than the surface
it approximates. We smooth the labels by averaging over a ball and round
them simultaneously. The rounding loss is controlled by a probability
that three samples have three different labels. Six collinear tests
bound that probability entirely by two-point measurements.

## Statement and normalization

Use the definition of \(K_3\) in [the window theorem](../../proofs/finite.md).
Volumes are one, walls are counted twice, and labels may be disconnected.
Fix integers \(L,m\ge1\), put \(h=1/m\), and tile the flat torus of side
\(L\) with \((Lm)^3\) cubes of side \(h\). Partition the grid sites into
blocks of **at most \(m^3\) sites**. Write \(u(x)\) for the corresponding
piecewise constant labeling. Write \(dx\) for normalized volume on the
torus. Perimeters on it are also divided by \(L^3\). Volumes in the cap
always mean physical volumes, before this normalization.

Let \(D(v)\) be the probability that translating by \(v\) changes a label.
Write \(d(r)\) for its uniform average over directions at radius \(r\).
Specifically,
\[
 D(v)=\int {\bf1}_{u(x)\ne u(x+v)}\,dx,\qquad
 d(r)=\mathbb E_{e\in S^2}D(re).
\]
These definitions also work for any finite measurable labeling of the
torus. All displacements act modulo \(L\).

Here are the weights for the graph. The scale parameter is \(a>0\).
In the following formulas functions with a displayed support interval
are zero outside it. Values at endpoints have no effect.
\[
\begin{aligned}
 \mu(t)&=t/2 &&(0<t<2),\\
 \nu(t)&=\mu(t)(1+6t-3t^2),\\
 H(w)&=
 \begin{cases}
  27(8w+6w^2-3w^3)/32&0<w\le2,\\
  9(4-w)^2(9w-6)/32&2<w<4,\\
  0&\text{otherwise},
 \end{cases}\\
 \sigma(t)&=tH(3t)/2 &&(t>0),\\
 k(t)&=\mu(t)+2\nu(t)-\nu(t/2)/2+
       \sigma(t)+\sigma(t/2)/2-\sigma(t/3)/3,\\
 F(v)&=\int_0^v t^{9/8} k(t)\,dt,\qquad
 J_a(r)=\frac{3 a^{1/8}}{8r^{17/8}}F(r/a)\quad(r>0).
\end{aligned}
\]
We will show that \(J_a\ge0\) even though \(k\) takes both signs. Set
\[
 \mathcal E_a(u)=\int_0^\infty J_a(r)d(r)\,dr,\qquad
 M=\min_u \mathcal E_a(u)
\]
where the minimum runs over the capped grid partitions above. A pair of
sites is charged its weight precisely when its endpoints belong to
different blocks. This is a capacitated multicut.

**Theorem.** If \(\frac43(36a)^{1/8}<1\), then
\[
 \boxed{\displaystyle
 \frac{M-6/L}{1+7h/(2a)}
 \ \le K_3 \le\
 \frac{M+6/L}{1-\frac43(36a)^{1/8}} .}
 \tag{1}
\]
For \(0<\eta\le1/4\), take \(a=\eta^8/36\),
\(L=\lceil1/\eta\rceil\) and \(m=\lceil1/(\eta a)\rceil\).
The interval has width at most \(48\eta\) using \(M\le6\), and the
number of sites is \(O(\eta^{-30})\). This explicit convergence rate
does not by itself improve the numerical lower bound on \(K_3\).

## A chord length adapted to smoothing

Write \(f_i(x)\) and \(q_i(x)\) for the fractions of label \(i\) in the
ball of radius \(s\) and on its boundary sphere centered at \(x\).
Use the periodic lift, with multiplicities. Each \(f_i\) is Lipschitz.
Its weak gradient equals \(3/s\) times the average of the outward
normal over the part of the sphere of label \(i\), normalized by whole
sphere area. In any fixed direction the projection of a random unit
normal is uniform on \([-1,1]\). Integrating over the top fraction
\(q_i\) therefore gives
\[
 |\nabla f_i|\le(3/s)q_i(1-q_i).
 \tag{2}
\]
The distance between two independent uniform points on the unit sphere
has density \(\mu\), since their scalar product is uniform on \([-1,1]\).
Consequently
\[
 N_s:=\frac3s\int_0^2 d(st)\mu(t)\,dt
     =\frac3s\int\Big(1-\sum_iq_i^2\Big)\,dx.
\]

Use the [exponential clocks rounding of Buchbinder, Naor and Schwartz](https://cris.tau.ac.il/en/publications/simplex-partitioning-via-exponential-clocks-and-the-multiway-cut--2/).
Choose independent mean-one exponentials \(Z_i\), **once for the entire
torus**. At \(x\) choose the least ratio \(Z_i/f_i(x)\), ignoring zero
denominators. Ties can be broken by index. The probability of returning
\(i\) is \(f_i(x)\).

For two probability vectors \(p,q\) the probability of returning \(i\)
at both points is
\[
 \frac{p_i q_i}{\sum_j\max(p_i q_j,q_i p_j)}
 =\frac{p_i q_i}{q_i+b_i},\qquad
 b_i=\sum_j(p_i q_j-q_i p_j)_+,
\]
by conditioning on \(Z_i\). A zero numerator gives probability zero.
Since \(q_i+b_i\ge p_i\), the difference from \(p_i\) is at most \(b_i\).
Consequently the probability of disagreement is at most
\(\sum_{i<j}|p_i q_j-q_i p_j|\). Applying this at \(x,x+re\), dividing
by \(r\), and averaging over \(x,e\) bounds the expected full perimeter
density of the rounded partition by
\[
 \mathbb E P_{\rm round}\le
 2\int\sum_{i<j}|f_i\nabla f_j-f_j\nabla f_i|\,dx
 \le 2\int\sum_i(1-f_i)|\nabla f_i|\,dx .
 \tag{3}
\]
To justify the limit, twice the disagreement equals the sum of the
absolute translation differences of all rounded indicators. Mollifying
them can only decrease the integral of this sum. Divide by \(r\), average
over directions and multiply by two. For the mollified functions the
limit is the sum of their variations, since
\(\mathbb E_e|e\cdot v|=|v|/2\). On the right use differentiability almost
everywhere and the Lipschitz bounds for \(f_i\). Lower semicontinuity and
Fatou remove the mollifier on the left, also proving finite expected
perimeter.

Let \(A,B\) be independent uniform unit sphere points and \(C\) an
independent uniform unit ball point. Write \(T_s\) for the probability
that the labels at \(x+sA,x+sB,x+sC\) are all different, with \(x\)
uniform and independent. By (2) and (3),
\[
 \mathbb E P_{\rm round}\le N_s+(3/s) T_s ,
 \tag{4}
\]
because
\[
 \sum_i(1-2f_i)q_i(1-q_i)
   =2\sum_{i<j}q_iq_j(1-f_i-f_j).
\]
The expected volume fraction changed from \(u\) is the average of
\(D\) under uniform measure on the radius-\(s\) ball. Its normalized
radial density \(3t^2\) on \(0<t<1\) is at most \(6\mu(t)\).
Hence this expectation is at most \(2sN_s\).

## Six chords control three different labels

Call a collinear test a failure when the middle label differs from both
end labels. The number
\[
 {\bf1}_{u(X)\ne u(Y)}+{\bf1}_{u(Y)\ne u(Z)}
              -{\bf1}_{u(X)\ne u(Z)}
\]
is one for three different labels, two when just the middle label
differs and zero otherwise. It majorizes the failure indicator.

Given three points \(Y_1,Y_2,Y_3\), put \(G=(Y_1+Y_2+Y_3)/3\) and
\(X_i=3G-2Y_i\). For the three choices of \(i\), use each of the tests
\[
  (X_j,Y_i,X_k),\qquad (X_i,G,Y_i),
  \qquad \{i,j,k\}=\{1,2,3\}.
\]
In the first test \(Y_i\) is the midpoint. In the second the two
successive displacements are \(2(Y_i-G)\) and \(Y_i-G\).
All these constructions use lifted points before reading their labels.

If the three \(Y\) labels are different and the first three tests pass,
the three \(X\) labels must contain all three of them. Also \(X_i\)
cannot have the label of \(Y_i\). Thus the \(X\) labels are a cyclic
permutation of the \(Y\) labels. The three pairs of labels of
\((X_i,Y_i)\) now have empty intersection. At least one of the tests
through \(G\) must fail.

Apply this observation with \(Y_i=x+sU_i\) and
\((U_1,U_2,U_3)=(A,B,C)\). Let \(\nu\) denote the **sum** of the three
densities of the lengths \(|U_j-U_k|\), and \(\sigma\) the sum of
the densities of \(|U_i-(U_1+U_2+U_3)/3|\). These are the functions
in the statement, as verified below. Rotation symmetry and translation
invariance give
\[
 T_s\le
 \int \nu(t)[2d(st)-d(2st)]\,dt+
 \int \sigma(t)[d(st)+d(2st)-d(3st)]\,dt .
\]
Both integrands are nonnegative by the triangle inequality for
disagreements. Define
\[
 Q_s=\frac3s\int_0^4 k(t)d(st)\,dt.
\]
After changing variables, (4) gives
\[
 Q_s\ge \mathbb E P_{\rm round},\qquad Q_s\ge N_s.
 \tag{5}
\]

### Computing the radial densities

For independent isotropic vectors the difference has the same law as
the sum. Conditional on the length \(b>0\) of an isotropic vector, adding
an independent uniform sphere point of radius \(c>0\) gives length
density \(r/(2bc)\) on \((|b-c|,b+c)\). This is the same uniform
scalar-product calculation used for \(\mu\). In particular, the difference
of a unit sphere point and a uniform unit ball point has length density
\(3r^2(1-r/2)/2\) on \(0<r<2\), giving the stated \(\nu\).

For clarity, the following computation gives \(\sigma\) without any
angular quadrature. Let \(Z\) have radial density \(c t\) on \([b,d]\).
Write \(p(w)=\Pr(Z\in B_R(w e))\), independent of the unit vector \(e\).
Conditioning on \(t\) gives
\[
 p(w)=c\int_{[b,d]\cap[0,R-w]}t\,dt+
       \frac{c}{4w}\int_{[b,d]\cap[|w-R|,w+R]}
                        (R^2-(t-w)^2)\,dt
\]
for \(w>0\), with empty intervals contributing zero.
For \(2A-B-C\), take \(Z=2A-B\) and
\((c,b,d,R)=(1/4,1,3,1)\). For \(2C-A-B\), take \(Z=A+B\)
and \((c,b,d,R)=(1/2,0,2,2)\). In both cases the length density
at \(w\) after the ball convolution is \(3w^2p(w)/R^3\).
The two probabilities for \(0<w\le2\) are respectively
\(w(3-w)/48\) and \(1-w/4-w^2/24\).
For \(2<w<4\) they are
\((4-w)^2(w-1)/(48w)\) and \((4-w)^2(w+2)/(24w)\).
Use the first law twice and the second once, then divide the lengths
by three. This gives precisely \(\sigma\).

## A positive mixture of the signed kernels

The kernel \(k\) has total mass seven and first moment \(4/3\).
The latter follows because both families of triangle terms have zero
first moment. Its cumulative moment \(F(v)\) is nonnegative, for the
following elementary reasons.

* On \(0<t<2\) the terms involving just \(\mu,\nu\), divided by
  \(\mu(t)\), equal \(11/4+45t/4-93t^2/16\), at least two. Also
  \(0\le H\le18\). For example the cubic on \([0,2]\) has Bernstein
  coefficients \(0,9/2,63/4,27/2\) and that on \([2,4]\) has
  coefficients \(27/2,45/4,0,0\). Thus the negative \(\sigma\) term
  divided by \(\mu(t)\) has magnitude \(H(t)/9\le2\).
* For \(v\ge2\) let \(\alpha=9/8\), and write \(m_f=\int t^\alpha f(t)\,dt\).
  In the cumulative triangle terms, a positive dilation has no larger
  scale than the negative dilation. A contribution from a base length
  \(t\) is therefore at least the smaller of zero and its total
  contribution at infinite cutoff. As \(2-2^\alpha\) and
  \(1+2^\alpha-3^\alpha\) are negative, this gives
  \[
   F(v)\ge m_\mu-(2^\alpha-2)m_\nu-
                  (3^\alpha-1-2^\alpha)m_\sigma .
  \]
  The second moments of \(\nu,\sigma\) are \(26/5,26/15\), respectively,
  by independence and \(\mathbb E|C|^2=3/5\). Each law has mass three.
  Hence \(m_\nu\le3(26/15)^{9/16}<4.10\) and
  \(m_\sigma\le3(26/45)^{9/16}<2.21\) by concavity. Direct integration
  gives \(m_\mu=2^{\alpha+1}/(\alpha+2)>1.39\). Finally
  \(2^\alpha-2<0.182\) and \(3^\alpha-1-2^\alpha<0.262\).
  The resulting lower bound exceeds \(0.06\). All comparisons can be
  checked by integer powers.

Use the probability density
\(w_a(s)=a^{1/8}/(8s^{9/8})\) on \(s\ge a\). Changing variables
\(r=st\) and then \(t=r/s\) gives
\[
 \int_a^\infty w_a(s) Q_s\,ds=\mathcal E_a(u).
 \tag{6}
\]
Absolute integrability follows from bounded disagreement and integrable
\(w_a(s)/s\). In particular \(J_a\) is a **nonnegative** radial density
of weights. Its total mass and first moment are
\[
 \int J_a(r)\,dr=\frac7{3a},\qquad
 \int rJ_a(r)\,dr=4.
 \tag{7}
\]
These follow by mixing the two moments of \(k\). The first-moment
calculation is absolutely convergent as well.

## Lower endpoint of (1)

For a BV partition with full perimeter density \(P\), the translation
estimate in direction \(e\) bounds twice the disagreement by \(r\)
times the summed directional variations. Averaging in \(e\) gives
\(d(r)\le rP/4\). By (7), \(\mathcal E_a(u)\le P\).

Take a finite capped partition of the open cube of side \(L\) with
interior full perimeter density \(p\). Identifying the faces adds at
most \(6/L\). In each grid cube \(B\) write \(a_{Bi}\) for the fraction
occupied by label \(i\). The fractional assignment with entries \(a_{Bi}\)
has row sums one and column sums at most \(m^3\). It is feasible for a
minimum cost flow with cost \(1-a_{Bi}\) on edge \(Bi\). By integral
capacities there is an integral assignment of no greater cost. Its
disagreement with the initial labeling is at most
\[
 (Lm)^{-3}\sum_B (1-\sum_i a_{Bi}^2)\le 3hp/4.
\]
The last inequality is the cube estimate in the window theorem. For
each indicator, twice its Bernoulli variance times the cube volume is
the integral of its absolute deviation from its mean. Comparing two
points by changing coordinates one at a time bounds that integral by
\(h/2\) times the sum of its directional variations in the cube.

Both ends of a chord can be affected. By (7),
\(M\le p+6/L+7hp/(2a)\). The window theorem permits \(p\) arbitrarily
close to a number at most \(K_3\), proving the lower endpoint.

## Upper endpoint of (1)

Start with a grid assignment attaining \(M\). At each scale \(s\),
round its smoothed labels as above. For a realization changing volume
fraction \(b\), the sum of positive volume increases divided by \(L^3\)
is at most \(b\). The fraction occupied by new labels of volume greater
than \(1+\tau\) is at most \((1+1/\tau)b\), since each started at most
one. Split just these labels by a uniformly translated unit grid on the
torus. Give a fresh label to each resulting piece. The expected extra
perimeter density is at most \(6(1+1/\tau)b\), by slicing in each of the
three directions and counting both traces. The integrality of \(L\)
allows the grid on the torus.

A generic cut along a fundamental cube preserves interior perimeter
density. Dilate lengths by \((1+\tau)^{-1/3}\) to restore the cap.
Repetition and sparse completion as in the window theorem yield
\[
 K_3/(1+\tau)^{1/3}
 \le Q_s+6/L+12(1+1/\tau)sN_s .
\]
Here we took expectations and used (5) and \(\mathbb E b\le2sN_s\).
To apply the integer window theorem after dilation, tile a large integer
cube by as many complete dilated windows as fit. Partition the remaining
three strips by a unit grid with fresh labels. Their volume and perimeter
are of order the square of the large side for each fixed window.

Now set \(\tau=6\sqrt{s}\) and use \(N_s\le Q_s\). This gives
\[
 Q_s\ge (1-6\sqrt{s})_+ K_3-6/L.
\]
Indeed the factor of \(K_3\) before weakening is
\((1+6\sqrt{s})^{-1/3}/(1+2\sqrt{s}+12s)\).
For \(\sqrt{s}\le1/6\) it is at least \(1-4\sqrt{s}-12s\), and
otherwise nonnegativity suffices. Finally
\[
 \int_a^\infty w_a(s)\min(1,6\sqrt{s})\,ds
 \le \frac43(36a)^{1/8}
\]
by splitting at \(1/36\). Equation (6) proves the upper endpoint.

The unit cube grid gives \(M\le6\). With the stated choices in terms
of \(\eta\), the upper endpoint exceeds \(M\) by at most \(21\eta\),
and the lower endpoint falls below \(M\) by at most \(27\eta\).
This proves the width claim.

## Finite evaluation

For any displacement \(v\), \(D(v)\) is the tensor-product linear
interpolation of the discrete disagreement fractions at the eight
neighboring grid displacements. This follows by conditioning on the
location within a grid cube. Each coordinate slope has magnitude at
most \(1/h\). For rational \(a\), approximate the integral against
\(J_a(|v|)/(4\pi |v|^2)\) by rational boxes, bounding the error uniformly
for all assignments. The tail outside radius \(R\) costs at most
\(4/R\) by (7). Near zero, integrate the first polynomial piece of
\(k\) in the formula for \(F\) to bound the weight of the removed ball.
Away from zero, interval bounds and the interpolation slopes suffice.
All factors including \(\pi\) and fractional powers have rational
enclosures. Enumerating the finitely many partitions and bounding the
minimum from both sides gives (1) with arbitrarily small additional error.
Equivalently, use the convex hull of all feasible pair disagreement
matrices and minimize the enclosing linear objectives over it.

The result is a finite **value certificate**. It does not supply a fast
optimization method or a small explicit equal-volume foam attaining the
upper endpoint.

For a rational target width $\varepsilon>0$, use
$\eta=\min(1/4,\varepsilon/120)$ and compute the minimum within
$\varepsilon/6$ by enclosing the objective uniformly over assignments.
Substitute the lower and upper endpoints for $M$ on the respective
sides of (1). Their total additional contribution to the width is
at most $5\varepsilon/12$, since the reciprocal upper denominator
is at most $3/2$. The total is strictly below $\varepsilon$.
