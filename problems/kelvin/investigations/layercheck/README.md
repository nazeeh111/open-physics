# Independent checks of the fifty-layer scores

For the doubly stochastic [allocation](../transportclock/allocation.txt)
the full perimeter bound is **greater than 5.178816464223**.
For the separate [free matrix](../transportclock/free.txt) the
**unnormalized score numerator exceeds 5.305181159430**.
This calculation checks the numerical part of the [transport comparison](../transportclock/transport.tex).
It uses solid-ball intersections, integrates the clock times by threshold
crossings, and bounds the radial midpoint error by variation.

From the Kelvin root run

```sh
python3 -B investigations/layercheck/certify.py
python3 -B investigations/layercheck/certify.py --free
```

Use Python 3.10 or later with assertions and a C++17 compiler supporting
128-bit integers. The program uses one thread, no third-party packages
and no floating-point operations. The first command reproduces the
[perimeter transcript](transcript.txt). The second uses
[free.txt](../transportclock/free.txt), with positive rows of sum one
and unequal column sums. Its [transcript](free-transcript.txt) records
only the unnormalized score numerator. Using this score for an area
comparison requires a separate cost estimate.

## Quantity being checked

Use lengths relative to the radius of a unit-volume ball. Write $s=8/25$,
$N=50$, and let $\Phi,\phi$ be the standard normal distribution and density.
In the notation of the comparison put $a(z)=-\log\Phi(z)$,
$f(u)=\Phi^{-1}(e^{-u})$ and $L(h)=\int_0^h f(u)\,du$. The claimed
lower bound on full perimeter per unit volume for the doubly stochastic
matrix is the following expression. For the free matrix this same
expression denotes only the score numerator.

$$
\frac{\sqrt{2}(36\pi)^{1/3}}{s}\,\mathcal I,\qquad
\mathcal I=\int_0^\infty\int_0^\infty e^{-t}r^2 L(h(t,r))\,dr\,dt .
$$

Here $h$ starts at zero and has velocity $\alpha_i(r)$ on
$[t_i,t_{i+1}]$, with $t_i=-\log(1-i/N)$, $0\le i<N$ and
$t_N=\infty$. Rows and columns are indexed from zero. The verifier checks
that each matrix entry is positive and both sets of sums are one after
division by $10^9$ for the first matrix. Only the row sums equal one
for the second matrix.

## Solid-ball overlaps

Let $\nu$ have density $(2/3)x^4\phi(x)$ for $x>0$, and let $z_j$ be
its quantiles of order $j/N$. For $w=sx$, let $U_w(r)$ be the fraction
of a radius-$w$ ball inside a unit ball when their centers are distance
$r$ apart. Then

$$
D_j(r)=\int_0^{z_j} U_{sx}(r)\,d\nu(x),\qquad
\alpha_i(r)=N\sum_j A_{ij}(D_{j+1}(r)-D_j(r)).
$$

For $w<|1-r|$, the fraction is $1$ if $r<1$ and zero otherwise.
For $w>1+r$, it is $1/w^3$. In between, adding the two cap volumes
and dividing by $4\pi w^3/3$ gives

$$
U_w(r)=\frac{(1+w-r)^2\left(r^2+2r(1+w)-3(1-w)^2\right)}
                 {16rw^3}.
$$

For $m_j(x)=\int_x^\infty y^j\phi(y)\,dy$ use $m_0=1-\Phi$,
$m_1=\phi$ and $m_j=x^{j-1}\phi+(j-1)m_{j-2}$. The middle
integrand has the upper-tail primitive

$$
P_r(x)=\frac{(r-1)^3(r+3)m_1(x)+6(1-r^2)s^2 m_3(x)
                 +8rs^3 m_4(x)-3s^4 m_5(x)}{24rs^3}.
$$

A primitive evaluated at the left endpoint minus its value at the
right gives that piece of the integral. On the outer range the primitive
is $2m_1/(3s^3)$. On the inner range use the cumulative mass
$1-2m_4/3$ when $r<1$. These formulas involve no radial antiderivative
of the hazard.

## Replacing the score by thresholds

Take $M=7$, $T=22$, $R=3$, $Z=4096$ and $\Delta=1/Z$. Clipping $f$
to $[-M,M]$ and integrating in $u$ gives exactly

$$
L_M(h)=\int_{-M}^M\min(h,a(z))\,dz-Mh.
$$

Indeed $f(u)>z$ is equivalent to $u<a(z)$. For $h\le T$ this is a
lower bound for $L(h)$ because $\Phi(-M)\le e^{-M^2/2}<e^{-T}$.
For $t\ge T$ the possible overestimate is at most $\sqrt{2t}\,h$,
since $h\le t$ and $f(u)\ge-\sqrt{2u}$ by the normal tail bound.
The spatial average of $h$ satisfies $\int_0^\infty r^2h(t,r)\,dr=t/3$
by convolution and normalization. Thus it suffices to subtract

$$
E_t=(T^2+2T+2)e^{-T}/3
$$

for the whole time tail, using $\sqrt{2t}\le t$ there. Outside $r=R$
we omit the entire integral. For $t\le T$ its integrand is nonnegative,
since each velocity is at most $N$ times the Gaussian probability of the
unit ball and $h\le NT\Phi(-(R-1)/s)\le NT e^{-18}<1/2$.
For $t>T$ the same allowance $E_t$ covers the possible negative part
there as well as the overestimate inside $R$.

Use all $2MZ$ midpoints on $[-M,M]$ in decreasing order. At each
midpoint $z_j'$ compute a nonnegative lower bound $y_j\le a(z_j')$.
The score used in the sum is

$$
B(h)=\Delta\sum_j \min(h,y_j)-Mh .
$$

It satisfies $B(h)\le L_M(h)+\Delta^2$. In fact $a$ is convex and
decreasing, with $|a'|\le8$ on this interval. To see these facts put
$q=\phi/\Phi$. Then $a''=q(z+q)>0$ because
$z\Phi(z)+\phi(z)=\int_{-\infty}^z(z-u)\phi(u)\,du$. Also
$\Phi(-v)\ge\phi(v)/(1+v)$ for $v\ge0$, by differentiating the
difference and using its zero limit at infinity. The midpoint rule
underestimates on every panel where $\min(h,a)$ is constant or convex.
At most one panel straddles the switch. Replace $a$ there by its
tangent at the midpoint. The clipped tangent is at least the midpoint
value on the left half and loses at most $8$ times distance from the
midpoint on the right half. This costs at most $\Delta^2$ after
integration. Replacing the exact midpoint values by lower bounds can
only decrease the sum. Charge $E_z=R^3\Delta^2/3$.

## Integrating all clock times

Write $h_i=h(t_i,r)$ and $k=N-i$. For each threshold $y$,

$$
\int_0^\infty e^{-t}\min(h(t,r),y)\,dt
=\frac1N\sum_{i=0}^{N-1}\alpha_i
   \min\!\left(1,\ k\left[1-\exp\left(-\frac{(y-h_i)_+}{\alpha_i}\right)\right]\right).
$$

A term with zero velocity is zero. To prove the identity, integrate by
parts. The derivative is the velocity until $h$ first reaches $y$ and
zero afterwards. Integrate $e^{-t}$ from $t_i$ to the earlier of
that crossing and $t_{i+1}$. In particular
$\int e^{-t}h\,dt=N^{-1}\sum_i\alpha_i$. These formulas include
the last infinite stratum exactly.

The implementation carries upper bounds on the initial heights $h_i$
by accumulating upper products of widths and velocities. If a threshold
is at least the upper end height, its factor is one. Otherwise evaluate
the current factor using the upper height and upper velocity inside
the exponential and a lower velocity outside. Drop its nonnegative
contributions from subsequent strata. The thresholds are sorted, so
each one needs at most a single exponential per radius. The final term
$-M N^{-1}\sum_i\alpha_i$ uses the upper velocities.

## Bounding the radial midpoint error

This step uses the variation of the radial derivative, including the
jumps introduced by the threshold sum. Let $\lambda_t$ be the time
integral from zero to $t$ of the mixing laws of the physical radii $w$.
It has mass $t$ and $h=\int U_w\,d\lambda_t(w)$. Put
$b(t)=\int w^{-1}\,d\lambda_t(w)$. For each ball, $U_w$ decreases and
$\int_0^\infty U_w(r)\,dr\le1$, since the full line through the center
cuts a translated unit ball in length at most two and the convolution
is even. Differentiating the overlap formula on the middle range gives

$$
-r^2 U_w'(r)=
\frac{((1+w)^2-r^2)(r^2-(1-w)^2)}{16w^3}\,3.
$$

It is zero off that range. This nonnegative function rises and falls
once, with maximum $3/(4w)$. Consequently
$\|r^2 h'\|_\infty\le3b(t)/4$ and
$\operatorname{Var}(r^2h')\le3b(t)/2$, with primes for $r$.
The derivatives can be integrated in the weak sense by Fubini, since
$\int |U_w'|\le1$.

For $g=r^2 B(h)$, use
$g'=2rB(h)+r^2h' B'_+(h)$. The piecewise linear $B$ is concave,
$B(0)=0$ and $|B'_+|\le M$. Its composed derivative $B'_+(h)$ is
nondecreasing in $r$, of variation at most $2M$. The first term in
$g'$ has variation at most $4Mt$ by
$\int_0^R r|h'|\,dr\le\int_0^R h\,dr\le t$. The product in the
second term has variation at most $3Mb(t)$. For the doubly stochastic
matrix, averaging against $e^{-t}\,dt$ restores the Gaussian layer law,
so $\int e^{-t}b(t)\,dt=2\sqrt{2/\pi}/(3s)$. The mean variation
is at most $M(4+2\sqrt{2/\pi}/s)<63$.

On a panel of length $1/K$, the midpoint error is bounded by
$1/(8K^2)$ times the variation of the derivative on the panel.
Subtract a line through the midpoint with slope between the one-sided
derivatives there. On each half, bound the residual by distance from
the midpoint times the corresponding variation, splitting a possible
jump between the halves. Summing and then averaging in time costs
$E_r=63/(8K^2)$ for $K=4096$.

### Unequal column sums

The time average for the free matrix weights each radius band by
its column sum $c_j=\sum_i A_{ij}$. The same Fubini calculation gives

$$
\int_0^\infty e^{-t}b(t)\,dt=\frac{2\Theta}{3s},\qquad
\Theta=\sum_{j=0}^{N-1} c_j\big[m_3(z_j)-m_3(z_{j+1})\big].
$$

The quantile brackets are contained in $[0,8]$ with width $2^{-80}$.
On that interval $|m_3'|\le512$. Including the moment arithmetic
below, each endpoint costs at most $2^{20}+512 H 2^{-80}<2^{70}$
integer units. The verifier checks $M(4+2\Theta/s)<61.402$.
Hence $E_r=61.402/(8K^2)$ in this case. All other numerical bounds
above use only the row sums and positivity. In particular each row
mixture still has density at most $N$ times the original Gaussian.

## Arithmetic enclosures

The integer scales are $H=2^{140}$ for normal functions and $S=2^{56}$
for the velocities. All rounding below is directed or covered by the
stated absolute allowances.

* The identity $\pi/4=\arctan(1/2)+\arctan(1/3)$ and two alternating
  partial sums enclose $\pi$. Integer square roots enclose $1/\sqrt{2\pi}$
  at scale $2^{350}$. At $c=k/16$ with $0\le c\le13$ the exponential
  series for $\exp(-c^2/2)$ and its integral use terms 0 through 400,
  with term 401 included on the lower side. The neglected terms alternate
  and decrease. Integer intervals cover all running terms.
* For $x=c+y$, $0\le y<1/16$, the density coefficients satisfy
  $(j+1)p_{j+1}=-cp_j-p_{j-1}$, $p_0=\phi(c)$, $p_{-1}=0$.
  The verifier checks the coefficient widths at scale $H$ are at most
  two. Integration for $\Phi$ increases the rounding allowance to three.
  Horner evaluation towards minus infinity adds at most one unit per
  step, contracted by $1/16$. The density has modulus below one on the
  complex disk of radius one about $c$, since its imaginary coordinate
  has magnitude at most one. Thus the tail after degree 40 costs less
  than one unit at scale $H$ by Cauchy's estimate, also after integration.
  Eight units suffice for both functions.
* The four moment formulas consequently cost at most $2^{20}$ units
  each, using $x\le13$. The 49 interior quantiles are bracketed on a
  grid of step $2^{-80}$, testing the two endpoint signs with this
  allowance. Using a lower quantile endpoint costs at most $2^{-76}$
  in cumulative mass since the density peaks at two and is below 16.
  The verifier checks that the sum of absolute coefficients in the
  primitive $P_r$ is at most $2^{24}$. The other primitive factors
  are below 32. Hence the arithmetic error in each cumulative integral
  is below $2^{46}$ units at scale $H$ and the quantile error is at
  most $2^{64}$ units. Even allowing $2^{70}$ units per cumulative
  value, differencing, multiplying by $N$ and converting to scale $S$
  costs less than one unit before the final floor.
* Each layer probability therefore lies between the reported integer
  minus one and that integer plus two, in units of $1/S$. Clipping a
  negative approximation to zero preserves the enclosure. Multiplying
  by a stochastic row and flooring gives the interval from minus one
  to plus three used in the C++ program.
* For the score abscissae use the upper normal CDF and binary reduction
  for $-\log$. The positive series for $2\operatorname{atanh}$ with
  argument at most $1/3$ through degree 99 gives a lower value.
  Time widths use $2\operatorname{atanh}(1/(2k-1))$ for $k\ge2$,
  rounded up, with tail after degree 47 below $3/(2k-1)^{49}$.
* For an exponent ratio with numerator $u$ and denominator $v$ in the
  same integer units, cap $u$ at $64v$. The program takes
  $\lfloor u\lfloor2^{88}/v\rfloor/2^{44}\rfloor$ as a lower integer
  code in units of $2^{-44}$. Split it into four base-$8192$ digits.
  The table starts with $e^{-b}\le1-b+b^2/2$ for $b=2^{-44}$, multiplies
  upwards at scale $H$, then converts upwards to $S$. Products in C++
  are rounded upwards. Each nonnegative threshold factor is rounded down
  to scale $2^{40}$ before summation.
* Widths and probabilities are at most $S$ in integer units. Thresholds
  and heights are below $32S$ or equal to this artificial final cap.
  The sum of upper velocities is at most $50S$, and the threshold count
  accumulator is below $2^{56}$. Each fits unsigned 64 bits. Wide
  products use 128 bits. The reciprocal product is at most $2^{94}$,
  the probability products at most $2^{112}$ and the positive
  accumulator below $2^{118}$. The signed weighted sum fits 128 bits
  since there are fewer than 30,000 radii and each squared odd index is
  below $2^{32}$.

For the returned integer $D$, the midpoint contribution is at least
$D/(4K^3 S)$ by the radii $(2j+1)/(2K)$. Subtract $E_r+E_z+E_t$.
The calculation bounds $e^{-T}$ by the reciprocal of a positive
exponential partial sum. A rational sixth-power comparison uses the
lower bound on $\pi$ to certify the final decimal. These calculations do
not test optimality of either matrix or reproduce the proof of the
geometric comparison.

