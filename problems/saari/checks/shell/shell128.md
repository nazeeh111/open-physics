# A four-body shell obstruction

**Claim.** Four spatial Newtonian bodies with positive masses of sum one and gravitational constant one cannot have all six distances in $[1,32/25]$ throughout a closed interval of duration $2^{17}/\omega$, with $\omega$ as in Section 1 evaluated at $h=32/25$. This assertion is uniform in the masses. It needs no constant inertia hypothesis. It gives a conditional exclusion for the proposed Saari problem. It does not exclude solutions that leave the shell. Rescaling distances by $a$ rescales the time unit by $\sqrt{a^3/(GM)}$ where $M$ is the original total mass.

The direct one-step argument below works on an interval of length $\pi/\omega$ for $h=1237/1000$. The extension to $32/25$ uses a long interval. The arithmetic checks use rational inequalities and exhaustive subdivision of a two-dimensional coefficient domain. Run Python 3 on check128.py with assertions enabled to reproduce them. The proof of the dynamical and Fourier steps is analytic.

## 1. Common estimates

Let $1<h<\sqrt2$, $D=h^2$, $q=1-1/(2D)$,
$$
 \omega^2=(1+h^{-2})/(1+h),\qquad
 \kappa=\omega^{-2},\qquad E=\kappa-1=(h^3-1)/(1+h^2).
$$
From now on use dimensionless time $\tau=\omega t$ and primes for derivatives in that time. On the three-dimensional space of real coefficients with zero sum write $Yc=\sum_i c_i x_i$. Normalize any nonzero coefficient vector by $\sum_{c_i>0} c_i=1$. Thus $\sum |c_i|=2$. With $T=\sum c_i^2$,
$$
 |Yc|^2=-\sum_{i<j} c_i c_j r_{ij}^2
 \ \ge\ B(c)^2=1-D+DT/2\ \ge\ 1-D/2>0.
$$
Indeed the sum of the weights across the two signs is one and the same-sign sum is $1-T/2$. Cauchy gives $T\ge1$. Therefore $Y$ is an isomorphism throughout the shell, even if we allow rank loss outside it.

Write $F=Y''+Y$. Newton's equations and $\sum c_i=0$ give
$$
 Fc=\sum_j m_j f_j(c),\qquad
 f_j(c)=\sum_{i\ne j} c_i(1-\kappa/r_{ij}^3)(x_i-x_j).
$$
The function $r-\kappa/r^2$ increases from $-E$ to $E$. The three unit rays from any vertex have pairwise dot products in $[0,q]$. This follows from the cosine rule, since $D<2$ and $(r^2+s^2-1)/(2rs)$ increases in $r,s\in[1,h]$. Hence
$$
 |Fc|^2\le \max_j|f_j(c)|^2\le M(c)^2
 = E^2\{(1-q)(T-a^2)+q(2-a)^2\},\qquad a=\min_i|c_i|.
$$
This estimate needs only the mass sum and positivity. At each of the two shell values, $D/2>E^2(1-q)$, so the difference $B^2-M^2$ is increasing in $T$. Except for two positive and two negative coefficients, one sign is a singleton, and $T\ge1+a^2+(1-a)^2/2$, allowing zeros. Substitution gives a strictly positive quadratic in $a$ for both shell values. At the smaller shell it is enough to use $T\ge4/3$ and replace $a$ by zero in the upper bound. Thus every vector with $B\le M$ has two coefficients of each sign. In that case $T\ge a^2+(1-a)^2+1/2$.

## 2. The one-step test

At $h=1237/1000$ the quadratic $B^2-M^2$ at $T=a^2+(1-a)^2+1/2$ has positive leading coefficient and negative discriminant. Its minimum is greater than $0.0006009$. So $M<B$ always.

At the midpoint of a closed interval of dimensionless length $\pi$, the real three-by-three matrix $Y^{-1}Y'$ has a real eigenvector $c$. The free oscillator through that data equals $(\cos s+\lambda\sin s)Yc$ and vanishes at a signed time $|s|\le\pi/2$. The exact solution there is bounded by the integral of $|Fc|$ with the absolute sine kernel, at most $(1-\cos s)M(c)\le M(c)$. This contradicts its lower bound $B(c)$.

## 3. An endpoint test on the larger shell

Set $h=32/25$, so $D=1024/625$ and $B_0=1-D/2=113/625$. For each center time $\tau$ at least $\pi/2$ from the boundary, define $Y_\pm=Y(\tau\pm\pi/2)$ and
$$
 H(\tau)=(Y_++Y_-)/2
 =\tfrac12\int_{-\pi/2}^{\pi/2}\cos u\,F(\tau+u)\,du .
$$
The identity follows by integrating the forced oscillator both ways. Thus $|Hc|\le M(c)$. The determinant of $Y_-^{-1}Y_+$ is positive since $Y$ stays invertible. It has an odd number of positive eigenvalues counted with algebraic multiplicity. Any coefficient vector in a positive eigenspace satisfies
$$
 B(c)\le (|Y_-c|+|Y_+c|)/2=|Hc|\le M(c).
$$
It has exactly two entries of each sign by Section 1.

One fixed unordered partition into two sign pairs occurs at every center time. To prove this, every positive eigenspace is one dimensional since a higher-dimensional space contains a nonzero vector with an entry zero. Near any time enclose each distinct positive eigenvalue in a separate disk centered on the real axis and away from zero and other roots. The number of roots with multiplicity in each disk is constant locally. Nonreal roots occur there in conjugate pairs. All real eigendirections in that disk have the original sign partition locally, by compactness of the unit sphere and uniqueness of the limiting eigenline. There are no additional positive roots locally, by invertibility and continuity of polynomial roots. Thus the parity of the positive root count for each partition is locally constant. The center interval is connected and the total parity is odd.

Relabel for one partition having odd parity and set
$$
 c_0=(1,1,-1,-1)/2,\quad d_1=(1,-1,0,0),\quad d_2=(0,0,1,-1).
$$
At each center choose a positive eigenvector $c=c_0+u d_1+v d_2$. Put $s=\max(|u|,|v|)$, $t=\min(|u|,|v|)$, $R^2=s^2+t^2$. Here $0\le t\le s<1/2$. In these coordinates
$$
 B^2=B_0+D R^2,\qquad
 M^2=m_0+m_1s+m_2s^2+m_3t^2
 =E^2[(3+6q)/4+(1+2q)s+s^2+2(1-q)t^2].
$$
Define a nonnegative measure of how far the lengths are from the two specified long edges and four short edges,
$$
 S=(D-r_{12}^2)+(D-r_{34}^2)+\sum_{i\in\{1,2\},\,j\in\{3,4\}}(r_{ij}^2-1),\qquad
 V=\tfrac12[S(\tau+\pi/2)+S(\tau-\pi/2)].
$$
The exact slack $|Yc|^2-B^2$ sums the same six terms weighted by $|c_i c_j|$. Write $v_{ij}$ for the average of the corresponding distance error at the two endpoints. Thus $0\le v_{ij}\le D-1$, $\sum v_{ij}=V$. Put $P=\sum |c_i c_j|v_{ij}$, with each pair used once. With $r_\pm=|Y_\pm c|$, $r=(r_++r_-)/2=|Hc|$, both $r_\pm\ge B$, so $|r_+-r_-|/2\le r-B$. Hence
$$
 P=(r_+^2+r_-^2)/2-B^2\le r^2-B^2+(r-B)^2
 =\frac{2r}{r+B}(r^2-B^2).
$$
Since $B\le r\le M$, this yields $r^2\ge B^2+(1+B/M)P/2$.

We now show, at every center,
$$
 |Hc_0|^2>A^2+\beta V,\qquad A=363/1000,\quad \beta=123/1000.
$$
Write $c=(1-s-t)c_0+d$. The magnitudes of the entries of $d$ are $(3s+t)/2,(s+3t)/2,(s-t)/2,(s-t)/2$ in some order. Apply the unit-ray bound from Section 1 to $d$, dropping the smallest magnitude and keeping the other three. The bound works by homogeneity for unnormalized $d$. The centered integral for $H$ gives
$$
 |Hd|\le E\sqrt J,\qquad
 4J=(1-q)(11s^2+10st+11t^2)+q(5s+3t)^2.
$$
If the claim failed, the triangle inequality would imply
$$
 B^2+(1+B/M)P/2\le r^2
 \le\min\{M^2,[(1-s-t)\sqrt{A^2+\beta V}+E\sqrt J]^2\}.
$$

Here is the exact subdivision certificate that excludes this. Begin with $[0,1/2]^2$. On a closed rectangle $[a,b]\times[c,d]$ discard it if $c>b$, or if $U=M^2(b,d)<L=B^2(a,c)$. Both squared bounds are increasing in both variables. Otherwise set
$$
 F_*=1-a-c,\quad Z=E^2J(b,d),\quad C_*=(1+\sqrt{L/U})/2.
$$
Round the square root down to a multiple of $10^{-7}$ using integer square root, with the lower bound verified by squaring. A lower estimate for each of the six weights is given by the list
$$
 1/4-b^2,\quad 1/4-d^2,\quad
 \{uv:u\in\{1/2-b,1/2+a\},\ v\in\{1/2-d,1/2+c\}\}.
$$
Sort these in increasing order with repetitions. The minimum possible weighted sum with these lower weights and total error $V$ is obtained by filling the cheapest entries first to their capacities $D-1$. Denote that piecewise linear sum by $P_*(V)$. An exchange of any error from a more expensive slot to a cheaper available one can only decrease the weighted sum, so $P\ge P_*(V)$.

For each of the six linear segments, let $X(V)=L+C_*P_*(V)$. Discard the part with $X>U$. On the remaining closed interval verify
$$
 T(V)=X(V)-F_*^2(A^2+\beta V)-Z>0,\qquad
 T(V)^2-4F_*^2 Z(A^2+\beta V)>0.
$$
These imply $X(V)>[F_*\sqrt{A^2+\beta V}+\sqrt Z]^2$, a contradiction. The first test uses linear endpoints and the second checks quadratic endpoints and an interior minimum when present. Whenever a rectangle cannot yet be discarded, bisect both coordinates and repeat on the four closed subrectangles. The supplied check128.py evaluates this argument by exact fractions, reaching 3,724 leaves at maximum depth eight. No point sampling enters the bound.

## 4. A scalar inequality and a geometric bound

For any real frequency $\xi$,
$$
 \cos^2(\pi\xi/2)\le a(1-\xi^2)^2+b(1-\xi^2)+c,\qquad
 (a,b,c)=(2/3,1/4,1/12).
$$
To verify this, write $x=\xi^2$. It suffices to show $\sin^2(\pi\sqrt x/2)/x\ge19/12-2x/3$ on $0<x\le19/8$. The alternating Taylor series through degree seven and $1.5707<\pi/2<1.5708$ bound $\sin(\pi\sqrt x/2)/\sqrt x$ below by
$$
 P(x)=1.5707-0.6462x+0.0796x^2-0.0047x^3.
$$
This is convex on that interval and its tangent $L$ at $3/2$ is positive there. The quadratic $L^2-19/12+2x/3$ is strictly positive by its discriminant. At zero the original inequality is equality.

Write $y=Yc_0$, $f=Fc_0$ and
$$
 W=a|f|^2+b\,y\cdot f+c|y|^2.
$$
For a vertex $j$, let $j'$ be its partner in the fixed sign partition, $e_j$ the coefficient unit vector and $d^j=\operatorname{sign}((c_0)_j)(e_{j'}-e_j)$. Put $D_j=Yd^j$, $z=\sum m_j D_j$. Consider the correction
$$
 Q=z\cdot f-y\cdot(z''+z)=(z\cdot y'-y\cdot z')'.
$$
Its integral is a boundary term. We prove the pointwise bound
$$
 W-\lambda Q\le 131/1000+\beta S,\qquad \lambda=3/50.
$$
The correction measures the difference between the effects of acceleration on the midpoint separation and on the directed edges. Its average vanishes even if the masses are very unequal.

Set $g_j=f_j(c_0)$, $W_j=a|g_j|^2+b\,y\cdot g_j+c|y|^2$ and $\eta=1/20$. Expand the expression as a weighted sum over ordered source pairs $(j,k)$ with weights $m_jm_k$. For the squared term use
$$
 |f|^2=\sum_jm_j|g_j|^2-\tfrac12\sum_{j,k}m_jm_k|g_j-g_k|^2.
$$
The nonnegativity of $|g_j-g_k-\eta(D_j-D_k)|^2$ bounds the negative term above. Exchanging $j,k$ in half the resulting cross terms shows that $W-\lambda Q$ is at most the weighted sum of
$$
 W_{jk}=W_j-\lambda[D_k\cdot g_j-y\cdot f_j(d^k)]
 -2a\eta(D_j-D_k)\cdot g_j+(a\eta^2/2)|D_j-D_k|^2.
$$
It is enough to bound each $W_{jk}$. By the symmetries of the two pairs we may take $j=1$. Interchanging the two pairs changes the signs of $y,g_j,d^k,D_k$ together, preserving every displayed product.

For $i=2,3,4$ write $u_i=x_i-x_1$, $z_i=|u_i|^2$, $\sigma_i=1-\kappa z_i^{-3/2}$. In the three rays the coefficients of $y,D_1,D_k$ are respectively
$$
 \alpha=(1/2,-1/2,-1/2),\qquad L=(1,0,0),\qquad
 K\in\{L,-L,(0,1,-1),(0,-1,1)\}.
$$
The coefficients of $g_1,f_1(d^k)$ are $\alpha_i\sigma_i,K_i\sigma_i$. Let $G_{i\ell}=u_i\cdot u_\ell=(z_i+z_\ell-r_{i\ell}^2)/2$, with diagonal $z_i$. Complete the square in $W_1$ by setting $C=1+b/(2a)$, $p_i=C-\kappa z_i^{-3/2}$. Then
$$
 W_1=a\Big|\sum_i\alpha_i p_i u_i\Big|^2+
 \big(c-b^2/(4a)\big)|y|^2.
$$
Besides the last squared-difference term of $W_{1k}$, which is affine in the squared distances, the correction to $W_1$ equals $\sum_{i,\ell}\sigma_i R_{i\ell}G_{i\ell}$ with
$$
 R_{i\ell}=\lambda(K_i\alpha_\ell-\alpha_i K_\ell)
 -2a\eta\alpha_i(L_\ell-K_\ell).
$$
Consequently $W_{1k}-\beta S$ is affine in each squared distance away from vertex one and separately convex in the other three. For the latter assertion, divide the second derivative in $z_i$ by $a\alpha_i^2\kappa z_i^{-7/2}$. Direct differentiation gives
$$
 \frac{6\kappa}{\sqrt{z_i}}-
 \left(\frac{3C}2+\frac{3R_{ii}}{4a\alpha_i^2}\right)z_i
 -\sum_{\ell\ne i}\left(
 \frac{\alpha_\ell}{\alpha_i}p_\ell+\frac{R_{i\ell}}{2a\alpha_i^2}\right)
 \left(\frac{3z_i}4+\frac{15(z_\ell-r_{i\ell}^2)}4\right).
$$
A direct rational lower bound is $102370183689/105536000000>0$. To reproduce it, divide the radii $\sqrt{z_i},\sqrt{z_\ell}$ independently into eight equal subintervals of $[1,h]$. Use the upper endpoint of $\sqrt{z_i}$ in the denominator. Bound the remaining linear term by endpoints. For each summand, the two parenthesized factors range between endpoint bounds because $p_\ell$ is increasing and $1\le r_{i\ell}^2\le D$. Take the largest of four endpoint products on each box and then the largest over the eight intervals for $\sqrt{z_\ell}$. The checker does this for every $K,i$ and interval for $\sqrt{z_i}$.

These algebraic estimates hold on the full box of six squared distances in $[1,D]^6$. Separate convexity places the maximum at a corner. For $n$ edges changed from $(h,1,1,1,1,h)$ in order $12,13,14,23,24,34$, one has $S=n(D-1)$. The verifier tests all four choices of $K$ on all 64 arrays, forms the scalar products by the cosine rule, and checks $W_{1k}\le131/1000+\beta n(D-1)$ by rational arithmetic.

## 5. Contradiction

Apply Plancherel's theorem and the scalar inequality in Section 4 to a smooth compactly supported vector function $u$. The multiplier of the average of shifts by $\pm\pi/2$ is $\cos(\pi\xi/2)$, and that of $u''+u$ is $1-\xi^2$. Hence the integral of the squared norm of the average is at most the integral of $W$ with $y,f$ replaced by $u,u''+u$.

The integral inequality also holds for a compactly supported continuously differentiable function with a piecewise bounded second derivative, by smooth approximation in the Sobolev norm including the first two derivatives.

Suppose the dimensionless interval is $[0,L]$ with $L=2^{17}$. Use a cutoff $\chi$ equal to one on $I=[6,L-6]$, zero outside $[0,L]$, and $3s^2-2s^3$ on the two ramps with $s=\tau/6$ on the left and $s=(L-\tau)/6$ on the right. Then $0\le\chi\le1$, $|\chi'|\le1/4$, $|\chi''|\le1/6$ away from the joins. Apply the integral inequality to $u=\chi y$, extended by zero.

The functions $y,z$ have norms at most $h$, being combinations of edge vectors with total absolute weight one. The norms of $f,z''+z$ are at most $2E<0.84$, by the ray bound and the triangle inequality. Both first derivatives $y',z'$ have norm at most $2h+(h+0.84)/2<4$, by a forward or backward unit-time difference and the bound for the second derivative. Thus on the ramps $|u''+u|\le0.84+2(1/4)4+h/6<3.1$ and the integrand on the upper side is at most $a(3.1)^2+bh(3.1)+ch^2<8$. The two ramps contribute at most $96$.

On $I$ the integral of $Q$ has absolute value at most $16h$ by its boundary formula. For $J=[6+\pi/2,L-6-\pi/2]$ the average of the two shifts of $u$ is exactly $Hc_0$. The two translates of $J$ are subintervals of $I$, each missing a total length $\pi$. Since $0\le S\le6(D-1)<4$, it follows that $\int_J V\ge\int_I S-4\pi$. The lower bound on $J$ and the upper bounds on the ramps and $I$ give
$$
 (A^2-131/1000)(L-12)
 \le A^2\pi+4\beta\pi+16h\lambda+96 .
$$
The left side exceeds $100$ and the right side is smaller than $100$, a contradiction. This explicit duration is a sufficient exclusion bound. It has not been optimized.
