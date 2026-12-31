# Two independent elementary tests

## Four-body shell comparison

Take $G=\sum_i m_i=1$ with four positive masses and put
$$
 h=1237/1000,\qquad \omega^2=(1+h^{-2})/(1+h).
$$
No Newtonian trajectory can have all six distances in $[1,h]$ on a closed time interval of length $\pi/\omega$. No constant-inertia hypothesis is needed. The duration matters, since a trajectory can start inside the shell and remain there for a short time by continuity.

Let $Xc=\sum_i c_i q_i$, $Vc=\sum_i c_i v_i$ on the real three-dimensional space $\sum c_i=0$. For any nonzero $c$, normalize $\sum |c_i|=2$ and put $B=\sum c_i^2$, $x=\min |c_i|$. The positive and negative coefficients have totals 1 and $-1$. Consequently
$$
 |Xc|^2=-\sum_{i<j}c_i c_j r_{ij}^2\ge1-h^2+h^2B/2,
 \qquad B\ge1.5-2x+2x^2.
$$
For the second inequality, with two coefficients of each sign, the pair containing $x$ contributes $x^2+(1-x)^2$ and the other at least $1/2$. With a singleton sign the bound is $1+x^2+(1-x)^2/2$, which is at least as large. Zero coefficients can be assigned to either side. In particular $B\ge1$ and $1-h^2/2>0$, so rank-deficient configurations are impossible in the shell.

At the midpoint of the proposed interval, $X^{-1}V$ has a real eigenvector by odd dimension. Choose it as the normalized $c$, so $Vc$ is parallel to $Xc$. Choose a direction of time in which the free harmonic solution with the same position and velocity first reaches zero in a time $0<\tau\le\pi/(2\omega)$.

For any fixed vertex $j$, the directions from $j$ to two different other vertices have cosine between 0 and $1-t$, where $t=1/(2h^2)$. Indeed $(a^2+b^2-c^2)/(2ab)$ is positive and increasing in each adjacent side for sides in $[1,h]$, since $h^2<2$. The scalar $\omega^2 r-r^{-2}$ ranges monotonically from $-(1-\omega^2)$ to $1-\omega^2$. Thus Newton's equation, by grouping the force contributions according to their source vertex and using $\sum m_j=1$, gives
$$
 |(Xc)''+\omega^2 Xc|\le (1-\omega^2)
 \sqrt{(1-t)(2-x)^2+t(B-x^2)}.
$$
In detail, for source $j$ the squared norm without the mass and the scalar bound is at most
$(1-t)(2-|c_j|)^2+t(B-c_j^2)$, by expanding the square, bounding diagonal terms by one and cross terms in absolute value by $1-t$. This decreases with $|c_j|$. The full vector is a convex combination of these source contributions. In deriving the oscillator term one uses $\sum c_i=0$.

At time $\tau$ the homogeneous term vanishes, and the integral of the nonnegative Duhamel kernel $\sin(\omega s)/\omega$ from 0 to $\tau$ is at most $1/\omega^2$. This contradicts the lower bound if
$$
 1-h^2+h^2 B/2-
 \left(\frac{h^3-1}{h^2+1}\right)^2
 [(1-t)(2-x)^2+t(B-x^2)]>0.
$$
The expression increases with $B$. On substituting its lower bound one gets a quadratic with positive leading coefficient, minimum in $[0,1/2]$, and exact minimum
$$
 \frac{324207565214323914300857835210435119722251141431}
 {539529005969935321621008112070789243848000000000000}
 >0.
$$
[check_shell.py](check_shell.py) checks this rational comparison and gives a negative minimum at $h=1238/1000$. A negative minimum only shows that this estimate has ceased to prove exclusion.

## Any finite number of bodies with band-limited squared distances

Assume a real positive-mass constant-inertia motion. The squared distances are real and bounded along the full real trajectory, and the positive potential is constant, by [the compactness argument](recurrence.md). Suppose each squared distance extends to an entire function $f$ of finite exponential type, meaning $|f(z)|\le C e^{A|z|}$ for constants $A,C$. This includes finite sums of real-frequency harmonics with arbitrary frequencies. Then the distances are all constant. In three dimensions this gives a relative equilibrium by the final section of [the entire trajectory argument](entire.md).

Here is a direct simultaneous-growth proof. For one nonconstant squared distance take $M\ge\sup_{\mathbb R}|f|$ and $u(z)=\log(|f(z)|/M)$. On the upper half-plane put
$$
 \sigma=\sup_{\operatorname{Im}z>0}\frac{u(z)}{\operatorname{Im}z}.
$$
Reflection and Liouville imply $\sigma>0$. To show finiteness, use the Poisson majorant for the subharmonic function $u$ on the upper half-disk of radius $R$. Its diameter values are nonpositive. For each fixed upper half-plane point $w$,
$$
 u(w)\le\int_0^\pi p_R(w,\theta)u(R e^{i\theta})\,d\theta,\qquad
 p_R(w,\theta)=\frac{2\operatorname{Im}(w)\sin\theta}{\pi R}(1+O_w(R^{-1})).
$$
The kernel is the difference of the disk Poisson kernels at $w,\bar w$. The error is uniform in angle by combining denominators before expanding. Zeros can be handled by truncating $u$ below before taking limits. Since the arc values are bounded above by $O(1+R)$, this gives a bound $u(w)\le C_1\operatorname{Im}w$ independent of $w$ after taking $R\to\infty$.

Now $d(z)=\sigma\operatorname{Im}z-u(z)\ge0$. The same comparison, using harmonicity of $\operatorname{Im}z$, gives
$$
 \limsup_{R\to\infty}\frac{2}{\pi R}\int_0^\pi \sin\theta\,d(R e^{i\theta})\,d\theta
 \le \frac{d(w)}{\operatorname{Im}w}.
$$
The infimum of the right side is zero by definition of $\sigma$. Sum the resulting estimates over the finitely many nonconstant distances. In the angular interval $[\pi/3,2\pi/3]$ we can choose an angle $\theta_R$ at which all deficits are $o(R)$. Thus every nonconstant squared distance tends to infinity in modulus along the same sequence $R e^{i\theta_R}$.

Continue the constant potential along paths avoiding all the isolated zeros to these points. Each nonconstant contribution tends to zero regardless of the square-root branch. Constant contributions stay fixed. This contradicts the strictly positive sum of the nonconstant contributions on the original real interval.
