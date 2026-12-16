# Independent check of the angular barrier

I verified Stack+ packet 5828e0ef089f6c5dc8ef3e2f147b94b3bafc699b5b3379a824abc169dfb43214 at the workspace root. The original work/crossed14/plan.md had SHA-256 1461ae0c9eafbeb8fc920f7c129f1f2f7b3b2b0d860538595666b29aef636170. Its displayed $L$ formula has a sign error. The appended plus-sign correction is valid. The angular argument then passes subject to the separate uniform certificate for $J$. The checks below give $L\le1$ on the full sector without an interval subdivision. This report does not independently certify the $J$ polynomial inequalities.

Under $w=(z-\delta)^2$ the point $a$ becomes $x=(a-\delta)^2>0$. For real boundary values $h$ the upper normal derivative of the half-plane Poisson integral at $x$ is
\[
 \pi^{-1}\operatorname{PV}\int_{\mathbb R}
       \frac{h(u)-h(x)}{(u-x)^2}\,du
 =\pi^{-1}\operatorname{PV}\int_{\mathbb R}
       \frac{dh(u)}{u-x}.
\]
The jump from $C$ to $f(\delta)$ at zero contributes $(C-f(\delta))/x$ in the second integral. Changing variables on the positive half-line and multiplying by the map derivative gives $2J_\delta/(\pi(a-\delta))$. Thus a negative $J_\delta$ produces a strict downward normal cusp. Near a contact point the two harmonic bounds have the same tangential slope and opposite normal slopes. Their circular mean has the corresponding negative first-order decrement, contradicting the submean inequality after the specified compact upper limits. One can apply the comparison on truncated quadrants, using positive multiples of $\Re((z-\delta)^{1/2}+(z-\delta)^{-1/2})$ on the large and small circular walls. Choose a slightly smaller positive half-plane cutoff for normal convergence if needed along $\Re z=\delta$.

For $\kappa=1-\delta/a$, set $K_\delta(y)=(a-\delta)^2/((a-\delta)^2-(y-\delta)^2)$. The exact correction on $y\ge\delta$ is
\[
 J_\delta(C,f)-\kappa J_0(1,f)-(C-\kappa)
  =\int_\delta^\infty f(y)(K_\delta-\kappa K_0)'(y)\,dy
      -\kappa\int_0^\delta f(y)K_0'(y)\,dy .
\]
All endpoint terms cancel by $f(0)=0$, the decay of the difference kernel and the matching at $\delta$. The pole cancels in the difference, which equals $(a-\delta)\delta/[(a+y-2\delta)(a+y)]$. Both terms are nonpositive for nonnegative $f$.

Let $s=a^2$, $\nu^2=1-s$ and $u=y/\sqrt{y^2+\nu^2}$. Then
\[
 K_0=s+\frac{s(1-s)}{s-u^2},\qquad
 df=(1-\beta)P(u^2)\,du+
        \frac{\beta}{\nu}Q(u^2)\frac{du}{\sqrt{1-u^2}}.
\]
The two derivative integrals before multiplication by $K_0$ are one and zero, respectively, omitting their mixture weights. Under ordinary measure the principal value of $1/(s-u^2)$ is $\operatorname{atanh}(a)/a$. Under the stated arcsine probability it is zero, as follows by $u=\cos\varphi$ and then $v=\tan\varphi$. Consequently
\[
 J=(1-s)\big[1-s(P(s)\operatorname{atanh}(a)/a-D(P,s))\big],
 \qquad
 L=1+\frac{\pi s\sqrt{1-s}}{2}D^*(Q,s).
\]
There must be a plus sign. The principal-value transform of $Q(u^2)$ equals $-D^*(Q,s)$, and $J_0$ subtracts this term. For $F=1$ the answer is $L=1-\pi s\sqrt{1-s}$.

For the supplied coefficients write $g(u)=\sum d_n T_n(u)$, where $d_1=971913/10^6$ and $d_{8j-1}=d_{8j+1}=c_j/(2\cdot10^6)$. Then
\[
 Q(u^2)=\frac12\sum_n d_n
      [(n-1)T_{n-1}(u)-(n+1)T_{n+1}(u)] .
\]
The arcsine divided difference of $T_k(u)$ considered as a polynomial of $u^2$ for even $k$ is $U_{k-1}(a)/a$. Indeed, extend the integral to the symmetric arcsine law. Split $1/(a^2-u^2)$ into the two linear denominators and use evenness. For the resulting first divided difference, the Chebyshev recurrence and vanishing mean of $T_k$ for $k\ge1$ give the second-kind polynomial with initial values zero and one. It follows that
\[
 L=1-\frac{\pi a}2\sum_n d_n
             [n\sin\theta\cos(n\theta)+a\sin(n\theta)] .
\]
The term of order one in the sum is $2d_1 a\sin\theta$. The rest is bounded below by $-2\sin\theta\sum_{n>1}n d_n$ since $|\sin(n\theta)|\le n\sin\theta$. Here $\sum_{n>1} n d_n=391648/10^6$, while $d_1 a$ exceeds $7d_1/10$ throughout the sector. Thus $L\le1$.

If $J<-43/10000$ on the indicated intervals, $\alpha=1/2500$ and $\delta=1/4096$ suffice. Indeed $C<301/300$ by exact exponentiation and $\delta/a<10\delta/7$. Substitution in the preceding comparison gives $J_\delta<-0.0002148$. The script work/dynamics-resume/barrier_angular_audit.py at SHA-256 c243db4d8621d3919cb87e38cf600b6a61dd09cc15ed5d6c90fd47c2a12d76de checks 49 exact arcsine divided differences by monomial integration, 35 shifted-kernel identities, the exact constants and ten independent numerical principal values. The sampled values supplement the sign analysis and do not replace the uniform certificate.

## Exact check of the remaining angular inequality

I verified Stack+ packet bfd39deb926cb2bf57bad50f4a15c8d0f16ee1a0676e5d33c71a4f4feea82af0, work/crossed14/angular_barrier_check.py at SHA-256 5d7ada086ce8126c411bbe9194600974d7c59bdb1c8855af22742cd96e46e0fc, and ran the script. The polynomial recurrence is the one for $T_k(2s-1)$, with $k=4j$ for the angular harmonics. Its $r+wH$ with $H=\operatorname{atanh}(\sqrt s)/\sqrt s$ is $J+43/10000$ exactly. The $d$ array is $D^*(Q,s)$. The Bernstein conversion uses the correct common positive denominator, both midpoint children preserve orientation and scale, and the dyadic lower bound of $H$ follows by monotonicity and two positive logarithm series. The test of all controls with $w\le0$ thus suffices. The sector endpoints and final exponent arithmetic pass. Both regions passed in respectively four and 330 dyadic cells, with maximum depths 10 and 17.

I also wrote and ran a separate exact certificate in work/dynamics-resume/barrier_j_audit.py at SHA-256 edafec2a56fd9154b855a211f6d31b2a5cc7c92c0b7380229d493158e898bc0f. This uses principal-value recurrences in a different basis, a rational lower bound for the Stieltjes integral without logarithm evaluations, and centered Taylor coefficients on each subinterval. It independently proves $J<-43/10000$ on the same sectors with the same subdivision counts. Thus the earlier qualification about this inequality has been discharged.

For clarity, put $z=2s-1$ and
\[
 B_k=\operatorname{PV}\int_0^1\frac{T_{2k}(u)}{s-u^2}\,du.
\]
One has $B_0=H(s)$, $B_1=zH(s)-2$ and
$B_{k+1}=2zB_k-B_{k-1}+4/(4k^2-1)$ for $k\ge1$, by integrating the Chebyshev recurrence. Also $T'_n(u)=n[1+2\sum_{k=1}^{(n-1)/2}T_{2k}(u)]$ for odd $n$. These identities give the integral of $P$ without computing its monomial divided differences. The two polynomials multiplying one and $H$ are kept as integers with a common positive scale.

For the lower bound put $q=(1-\sqrt{1-s})/(1+\sqrt{1-s})$. The integral of the Poisson kernel for $\sqrt q$ over $-1\le u\le1$ with uniform probability is
\[
 H(s)=\frac{1+q}{1-q}
       \left(1-2\sum_{j\ge1}\frac{q^j}{4j^2-1}\right).
\]
The series follows by integrating the Chebyshev expansion, since $\sqrt s=2\sqrt q/(1+q)$. At a dyadic lower bound for $q$ use upward-rounded powers in each subtracted term. The subtracted tail after $N$ terms is at most $q^{N+1}/(2N+1)$ by telescoping. This is an exact lower bound because $s=4q/(1+q)^2$ increases on $[0,1]$ and $H$ increases there.

On a subinterval mapped from $[-1,1]$ the supremum of any real polynomial is bounded by its constant coefficient plus the sum of absolute values of all remaining coefficients. The two children substitute $(t\pm1)/2$ and multiply through by $2^{50}$. We first check the coefficient of $H$ is nonpositive everywhere on the cell, then use the lower bound at the left endpoint in the other polynomial test. Subdivision stops only on a numerical certificate or outside the required region. No finite mesh of test points is used.
