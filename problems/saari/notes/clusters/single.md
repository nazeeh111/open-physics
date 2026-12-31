# One isolated tight pair for any finite number of masses

Fix $N\ge3$, $G=M=I=1$, masses in a compact subset of the positive simplex and $d>0$. If every distance except one is at least $d$ at some instant of a constant-inertia motion, the exceptional distance is bounded away from zero by a constant depending on these choices. The bound requires no prescribed symmetry, angular momentum or rank. This is the first step in [the four-body compactness argument](compactness.md). A version in print appears on pages 11–13 of the paper.

## Slow variables on a common interval

Suppose $r=|x|=|q_1-q_2|$ tends to zero at time zero along such solutions. Pass to convergent masses and put $B=m_1+m_2$, $w=m_1 m_2$, $\mu=w/B$. Let $Y$ consist of the binary center $Q$ and the other positions with weights $B,m_3,\ldots,m_N$. Then
$$
 I=I_Y+\mu r^2,\qquad U=w/r+W(Y,x).
$$
The potential $W$ contains the remaining interactions. Each orbit continues globally as explained in [the phase-space argument](../continuation/recurrence.md). Until the remaining distances reach $d/2$, the outer positions and accelerations are bounded independently of the member, as are $W$ and its spatial derivatives. In particular $r$ is uniformly asymptotic to $w/U$ and $I_Y$ tends uniformly to one.

The initial speeds of $Y$ are bounded. Otherwise divide the time unit by their combined Euclidean norm $V$, tending to infinity. In the variable $s=Vt$ the initial speed is one and the accelerations are $O(1/V^2)$ before the above exit. A common short interval about zero stays before exit, since each outer position changes by at most $|s|+O(s^2/V^2)$ and each binary position differs from $Q$ by a quantity tending to zero. The limiting nonconstant straight line cannot lie on the positive definite ellipsoid $I_Y=1$. Bounded initial speed and the same exit argument now give a common original-time interval. Pass to a subsequence with $Y$ converging in position and velocity to the outer Newtonian orbit of inertia one, since the outer equations converge uniformly to those at $x=0$.

## The fast frame

Fix any interior time $t_0$ and put $\epsilon=r(t_0)$, $\delta=\sqrt\epsilon$. The velocity bound gives $|\dot x|=O(\epsilon^{-1/2})$. In the equation
$$
 \ddot x=-Bx/r^3+\mu^{-1}\nabla_x W,
$$
the last gradient is $O(\epsilon)$ by cancellation of the dipole. Thus $\dot W=O(1)$ and $\ddot W=O(1/\epsilon)$. Differentiate the potential identity twice to get $\dot r=O(\epsilon^2)$ and $\ddot r=O(\epsilon)$. The radial acceleration gives $|\dot x_\perp|^2=B/r+O(\epsilon^2)$. The normal of the binary is well defined. Indeed $|x\times\dot x|\sim\sqrt{B\epsilon}$ and its vector derivative is $O(\epsilon^2)$. The limiting normal is therefore independent of the slow instant, after a subsequence.

Take the frame at $t_0$ along $x$, its transverse velocity and the normal. Hold it fixed in inertial space. Put $Jv=e_3\times v$, $R_\tau=\exp(\tau J)$, $\tau=\sqrt B(t-t_0)/\delta^3$, $x=\delta^2 R_\tau z$. For homogeneous Taylor terms $P_k(Y,u)$ of $W(Y,u)/w$ in $u$, we have $P_1=0$ and
$$
 z''+2Jz'+J^2 z=-z/|z|^3+\sum_{k\ge2}\delta^{2k+2}\nabla_z[P_k(Y,R_\tau z)],
 \qquad Y''=\delta^6\mathcal F(Y,\delta^2 R_\tau z)/B .
$$
The primes differentiate in fast time and $\mathcal F$ is the exterior acceleration. The constant to test is
$$
 D=|z|^{-1}+\delta^2P_0(Y)+\sum_{k\ge2}\delta^{2k+2}P_k(Y,R_\tau z)=\epsilon U/w .
$$
Initially $z=e_1$, $z'=\delta^5a e_1+\delta^6 b e_2$ and $Y'=\delta^3c$ with bounded $a,b,c$. Regard $\delta$ as a dummy variable with all other initial parameters frozen, for each member separately. Constancy is needed only at the actual value of $\delta$. Analytic dependence of a regular initial value problem near compact limiting data gives uniform finite Taylor expansions on a fixed short fast interval.

## Isolating the top harmonics

At each order the coefficients are finite sums of polynomials times $\exp(i\ell\tau)$ with integer $\ell$. Bandwidth means the largest $|\ell|$. For $z$ the first correction is at order at least 5, with bandwidth at most $j/2-1$ at order $j$. The first possible $Y$ corrections are at order three with bandwidth zero, and at orders $j\ge6$ with bandwidth at most $j/2-3$. Polynomial degrees at each order are bounded independently of the frozen parameters.

Indeed an exterior acceleration term of degree $k$ in $x$ costs $2k+6$ powers of $\delta$ for at most $k$ frequencies in absolute value. Integration introduces no frequency. For $z$ the linearized equations about $e_1$ are
$$
 X''-2L'-3X=F_1,\qquad L''+2X'=F_2,\qquad Z''+Z=F_3 .
$$
They preserve exponential polynomials, adding at most frequencies zero and one in absolute value and increasing polynomial degrees by bounded amounts even in resonance. Internal nonlinear terms contain at least two corrections, so have bandwidth at most $j/2-2$. The degree $k$ perturbing term, including its gradient in $z$, carries bandwidth at most $k$ at order $2k+2$. Any positive-order substitution costs strictly more powers than twice its added bandwidth. This proves the bounds inductively and applies also to the expression for $D$.

Let $p_k$ denote the coefficient of $\exp(ik\tau)$ in $P_k(Y(0),R_\tau e_1)$ for $k\ge2$. At order $2k+2$ the unique source of this frequency in the first two equations comes from this degree-$k$ term. Homogeneity and tangential differentiation give the two coefficients $k p_k$ and $ik p_k$. Thus $L'+2X$ has coefficient $p_k$, and $X$ has coefficient $(k+2)p_k/(1-k^2)$. Consequently the coefficient in $D$ is
$$
                 \left(1+\frac{k+2}{k^2-1}\right)p_k .
$$
There is no factor of $\tau$ at this nonresonant frequency. On the short interval all exponential polynomials through this order lie in a fixed finite-dimensional space. Its basis functions $\tau^j\exp(i\ell\tau)$ are linearly independent, for instance by constant-coefficient differential operators. The coordinate selecting this coefficient extends to a bounded linear functional on continuous functions by a fixed invertible matrix of point evaluations. Applying it to the exact constant $D$ annihilates the lower orders. Dividing out $\delta^{2k+2}$ gives $p_k=O(\delta)$, without requiring our sequence to depend smoothly on $\delta$.

## A finite moment problem

At the chosen instant take a further subsequence with convergent transverse frame. Write $R_j=q_j-Q$ in this frame. For the expansion of $1/|R_j-\lambda u|$ the top frequency comes only from the pure $k$th power of the linear term in $-2\lambda R_j\cdot u/|R_j|^2$, since $|R_\tau e_1|=1$. For even $k$ the two binary weights add with common multiplier
$$
 w^{-1}\big[m_1(m_2/B)^k+m_2(m_1/B)^k\big]\binom{2k}{k}4^{-k}>0.
$$
Hence the limiting displacements obey
$$
 \sum_{j=3}^N \frac{m_j}{|R_j|}
    \left(\frac{R_{j,1}-iR_{j,2}}{|R_j|^2}\right)^{2l}=0,
        \qquad 1\le l\le N-2 .
$$
Group equal nonzero squared bases. The first as many equations as there are groups give a Vandermonde matrix times a nonsingular diagonal matrix, forcing every positive grouped weight to vanish. Thus all exterior displacements are axial. This conclusion depends only on the limiting normal, so holds at every interior instant. The limiting outer motion of positive inertia is on a fixed line through the barycenter. Its potential would be constant by the virial identity. On that line the second derivative of the potential is the sum of a nonnegative velocity Hessian term and the positive squared mass norm of acceleration. The acceleration cannot vanish since its mass pairing with position is minus the potential. This contradiction proves the assertion.
