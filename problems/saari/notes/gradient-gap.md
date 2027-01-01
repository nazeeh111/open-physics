# A force bound and a forbidden interval above the minimum potential

**Question.** On a constant-inertia orbit the force has the correct average radial component for uniform rotation. How large must its remaining component be?

This note gives two proposed quantitative results for **every finite body count** in three dimensions. First, positive angular momentum deficit forces a strictly positive lower time average of the squared deviation from a central configuration. The same estimate detects a configuration far from any plane. Second, for at least four bodies an explicit interval just above the absolute minimum of the normalized potential contains **no** constant-inertia trajectory, even a rigid one. Neither assertion requires the proposed spatial four-body proof.

The estimate holds for arbitrarily unequal positive masses. Its constants depend on a lower bound for the mass fractions. For a fixed such bound the estimates are uniform in the initial data subject to the stated potential bound. The argument combines the three-dimensional angular momentum matrix, an osculating harmonic motion, positivity of the Fejér kernel, and convexity of inverse length as a function of squared length.

## 1. Normalization and statement

Take $N\ge2$ and work in the barycentric frame. Normalize total mass, scalar inertia and the gravitational constant to one. Explicitly use the total mass, the root mean square distance from the center, and the corresponding Newtonian time unit as the three units. Then the positive potential $u$ in these units is $U\sqrt I/(G M^{5/2})$ in the original units. Write $w_{ij}=m_i m_j$, $W=\sum_{i<j}w_{ij}$ and

$$
 \|x\|_m^2=\sum_i m_i |x_i|^2=1,\qquad
 U(x)=\sum_{i<j}w_{ij}/|x_i-x_j|=u.
$$

Here $x_i$ are the centered positions. Use the mass inner product for gradients. The virial and energy identities give $u>0$ constant and twice the kinetic energy equal to $u$. The real solution extends for all time by [compactness](continuation/recurrence.md). Put $\tau=\sqrt u\,t$, let a prime denote differentiation in $\tau$ and put $v=x'$. Thus $\|v\|_m=1$, $\langle x,v\rangle_m=0$ and

$$
 x''+x=g/u,\qquad g=\nabla U(x)+u x .
$$

By homogeneity $g$ is the gradient on the unit inertia sphere. It vanishes precisely at central configurations on that sphere. Set

$$
 d=1-\left|\sum_i m_i x_i\times v_i\right|^2,\qquad
 \eta(x)=\lambda_{\min}\left(\sum_i m_i x_i x_i^{\mathsf T}\right).
$$

The constant $d\in[0,1]$ is the angular momentum deficit divided by $I$ times twice the kinetic energy. The number $\eta$ is the least mass-weighted mean square distance from a plane through the origin. The [angular momentum argument](continuation/recurrence.md) gives $d=0$ exactly for relative equilibria along a constant-inertia orbit.

Choose $0<\mu\le\min_i m_i$ and $H\ge\max(1,u)$. Define

$$
 B=\sqrt{2/\mu},\quad \rho=\mu^2/H,\quad
 K=2\left\lceil\frac{16B^2}{\mu^4\rho^2}\right\rceil,\qquad
 F(s)=\frac{\rho}{BK}\left(\frac{s}{2B^2}\right)^K.
$$

**Force bound.** On every interval of length $\pi$ in $\tau$, starting at $\tau_0$,

$$
 \boxed{\displaystyle
 \int_{\tau_0}^{\tau_0+\pi}\frac{\|g\|_m}{u}\,d\tau
 \ \ge\ F\left(\max\{\eta(x(\tau_0)),\,2d/3\}\right).} \tag{1}
$$

Sum over disjoint windows of length $\pi$ and apply Cauchy–Schwarz on each. The nonnegative final incomplete window may be discarded. This gives

$
 \liminf_{T\to\infty}\frac1T\int_0^T\|g\|_m^2\,d\tau
     \ge\frac{u^2 F(2d/3)^2}{\pi^2}.
$

In particular every invariant probability on the compact closure of this orbit satisfies $\int\|g\|_m^2\,dP\ge u^2 F(2d/3)^2/\pi^2$ by Cauchy–Schwarz, integration of the time window and invariance. This strictly positive lower bound when $d>0$ concerns a nonnegative observable. It does not assert that the observable is a total derivative.

## 2. How an instantaneous deficit forces an eccentric harmonic motion

Take $\tau_0=0$. Form the three-row matrices $X,V$ with columns $\sqrt{m_i}x_i(0),\sqrt{m_i}v_i(0)$. Put $Z=X+iV$, $C=XX^{\mathsf T}+VV^{\mathsf T}$ and $\ell=\sum m_i x_i\times v_i$ at zero. A star denotes conjugate transpose. Use the ordinary complex Frobenius norm, but the transpose in $Z^{\mathsf T}Z$ has **no conjugation**. Then

$$
 ZZ^*=C+i[\ell]_\times,\qquad
 R^2:=\|Z^{\mathsf T}Z\|_F^2
 =\operatorname{tr}\big((ZZ^*)\overline{(ZZ^*)}\big)
 =\operatorname{tr}(C^2)-2|\ell|^2. \tag{2}
$$

Here $[\ell]_\times y=\ell\times y$. Use a third axis along $\ell$, arbitrary if it vanishes, and write $a=C_{33}$. Positivity of the upper two-by-two principal block of $ZZ^*$ gives $C_{11}C_{22}-C_{12}^2\ge|\ell|^2$. Thus $R^2\ge a^2$, and $R\ge a\ge\eta(x)$. Also $\operatorname{tr} C=2$, so

$$
 R^2\ge (2-a)^2/2-2|\ell|^2\ge 2d-2a\ge 2d-2R .
$$

Consequently $R\ge\sqrt{1+2d}-1\ge 2d/3$.

Consider the harmonic comparison $y(\tau)=x(0)\cos\tau+v(0)\sin\tau$. Its inertia is one. For each pair $e=ij$ the squared distance has one oscillatory term of frequency two and amplitude

$$
 A_e=\tfrac12\left| (x_i-x_j+i(v_i-v_j))\cdot(x_i-x_j+i(v_i-v_j))\right|
$$

at the initial instant, using the bilinear dot product. Some $A_e\ge R$. Indeed for $b=(\sqrt{m_i})$ the matrix $P=1-bb^{\mathsf T}$ is an orthogonal projection with $ZP=Z$. Let $S_{ij}$ denote the bilinear square inside the absolute value. Polarizing and applying $P$ on both sides gives

$$
 Z^{\mathsf T}Z=-\tfrac12 P\big(\sqrt{m_i m_j}\,S_{ij}\big)_{ij}P .
$$

Projection is contractive for the Frobenius norm and $\sum_{i,j}m_i m_j=1$, proving the assertion. This step has no rank or invertibility condition on the original configuration.

## 3. A positive Fourier test which prevents cancellation

Let $D$ denote the integral on the left in (1). Duhamel's formula gives $\|x-y\|_m\le D$ on the interval. For any list $w$ the norm of $w_i-w_j$ is at most $B\|w\|_m$ by Cauchy–Schwarz. The true lengths lie in $[\rho,B]$ by the potential and inertia. If $D\ge \rho/(2B)$ then (1) already holds, since its argument is at most one. Otherwise the harmonic lengths lie in $[\rho/2,B]$ and

$$
 |U(y(\tau))-u|\le 2WB D/\rho^2\le B D/\rho^2. \tag{3}
$$

Write $\theta=2\tau$ and express each positive squared harmonic length as
$c_e |1-\zeta_e e^{i\theta}|^2$, where $0<c_e\le B^2$ and $|\zeta_e|<1$. For a constant term $a_e>A_e$ take $c_e=(a_e+\sqrt{a_e^2-A_e^2})/2$ and choose the phase to match the oscillatory term. Then $2c_e|\zeta_e|=A_e$. By Section 2,

$$
 r_*=\max_e|\zeta_e|\ \ge\ \frac{\max(\eta(x(0)),2d/3)}{2B^2}.
$$

We may assume $r_*>0$. Write $f(\theta)=U(y(\theta/2))$ and let $\widehat f(k)$ be its Fourier coefficients in the convention $e^{ik\theta}$. For $k\ge0$ the contribution of an edge with $\zeta_e=r_e e^{i\phi_e}$ is

$$
 \frac{w_e}{\sqrt{c_e}}\,\zeta_e^k
 \int_0^1 t^k(1-r_e^2t)^{-1/2}\,d\nu(t),
 \qquad d\nu(t)=\frac{dt}{\pi\sqrt{t(1-t)}}. \tag{4}
$$

In this section $r_e$ is the modulus of the complex parameter. To prove (4), the binomial coefficients $b_j=\binom{2j}{j}/4^j$ are the moments of $\nu$, by the substitution $t=\sin^2 s$ and integration by parts. Multiply the two binomial expansions of $|1-\zeta_e e^{i\theta}|^{-1}$. The coefficient remaining after extracting $\zeta_e^k$ is $\sum_{j\ge0} b_j b_{j+k} r_e^{2j}$, giving (4). The series converge absolutely.

Choose an edge attaining $r_*$ and let $\phi_*$ be its phase. Form the real sum

$$
 S=\widehat f(0)+2\sum_{k=1}^K\left(1-\frac{k}{K+1}\right)
   \Re\!\left(e^{-ik\phi_*}\widehat f(k)r_*^{-k}\right).
$$

**Every edge contributes nonnegatively to this sum.** Indeed its integrand after (4) contains the factor

$$
 1+2\sum_{k=1}^K\left(1-\frac{k}{K+1}\right)z^k\cos(k\alpha),
 \qquad z=t r_e/r_*,\quad \alpha=\phi_e-\phi_* .
$$

At $z=1$ this is $|\sum_{j=0}^K e^{ij\alpha}|^2/(K+1)$, the Fejér kernel. For $0\le z<1$ it is harmonic in the disk variable $z e^{i\alpha}$ with those nonnegative boundary values. This is where scaling by the **largest** eccentricity parameter is essential.

For the chosen edge each cosine is one. For $1\le k\le K/2$ the coefficient $2(1-k/(K+1))$ is at least one and the integral is at least $b_k$. The bound $b_k\ge1/(2\sqrt k)$ follows by induction from $b_1=1/2$ and $b_{k+1}/b_k=(2k+1)/(2k+2)$. Thus

$$
 S\ge \frac{\mu^2}{B}\frac{\sqrt{K/2}}{2}\ge\frac{2}{\rho}.
$$

But $\widehat f(0)\le 2W/\rho\le1/\rho$ and (3) bounds every nonconstant coefficient by $BD/\rho^2$. The positive Fourier weights in $S$ sum to $K$ outside the constant term. Hence $1/\rho\le K r_*^{-K}BD/\rho^2$, proving (1).

## 4. A gap above the absolute minimum in space

For $N\ge4$ let $u_*$ be the minimum of $U$ among **all** centered configurations of inertia one in real three-space, at the prescribed masses. It exists since the sphere is compact and $U$ tends to infinity at collisions. It is unrelated to imposing a fixed plane or solving the central configuration equations in advance.

For this statement use $H=N$ in the constants of Section 1. Set

$$
 c=\frac{\mu^2}{25B^5},\qquad
 \eta_0=\frac{c\rho^5}{5000 B^2},\qquad
 L=\frac{256 B^2}{\rho^5}.
$$

**Forbidden interval.** Every constant-inertia orbit satisfies

$$
 \boxed{\displaystyle
 u-u_*\ \ge\ \min\left\{\frac{c\eta_0}{8},
               \frac{\mu^6 F(\eta_0)^2}{256 L}\right\}>0.} \tag{5}
$$

A trial configuration of $N$ equally spaced points at separation $1/N$ on a line has inertia at most one after centering. Dilating it to inertia one gives $u_*\le NW\le N/2$. The conclusion is immediate when $u>N$, so the choice of $H$ is valid in the rest of the proof.

### An upper bound on descent cost

Use the centered scalar label space with its mass inner product. Define the positive force matrix $A$ there by its quadratic form

$$
 \langle b,A b\rangle_m=\sum_{i<j}w_{ij}\frac{(b_i-b_j)^2}{|x_i-x_j|^3}.
$$

The same symbol acts on vector lists coordinatewise. Then $\nabla U=-Ax$, $\langle x,Ax\rangle_m=u$ and $\|A\|\le\rho^{-3}$ by the variance identity. Take any centered unit vector list $v$ in the mass norm. For $0\le t\le\rho/(4B)$ define
$a=\langle x,v\rangle_m$, $h_t=2at+t^2$ and $\tilde x=(x+tv)/\sqrt{1+h_t}$. In the uses below $a\ge0$. All new distances are at least $\rho/2$ because the numerator distances are at least $3\rho/4$ and $\sqrt{1+h_t}\le1+t\le 5/4$.

For a pair write $X_e=x_i-x_j$, $V_e=v_i-v_j$, $s_e=|X_e|^2$ and $\Delta_e=|\tilde x_i-\tilde x_j|^2-s_e$. Then

$$
 (1+h_t)\Delta_e=2t X_e\cdot V_e+t^2 |V_e|^2-h_t s_e .
$$

Taylor's formula for $s^{-1/2}$ bounds the quadratic remainder by $12\rho^{-5}\Delta_e^2$. Therefore

$$
 U(\tilde x)-u\le
 -\frac{2t\langle Ax,v\rangle_m+t^2\langle v,Av\rangle_m-h_t u}{2(1+h_t)}
 +12\rho^{-5}\sum_e w_e\Delta_e^2 . \tag{6}
$$

For $g\ne0$ take $v=-g/\|g\|_m$. Then $a=0$ and $\langle Ax,v\rangle_m=\|g\|_m$. By the pair variance formula $\sum w_e |X_e|^2=\sum w_e |V_e|^2=1$ and each pair norm is at most $B$. Squaring the three terms with factor three yields

$$
 \sum w_e\Delta_e^2\le3B^2(4t^2+2t^4)\le18B^2 t^2 .
$$

Since $u\le W/\rho$, inequality (6) implies $U(\tilde x)-u\le-t\|g\|_m/2+Lt^2$. Take $t=\|g\|_m/(4L)$, allowed because $g$ is the tangential projection of $-Ax$ and has norm at most $\rho^{-3}$. We obtain at each configuration

$$
                   \|g\|_m^2\le16L(u-u_*). \tag{7}
$$

This includes $g=0$ immediately.

### Close to a plane there is a descending normal direction

Suppose $\eta(x)\le\eta_0$. The mean squared distance with weights $w_e/W$ is $s_*=1/W\ge2$. Some edge satisfies $|s_e-s_*|\ge s_*/5$. Otherwise project any four points to the plane orthogonal to a unit eigenvector $e$ for $\eta(x)$. The four projected points have an affine dependence. Scale its real coefficients $d_i$ to sum zero with absolute sum two. Then $\sum d_i^2\ge1$ and

$$
 \left|\sum d_i x_i\right|^2
 =-\sum_{i<j}d_i d_j s_{ij}
 \ge (4/5)s_*-(6/5)s_*/2=s_*/5 .
$$

But the sum vector is normal to the plane and its squared norm is at most $4\eta(x)/\mu$ by $|e\cdot x_i|^2\le\eta(x)/m_i$. This contradicts $\eta_0<\mu/20$.

Every squared distance and its mean are at most $B^2$. The second derivative of $s^{-1/2}$ on this range is at least $3/(4B^5)$. Strong convexity about $s_*$ and the one exceptional edge give

$$
 u-W^{3/2}\ge\frac{3}{8B^5}\sum_e w_e(s_e-s_*)^2\ge c. \tag{8}
$$

Let $\beta$ be the largest eigenvalue of $A$. We have $\beta\ge u+2(u-W^{3/2})$. Indeed take an equidistant configuration of squared distances $s_*$ in an auxiliary space of dimension $N-1$ and center it with the same masses. It has inertia one. Its force quadratic form using the **original** coefficients $1/|X_e|^3$ is at most $\beta$, by applying the scalar eigenvalue bound to each coordinate. The supporting tangent inequality for $s^{-1/2}$ at the original squared lengths thus gives $W^{3/2}\ge u-(\beta-u)/2$. This comparison uses a regular simplex only to estimate a scalar eigenvalue.

For a unit centered $\beta$-eigenvector $b$ choose $v_i=b_i e$ with sign making $a\ge0$. We have $a^2\le\eta(x)$, $\langle Ax,v\rangle_m=\beta a$ and $\langle v,Av\rangle_m=\beta$. Moreover

$$
 \sum w_{ij}(X_{ij}\cdot V_{ij})^2
 \le B^2\sum w_{ij}\big(e\cdot(x_i-x_j)\big)^2=B^2\eta(x).
$$

Using $h_t^2\le8\eta(x)t^2+2t^4$, the squared error sum in (6) is at most $36B^2\eta(x)t^2+9B^2 t^4$. Choose $t=\sqrt{\eta_0}\le\rho/(4B)$. The linear term in (6) is $-(\beta-u)h_t/(2(1+h_t))\le-ct^2/4$ since $\beta-u\ge2c$, $h_t\ge t^2$ and $1+h_t\le4$. The remainder is at most $540B^2\rho^{-5}\eta_0 t^2\le ct^2/8$. This proves $u-u_*\ge c\eta_0/8$.

### Finishing the estimate

If no configuration of the orbit has $\eta(x)\le\eta_0$, combine (1) and (7). They give
$F(\eta_0)\le 4\pi\sqrt{L(u-u_*)}/u$. Finally $u\ge W^{3/2}\ge\mu^3$ and $\pi<4$. This yields the second expression in (5).

## Interpretation and limits

The angular momentum deficit and the smallest spatial variance are different reasons why a harmonic approximation must distort some length. Positivity of the gravitational potential then forces a detectable variation at a harmonic, even if lower frequencies cancel among many edges. An exact constant-inertia trajectory must pay for that variation through a departure from central force balance. Near a minimum the available force is too small, while a configuration concentrated near a plane admits a direction that lowers the energy function $U$.

The explicit bound can be extremely small. A counterexample at a larger potential with an appreciable tangential force is compatible with both inequalities. They do not force $d=0$. For examples checking the identities and signs, see [the calculation script](check_gradient.py).
