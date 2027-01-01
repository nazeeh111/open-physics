# Four tight groups cannot keep their centers nearly equidistant

The oscillator test extends from four particles to **any finite number of Newtonian bodies**. There is no inertia assumption. The key is quantitative. The original contradiction has a margin large enough to absorb the difference between the force on a group and the force on a point placed at its center of mass.

## Statement in physical units

Let $G>0$ and let all masses be positive with sum $M$. Partition the bodies into four nonempty groups, held fixed in time. Write $X_a$ for the center of mass of group $a$. Choose a length $L>0$ and put

$$
 h=1237/1000,\qquad \omega^2=(1+h^{-2})/(1+h),\qquad
 T=\frac{\pi}{\omega}\sqrt{\frac{L^3}{GM}}.
$$

**Theorem.** On a collision-free closed interval of length $T$, suppose each member of every group stays within $L/700$ of its own group center. Then at some instant two group centers have distance strictly less than $L$ or strictly greater than $hL$.

The proof allows arbitrary positive mass ratios, accelerations inside each group, and changes of internal shape. It places no restriction on how small an internal separation may be, beyond the collision-free hypothesis. In particular one or more groups may be singletons. This is a finite-time obstruction, with no assertion about configurations outside the given range.

The [Lean theorem](../../lean/Saari/Clusters.lean) uses $G=M=L=1$. To obtain these units divide all positions by $L$ and all masses by $M$ and measure time in units of $\sqrt{L^3/(GM)}$. The rescaled equation then has the stated normalized form. Below time is physical time in these normalized units unless explicitly rescaled.

## 1. The original shell test tolerates an acceleration error

Give four point locations $x_i$ positive masses $M_i$ summing to one. Write $a_i$ for the Newtonian accelerations computed from these four points. Suppose that at every instant their actual accelerations are

$$
 x_i''=a_i+b+e_i,\qquad |e_i|\le 10^{-4}.
$$

The vector $b$ can depend on time. Use a real coefficient list $c$ with $\sum c_i=0$ and $\sum |c_i|=2$ and write $Yc=\sum c_i x_i$. The common acceleration cancels. Let $D=h^2$, $T_c=\sum c_i^2$, $E=(h^3-1)/(1+h^2)$ and $q=1-1/(2D)$. As in the [single-interval estimate](../../checks/shell/shell128.md), whenever all six distances are in $[1,h]$,

$$
 |Yc|^2\ge B^2=1-D+DT_c/2.
$$

In dimensionless time $\tau=\omega t$, the unperturbed oscillator residual is $\sum_j M_j g_j$ with

$$
 g_j=\sum_{i\ne j}c_i(1-\omega^{-2}/|x_i-x_j|^3)(x_i-x_j).
$$

Each modified ray has norm at most $E$. The cosine rule gives

$$
 |g_j|^2\le E^2\left[(1-q)(T_c-|c_j|^2)+q(2-|c_j|)^2\right]
               < B^2-3/5000 .
$$

For the strict inequality one can use $T_c\ge1$ and the following dichotomy at $a=|c_j|$. Either $a\ge1$ or $T_c\ge a^2+(1-a)^2+1/2$. This follows by splitting the other three entries according to sign. Substituting the bounds leaves rational quadratic inequalities. The [Lean proof](../../lean/Saari/Geometry.lean) completes the square about $396071/1000000$ in the second case.

The extra residual $R=\omega^{-2}\sum c_i e_i$ has norm at most $2\omega^{-2}/10000<3/10000$. Since $|g_j|\le2E<3/4$,

$$
 |g_j+R|^2-|g_j|^2
 \le 2(3/4)(3/10000)+(3/10000)^2 < 3/5000.
$$

Thus $|g_j+R|<B$ at every time. Averaging by the source masses gives the same strict bound for the full residual. At the midpoint of the interval the three-dimensional map $Y$ is invertible by $B^2>0$. Take a real eigenvector of $Y^{-1}dY/d\tau$. The unforced oscillator vanishes at a signed time at most $\pi/2$ away. At that time Duhamel’s formula bounds the norm of $Yc$ strictly below $B$ since the integral of the absolute sine kernel is at most one. This contradicts the lower bound. See [the forced oscillator proof](../../lean/Saari/Shell.lean).

## 2. A direct quadratic estimate for a single force

Define $f(x)=x/|x|^3$. For $|y|\ge1$ and $d=|x-y|\le1/350$ we claim

$$
 \left| f(x)-f(y)-L_y(x-y)\right|\le12d^2,\qquad
 L_y(u)=\frac{u}{|y|^3}-\frac{3(y\cdot u)y}{|y|^5}.
$$

Here is an algebraic verification using only real inner products. Write $r=|x|$, $R=|y|$ and $k=y\cdot(x-y)$. The vector on the left before taking norms is

$$
 (r^{-3}-R^{-3})(x-y)+(r^{-3}-R^{-3}+3k/R^5)y.
$$

Since $r\ge99/100$ and $R\ge1$, each of $A=R^{-4}$, $B=1/(rR^3)$, $C=1/(r^2R^2)$ and $D=1/(r^3R)$ is positive and at most $11/10$. The first scalar coefficient is $(R-r)(B+C+D)$ and hence at most $(33/10)d$ in absolute value. For the second, $2k=r^2-R^2-d^2$ gives the exact identity

$$
 R(r^{-3}-R^{-3}+3k/R^5)=
 \frac{(r-R)^2}{2}(3A+6B+4C+2D)-\frac{3d^2}{2}A.
$$

The absolute difference of two nonnegative numbers is bounded by their maximum, here at most $(33/4)d^2$. Since $33/10+33/4<12$, the claim follows. The [formal estimate](../../lean/Saari/ForceTaylor.lean) uses the same identity.

## 3. Why arbitrarily large internal forces cause no difficulty

Let $w_{ai}$ be $m_i/M_a$ on group $a$ and zero elsewhere. Each row sums to one and $m_i=\sum_a M_a w_{ai}$. The acceleration of $X_a=\sum_i w_{ai}q_i$ is

$$
 X_a''=\sum_b M_b\sum_{i,j} w_{ai}w_{bj} f(q_j-q_i),
$$

with zero contribution on the diagonal. When $a=b$ the full double sum is exactly zero by antisymmetry, before any estimates. For $a\ne b$ set $y=X_b-X_a$ and $x=q_j-q_i$ at each pair with positive weight. Then $|x-y|\le2/700$. While the centers are in the shell the preceding estimate applies. The weighted average of $x-y$ vanishes, so the linear term cancels. The difference between the averaged force and $f(y)$ is bounded by

$$
              12(2/700)^2 < 10^{-4}.
$$

The same error bound holds after summation in $b$ because the group masses sum to one. Section 1 gives the required escape.

## Scope of verification

[Acceptance.lean](../../lean/Acceptance.lean) gives the Cartesian statement. The proof checks the force estimate, finite weighted sums, cancellation of the internal interactions, differentiation of the centers and the perturbed oscillator argument. The displayed rescaling for physical units is a separate elementary substitution. The [larger shell of width 1.28](../../checks/shell/shell128.md) uses a different time estimate and is asserted there for four point particles only.
