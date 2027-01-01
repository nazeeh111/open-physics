# Local rigidity near a collinear relative equilibrium

**Theorem proposed for review.** Fix the number $N\ge2$ of positive masses in three dimensions. Outside a proper real algebraic subset of the mass parameters, every collinear relative equilibrium has a neighborhood in phase space in which every initial state generating an orbit with constant scalar inertia about the center of mass on an interval of positive duration is itself a relative equilibrium. The neighborhood can include variations of the masses. Only the reference motion is assumed collinear. There is no requirement that the new orbit stay in the neighborhood.

In fact a single explicit spectral test at the collinear configuration suffices. The exceptional algebraic set is a limitation of this test. The proof does not infer anything at a bad spectrum by continuity. The [exact calculation](check_collinear.py) illustrates the test on specific mass vectors.

## 1. The spectral test

Fix a labeling in increasing order on a line. Use the gravitational constant and angular velocity as units so both are one. Up to an orientation the reference configuration has coordinates $(X_i,0,0)$ in the rotating frame. Its ordered scalar list $X$ minimizes
$$
 \frac12\sum_i m_i X_i^2+\sum_{i<j}\frac{m_i m_j}{X_j-X_i}
        \qquad(X_1<\cdots<X_N).
$$
Indeed the function diverges at the boundary and at infinity, and its Hessian dominates the mass metric. The unique critical point therefore exists and depends analytically on all the masses by invertibility of its Hessian. Its equations give centering and $A X=X$ for the self-adjoint operator
$$
                (A u)_i=\sum_{k\ne i}m_k
              \frac{u_i-u_k}{|X_i-X_k|^3} .
$$
The scalar product uses weights $m_i$. The zero eigenvalue corresponds to translation. All other eigenvalues apart from the one carried by $X$ are strictly greater than one.

Here is a short proof of that last assertion. Transfer $A$ modulo translations to consecutive differences $u_{i+1}-u_i$. In the resulting matrix $B$, every off-diagonal entry is negative. For column $j<i$ its entry in row $i$ is
$$
        \sum_{k\le j}m_k\big(|X_{i+1}-X_k|^{-3}
                    -|X_i-X_k|^{-3}\big)<0 ,
$$
and for $j>i$ it is the sum over $k>j$ with the two terms reversed. The positive gap vector $g_i=X_{i+1}-X_i$ has $Bg=g$. Given any real eigenvector $w$ independent of $g$, choose its sign and scale so that $\max_i w_i/g_i=1$. At an index achieving the maximum, $(Bw)_i>(Bg)_i=w_i$. This proves the assertion, including simplicity of one, since the original operator is self-adjoint.

For each of the remaining $N-2$ eigenvalues define
$$
   P(\lambda)=\frac{2-\lambda+\sqrt{9\lambda^2-8\lambda}}{2}.
$$
The test requires the following $2(N-2)$ numbers to be **pairwise distinct**, counting multiplicities:
$$
          \lambda,\quad P(\lambda)\qquad(\lambda>1).           \tag{1}
$$
No exclusion of integer or rational multiples is imposed. One convenient sufficient condition is that consecutive eigenvalues greater than one be separated by more than $1/3$. Indeed $0<P(\lambda)-\lambda<1/3$ for every $\lambda>1$. The lower inequality follows by comparing $9\lambda^2-8\lambda$ with $(3\lambda-2)^2$, and the upper by comparing it with $(3\lambda-4/3)^2$.

## 2. A limit of moving shapes

Suppose a sequence of nonrigid, constant-inertia states, possibly with varying positive masses, converges to this relative equilibrium. Work in centered inertial frames. Let $I$ be the constant scalar inertia and $L$ the angular momentum about the center of mass. By rotation and a change of units converging to the identity we can set $L/I=e_3$ on every orbit with $G=1$. For instance, if $r$ is the centered inertial position after aligning the axis and $\omega=|L|/I$, take $x(t)=\omega^{2/3}\exp(-Jt)r(t/\omega)$, where $J$ generates positive horizontal rotation. In the frame rotating with speed one write $x_i$ for the positions, $z_i$ for their heights and $J(x,y,z)=(-y,x,0)$. Define
$$
 \sigma^2=\sum_i m_i\big(|x_i'|^2+z_i^2\big)
          =2T-|L|^2/I>0 ,
$$
where $T$ is the inertial kinetic energy. It is constant along each orbit because $I''=4T-2U$ and the energy $T-U$ is conserved, so $U=2T$ and $T$ is constant. The expression tends to zero along the sequence. Its vanishing would give stationarity directly. The motions are complete by the real collision and compactness argument, with the constant identities extending by analyticity.

Put $V_i=x_i'/\sigma$, $Z_i=z_i/\sigma$. Thus $\|V\|_m^2+\|Z\|_m^2=1$ and $Z'=V_z$. On compact time intervals the unscaled motion tends to the fixed rotating configuration, by continuous dependence (or the speed bound). The mass fractions stay bounded below. Differentiating the rotating equations gives
$$
              V''+2J V'=H(t)V,
$$
where $H(t)$ is the derivative of the static force field, including the centrifugal term. It tends to the constant linearization at $X$. Both $V$ and its first derivative are uniformly bounded on every compact interval. For the latter, $Y=e^{Jt}V$ satisfies $Y''=e^{Jt}(H(t)+J^2)V$. A unit-time difference on a slightly larger interval bounds $Y'$.

Pass to a subsequence on successive compact intervals to get a global limit. Write $U,W$ for the two horizontal components of $V$ in this limit. The vertical variable $Z$ satisfies the original vertical equation after division by $\sigma$. We obtain
$$
 \begin{aligned}
 U''-2W'&=(1+2A)U,\qquad W''+2U'=(1-A)W,\qquad Z''=-A Z,\\
 \|U\|_m^2+\|W\|_m^2+\|Z'\|_m^2+\|Z\|_m^2&=1 .
 \end{aligned}                                                     \tag{2}
$$

All these lists are centered and perpendicular to $X$ in the limiting mass metric. Centering follows before taking limits. For $U$, divide the derivative of inertia by $2\sigma$. For $W$ use $\sum m_i\langle Jx_i,V_i\rangle=\sigma\sum m_i Z_i^2$, from $L_z=I$. The horizontal angular momentum is zero. Dividing its two components by $\sigma$ and passing to the limit gives $-\sum m_i X_i Z_i=0$ and $-\sum m_i X_i Z_i'=0$. The second equality also follows from the first by differentiation.

## 3. The quadratic identity on each mode

Under (1), choose mass-orthonormal eigenvectors in the remaining space. In an eigenline of eigenvalue $\lambda>1$ the horizontal characteristic polynomial in the growth exponent $s$ is
$$
         (s^2-1-2\lambda)(s^2-1+\lambda)+4s^2
           =s^4+(2-\lambda)s^2+(1+2\lambda)(1-\lambda).
$$
It has one real pair and one imaginary pair $\pm i\sqrt{P(\lambda)}$. Boundedness for both directions of time kills the real pair. The remaining two components take the form
$$
 U_\lambda=a\cos(\omega t+\phi),\quad
 W_\lambda=-a\gamma\sin(\omega t+\phi),\quad
 \omega=\sqrt{P(\lambda)},\quad \gamma=\frac{\omega^2+1+2\lambda}{2\omega}>1 .
$$
Thus $U_\lambda^2+W_\lambda^2$ has a nonzero Fourier coefficient at $2\omega$ unless $a=0$. Similarly $Z_\lambda=b\cos(\sqrt\lambda\,t+\psi)$ gives a nonzero coefficient in $(Z_\lambda')^2+Z_\lambda^2$ at $2\sqrt\lambda$ unless $b=0$.

Orthogonality eliminates all mixed products in (2). Condition (1) makes the remaining nonconstant frequencies distinct. Independence of exponentials forces every amplitude to vanish. This contradicts the unit norm in (2), proving the local assertion.

## 4. Why the exceptional mass set is algebraically small for every body count

We first construct good masses in every ordering chamber. Use units $G=1$ and angular speed one, allowing total mass to vary. For a configuration on $n$ ordered labels define
$$
 D_n=\sum_{i<n} m_i/(X_n-X_i)^3.
$$
Add a new mass $\varepsilon$ to the right of all the others. At $\varepsilon=0$ the new point $Y$ is the unique solution of
$$
        Y=\sum_{i=1}^n m_i/(Y-X_i)^2,\qquad Y>X_n .
$$
The old equations are unchanged. The new scalar equilibrium equation has strictly positive derivative on moving its terms to the left. The old Jacobian is invertible by strict convexity in the mass metric. Hence the ordered configuration depends analytically on $\varepsilon$ near zero, including this endpoint. At zero the augmented force matrix is block lower triangular, with diagonal blocks $A$ and
$$
                      L_n=\sum_{i=1}^n m_i/(Y-X_i)^3 .
$$
Its eigenvalues therefore converge to the old ones and $L_n$. Also $D_{n+1}\to L_n$.

To compute the limit of $L_n$ as the previous end mass $m_n$ tends to zero with the first $n-1$ fixed, define
$$
     f(s)=s-\sum_{i<n}m_i/(s-X_i)^2\qquad(s>X_{n-1}).
$$
For $n=2$ this also applies with the one-body position tending to zero. We have $f(X_n)=0$ and $f(Y)=m_n/(Y-X_n)^2$ for the same list of $X_i$. The coefficients of $f$ use the actual positions including the small mass. Since $f'\ge1$, $0<Y-X_n\le m_n^{1/3}$. By the mean-value theorem
$$
  \frac{m_n}{(Y-X_n)^3}=f'(\xi)\ \longrightarrow\
                 1+2\lim D_n,\qquad X_n<\xi<Y.
$$
The first $n-1$ positions remain separated from $X_n$ in this limit, by the preceding zero-mass construction. Hence $L_n\to1+3\lim D_n$.

Take $m_1=1$ and successively smaller masses to the right in the sense of iterated limits (last mass tends to zero first). For two bodies $D_2=m_1/(m_1+m_2)\to1$ and the nonzero eigenvalue is one. It follows inductively that the limiting nonzero spectrum on $N$ bodies consists of
$$
                     s_1=1,\qquad s_{j+1}=1+3s_j,\quad 1\le j<N-1 .
$$
In detail $D_n$ tends in these iterated limits to $s_{n-1}$, and the extra eigenvalue for $n+1$ has limit $1+3s_{n-1}$. These limits give genuine positive choices with arbitrarily small errors by choosing the small masses in order, one after another. All inequalities in the sufficient gap test then hold.

Let $\lambda_1,\ldots,\lambda_{N-2}$ denote the eigenvalues above one, counted with multiplicity. The product
$$
 \mathcal R=\prod_{i<j}(\lambda_i-\lambda_j)^2
   \prod_{i,j}\Big[\lambda_i^2+(\lambda_j-2)\lambda_i
                                  +(1+2\lambda_j)(1-\lambda_j)\Big]
$$
is symmetric and thus polynomial in the coefficients of the characteristic polynomial after discarding the factors $s(s-1)$. Its nonvanishing implies (1). Indeed $\lambda=P(\mu)$ is detected by the second factor, and $P$ is strictly increasing on $(1,\infty)$ by differentiation. The other root of the quadratic in $\lambda$ is negative, so the example with separated gaps gives $\mathcal R\ne0$.

For fixed ordering, the graph of the critical point $X$ is semialgebraic by its rational equations, the order inequalities and uniqueness. It is analytic throughout the connected positive mass orthant. Thus $\mathcal R$ is an analytic semialgebraic function, nonzero somewhere. Its zero set has empty interior by real analyticity and is semialgebraic by projection. A semialgebraic set with empty interior is contained in a proper algebraic set. Indeed write a Boolean description using finitely many nonzero polynomials. At any point where none vanishes the sign conditions are locally constant. The union of their zero sets is the zero set of their product. Taking the product over the finitely many orderings proves the claim for every collinear relative equilibrium of the same mass vector.

## 5. Reproducing the spectral test at specified masses

The [checker](check_collinear.py) takes positive rational masses in order. Its optional search for the reference positions uses decimal arithmetic. The ensuing bounds use exact rational numbers. At a trial increasing list $Y$ let $e$ be the mass norm of the residual $Y-A(Y)Y$. Strong convexity of the minimized function gives $\|X-Y\|_m\le e$ by integrating its Hessian along the segment. The certificate bounds each position error by $e/\sqrt{\min m_i}$. This bounds the force quadratic form error by the weighted variance identity. If every edge weight $|Y_i-Y_j|^{-3}$ differs from the corresponding exact value by at most $c$, then $\|A(X)-A(Y)\|_m\le M c$ with $M=\sum m_i$.

The checker rounds the reference edge weights down to a grid with spacing $10^{-30}$ before computing any determinants. It bounds the discrepancy of each grid weight from the true one using both endpoints of the permitted distance interval and checks that the operator error, including rounding, is less than $10^{-12}$. Denote the resulting mass-self-adjoint matrix by $A_0$. The determinant signs at the rational endpoints suggested by a floating-point Jacobi iteration isolate the eigenvalues of $A_0$ in disjoint intervals. Each sign change gives at least one real eigenvalue, and the number of intervals equals the full matrix size. Widening by the operator error gives intervals for the true eigenvalues by the variational characterization of eigenvalues. The verifier checks the sufficient spacing criterion with these bounds. These examples are independent of the construction of a good spectrum for arbitrary $N$.

## What remains

The criterion excludes all nonrigid initial states sufficiently close to the circular motion of a collinear system at a good mass vector. A trajectory far from every relative equilibrium, or a failure of the spectral test, is not resolved by this argument.
