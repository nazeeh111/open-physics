# Long contact at zero angular momentum

The [Legendre construction](jet-families.md) can be made to satisfy three more equations. In this note $L$ is the **physical angular momentum vector about the center of mass**.

**Theorem proposed for review.** For each $N\ge3$ and each sign $\sigma\in\{-1,1\}$ there is a nonempty open set of strictly positive mass vectors with the following property. For every mass vector in that set there are collision-free initial data such that

$$
 L=0,\quad I^{(j)}(0)=0\ (1\le j\le 4N-7),\qquad
 \sigma I^{(4N-6)}(0)>0 .
$$

At these data the map taking the initial positions and velocities to the three components of $L$ and the first $4N-7$ derivatives has row rank $4N-4$ **at fixed masses**. For $N\ge4$ the initial positions span space affinely. The open set may depend on $N$ and on the sign.

There is a further choice for each prescribed $\eta>0$. On a collision-free interval from zero to a positive time, one pair can at least double its length while $|I(t)/I(0)-1|<\eta$ throughout. The open set may then depend on $\eta$. All these motions have changing inertia and are maximally far from saturating the angular momentum inequality in the sense that $1-|L|^2/(2IT)=1$ when the kinetic energy $T$ is positive.

## Choice of the block

Use the notation of the Legendre construction. In particular $r=N-2$, $p=r+1$, $m=3r$, and the mass of the primary is one. Choose $r$ consecutive **positive** nodes of $P_m$ so that the surviving moment has the required sign. There are at least $r+1$ positive roots for $r\ge2$, so two adjacent blocks give the two choices. For $r=1$ the middle root zero and the positive root of $P_3$ give the two choices. Divide the weights in (6) of that construction by their sum, calling the resulting positive numbers $\lambda_{j+1}$, $1\le j\le r$. Keep $\lambda_1=1$. Normalizing all the companion weights together preserves the vanishing, the Jacobian rank and the sign at the first surviving order.

The actual masses are now $1,\varepsilon,\varepsilon\gamma\lambda_2,\ldots,\varepsilon\gamma\lambda_p$ with $\gamma$ initially adjustable near one. The low-derivative velocity controls work for all these weights, since their Vandermonde determinant only requires nonzero weights and distinct radii.

## Three adjustments

Write the companion directions as

$$
 n_j=(a_j,b_j,z_j),\qquad a_j=\sqrt{1-b_j^2-z_j^2}>0.
$$

Here $a_j,b_j$ denote components of a unit direction, distinct from the orbital radii and velocity directions in the preceding note. At the initial nodes take $\rho_j=1$. Set all $b_j=0$ for $r=1$. For $r\ge2$ choose $b_1>0$ small, $b_2=-\lambda_2 b_1/\lambda_3$ and the rest zero. Then $\sum_j\lambda_{j+1} b_j=0$. The $a_j$ are nonzero and distinct for sufficiently small $b_1$, since the positive $z_j$ are distinct. The two vectors $(b_1,z_1),(b_2,z_2)$ are linearly independent. This gives full spatial rank when $r\ge2$.

Allow $b_1$ to vary, keeping all other $b_j$ fixed. Let the velocity of body 1 on its unperturbed unit circle be $E_3$. For each companion use as tangential direction the normalized orthogonal projection of

$$
 T_\theta=-\cos\theta\, E_3+\sin\theta\, E_2
$$

perpendicular to its initial position $P_j=E_1+\delta\rho_j n_j$. The three additional variables are $\gamma,\theta,b_1$. Solve first for the controls setting $J_1,\ldots,J_{2p}=0$ at each fixed small $\delta>0$. The solutions vanish for $\varepsilon=0$. The analysis of the higher equations at first order in $\varepsilon$ goes through for these additional variables. In particular all companions still have the same limiting velocity. At $\theta=0,\delta=0$ the higher equations are exactly $\gamma M_k=0$, independent of $b_1$. A common normalization of the weights is understood in $M_k$.

Form the three scalar quantities

$$
 A_2=L_2/\varepsilon,\qquad A_3=L_3/\varepsilon,\qquad A_1=L_1/(\varepsilon\delta)
$$

in the basis $E_1,E_2,E_3$. For fixed $\delta>0$ these extend analytically to $\varepsilon=0$. Indeed, in primary-relative coordinates, for $\Lambda_i$ the mass ratios $1,\gamma\lambda_2,\ldots,\gamma\lambda_p$,

$$
 L/\varepsilon=\sum_i\Lambda_i y_i\times y_i'
 -\frac{\varepsilon}{1+\varepsilon\sum_i\Lambda_i}
 \left(\sum_i\Lambda_i y_i\right)\times
 \left(\sum_i\Lambda_i y_i'\right)
$$

where the primes here are physical time derivatives. At $\varepsilon=0$ only circular data enter. The first body contributes $-E_2$. A companion contributes, before its weight,

$$
 \frac{P_j\times T_\theta}{|P_j|^{1/2}
     \sqrt{1-(P_j\cdot T_\theta)^2/|P_j|^2}} .
$$

The first component has an exact factor $\delta$. Therefore **after setting $\varepsilon=0$**, the angular equations extend analytically to $\delta=0$ with values

$$
 A_2=-1+\gamma\cos\theta,\qquad A_3=\gamma\sin\theta,\qquad
 A_1=-\gamma\sum_j\lambda_{j+1}\rho_j(b_j\cos\theta+z_j\sin\theta).
$$

All three are zero at the chosen data, $\gamma=1$ and $\theta=0$. The first two rows have identity Jacobian in $(\gamma,\theta)$ and zero entries in all shape columns there. The $2r-1$ higher equations have full rank in the $\rho,z$ columns with $\rho_1$ fixed. They are independent of $b_1$ at $\theta=\delta=0$. Lastly $\partial_{b_1} A_1=-\lambda_2\ne0$. This is an invertible block triangular Jacobian for all $2r+2$ equations.

## Keeping the masses fixed

Continue this zero to small positive $\delta$ by the implicit function theorem, still at $\varepsilon=0$. Along the resulting branch,

$$
 0=\frac{d}{d\delta} A_2\bigg|_{\delta=0}
   =\gamma'(0)+\tfrac12\sum_j\lambda_{j+1} a_j .
$$

Indeed at $\theta=0$ the second component of the unweighted companion angular momentum is $1+\delta\rho_j a_j/2+O(\delta^2)$, and the derivatives of the other variables contribute zero in that row. Since every $a_j>0$, $\gamma'(0)<0$. It follows that **the column for $\gamma$ can be replaced by the column for $\delta$** while retaining full rank. Differentiating the vector equation along the branch expresses that column as minus the linear combination of the old columns with the branch derivatives as coefficients. The coefficient of the removed column is nonzero. This determinant stays nonzero for small positive $\delta$.

Choose such a positive separation and freeze the resulting $\gamma$. The equations $A_2,A_3,A_1$ and the $2r-1$ scaled equations $\widehat G_\ell$ of the preceding note are now analytic in a neighborhood of this fixed separation, including $\varepsilon=0$. A final implicit function step gives solutions for small $\varepsilon>0$, using $\delta$ as a variable in place of $\gamma$. The last moment retains its sign and none of the strict geometric conditions is lost. The original low equations and the remaining equations after their elimination have invertible derivative blocks. This proves row rank $2p+2r+2=4N-4$ with fixed physical masses. The nonzero row scalings and triangular combinations used in deriving these equations preserve rank at a common zero. The original map is analytic as a function of all masses at the resulting positive point. It follows that one may vary all the masses in an open neighborhood, solving by the same initial-data parameters. Conservation of angular momentum makes its vanishing permanent.

## A large change of an edge

Take the common circular limit and view the system at $t=\delta s$, $0\le s\le2$. The displacement from body 1 to companion $j$, divided by $\delta$, converges uniformly to $n_j-2s E_3$. The length at $s=2$ is at least $3$ in the limit, compared with $1$ initially. Along the interval the limiting lengths are bounded below by $\sqrt{1-z_j^2}>0$, and the other companion differences converge after division by $\delta$ to nonzero constants. Distances to the primary tend to one. At a sufficiently small fixed positive $\delta$ the circular solution therefore has strict separation on this short interval and the chosen pair more than doubles.

For that separation, taking $\varepsilon$ small moves the data continuously from the circular limit. This includes the small adjustment in $\delta$. The same strict bounds with a possibly reduced margin persist by continuous dependence on a compact time interval. The scaled inertia $\mathcal I$ converges uniformly there to a **positive constant** from the decoupled circular motions. Its relative variation is the same as that of the physical inertia, proving the assertion for any $\eta>0$. These strict comparisons persist for nearby masses on the branch of solutions already constructed.
