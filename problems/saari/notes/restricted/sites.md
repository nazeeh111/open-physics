# The two limiting counts are sharp

**Proposition.** In the [two-leading-mass regime](hierarchy.md) the upper bound of seven bodies is attained. In the [single-primary regime](one-dominant.md) the upper bound of five bodies is attained. In each case there are analytic families of relative equilibria with strictly positive masses, arbitrarily small required mass ratios and uniformly bounded distance ratios. One may choose any assignment of the additional labels to distinct limiting sites. The claim is for some fixed finite distance bound, since a prescribed small bound could exclude the limiting configuration itself.

Here are the analytic construction and two independent certificates at specified positive masses. The certificates prove existence of relative equilibria at those masses. They do not place a numerical lower bound on a threshold for rigidity of *all* orbits.

## The equations after fixing a direction

Set $G=1$ and angular speed one. Index the largest body by 0 and the next by 1. In the rotating plane let $y_0=0$ and $y_i$ be positions relative to body 0. Define
$$
  \begin{aligned}
   a_i&=\sum_{j\ne i} m_j(y_j-y_i)/|y_j-y_i|^3,\qquad
   E_i=y_i+a_i-a_0,\qquad \bar y=\sum_i m_i y_i/\sum_i m_i,\\
   \sum_i m_i(y_i-\bar y)\times E_i&=0 .
  \end{aligned}
$$
The last identity follows by pair cancellation of the torque and centering. Cross products in the plane denote oriented areas. The equations are $E_i=0$ for $i\ge1$. They imply $a_i=-(y_i-\bar y)$ by summation, so rotating the centered points gives a Newtonian solution exactly.

Set $y_1=(r_1,0)$ with $r_1>0$ and omit the second component of $E_1$. At positive masses the torque identity restores this equation whenever $r_1-\bar y_x\ne0$, as holds at and near the limits below. The number of remaining scalar equations and unknowns is $2N-3$.

## A binary and five test locations

Hold $m_0,m_1>0$ fixed and start with all the other masses zero. Then $E_{1,x}=r_1-(m_0+m_1)/r_1^2$ gives a unique solution with derivative three. In the other rows assign each extra body to one of the five sites described in the two-leading-mass proof. At the limit the Jacobian is block lower triangular, with the entry three and the planar restricted static derivatives on the diagonal. These are invertible by that proof. The implicit function theorem gives analytic solutions in the additional masses near zero. We can fill all five sites and take $m_i=m_1\epsilon^{i-1}$ for $2\le i\le6$, with $\epsilon>0$ sufficiently small.

## One primary and four satellites

Take $m_0=1$, $m_i=\mu b_i$ with $b_1=1$. Use polar coordinates $y_i=r_i e(\theta_i)$ for the satellites with $\theta_1=0$. Keep the radial equations $e(\theta_i)\cdot E_i=0$. For $i>1$ use the tangential equations
$$
            Je(\theta_i)\cdot E_i/(\mu r_i)=0,\qquad
            J(x,y)=(-y,x).
$$
Their apparent singularity is removable because the primary attraction and centrifugal term are radial. At $\mu=0$, $b_i=0$ for $i>1$, every radial equation is $r_i-r_i^{-2}=0$. At these unit radii each tangential equation becomes
$$
     g(\theta_i)=-\sin(\theta_i)\left(|e(\theta_i)-e(0)|^{-3}-1\right)=0.
$$
Use the three distinct angles $\pi/3,\pi,5\pi/3$. The Jacobian with radial variables first is block lower triangular. Its diagonal entries are three for the radii and $9/4,-7/8,9/4$ for the angles in the indicated order. This gives analytic solutions at small parameters. Taking $\mu=\epsilon$, $b_i=\epsilon^{i-1}$ gives the required hierarchy and all four satellites. In both constructions all pair distances have strictly positive limits, so their ratios stay bounded.

## Two finite certificates

The [checker](sites.py) uses the original Cartesian equations with the single transverse row removed. The order of the coordinates in [the data](sites.json) is $r_1$, followed by the two components of each $y_i$ for $i\ge2$ in increasing order. The masses are
$$
 \begin{aligned}
 N=7:\quad &(1,1,10^{-2},10^{-4},10^{-6},10^{-8},10^{-10})/2,\\
 N=5:\quad &(1,10^{-2},10^{-4},10^{-6},10^{-8}).
 \end{aligned}
$$
Let $E$ denote the reduced system, $Z$ the supplied center and $B$ the closed box of radius $10^{-31}$ in the maximum norm. The rational matrix $M$ is the inverse of the midpoint of the interval evaluation of $DE$ at $Z$. The checker proves
$$
   \|M E(Z)\|_\infty<10^{-44},\qquad
   \sup_{X\in B}\|1-MDE(X)\|_\infty<10^{-20}.
$$
The matrix norm uses absolute row sums. The derivative of the vector $x/|x|^3$ is $(1-3xx^{\mathsf T}/|x|^2)/|x|^3$ with identity matrices understood. All intervals are rounded outwards on a grid of spacing $10^{-78}$, with integer square roots and exact rational inversion.

By integration on line segments the map $X\mapsto X-ME(X)$ is a strict contraction into the interior of $B$. Completeness gives a unique fixed point there, hence a zero since $M$ is invertible. All pair distances on each box are positive, the omitted row has nonzero torque coefficient, and the longest-to-shortest distance ratios are below $4.752$ and $2.006$ respectively. The ratios follow from bounds on every pair in the corresponding box. All Newtonian equations then hold for the exact uniformly rotating motions. The decimal coordinates in the data locate the centers of the certified boxes.
