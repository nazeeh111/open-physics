# Recovering the masses and periodic motion from the same signal

**Theorem proposed for review.** In the Newtonian problem in three dimensions let $N\ge4$ and suppose $G>0$ is known. The scalar inertia is the actual barycentric inertia, with its units and scale retained. Allow all masses to be unknown. The list consisting of inertia and its first $7N-10$ derivatives at one instant locally determines the masses and the relative initial positions and velocities up to a rotation at generic states. More precisely its differential in the masses and relative data has rank $7N-9$ on an open dense set of initial data for **each fixed positive mass vector**. This includes states at equal masses even though unequal nearby masses are admitted in the reconstruction.

If the total mass is known, the corresponding rank and number of entries are $7N-10$, using derivatives through order $7N-11$. The result also holds for any smooth family of admissible mass vectors of dimension $l$, with $D=6N-9+l$ entries and fixed $G$. Here the local reconstruction is within that family at a smooth embedded point. Labels are kept, so the assertion concerns a local inverse. Permutations and reflections can obstruct global uniqueness.

As in [the known-mass argument](observability.md), the same local statement holds with the indicated number of distinct nearby time samples. The count is minimal for local injectivity on an open set by dimension. All statements concern exact observations. No assertion about conditioning or a reconstruction algorithm from noisy data is needed.

## 1. How a variation in mass could hide

Use relative position and velocity lists, allowing the centering transformation to depend on the masses. On the free line $Y_i(s)=X_i+sV_i$ put $Q_{ij}=|Y_i-Y_j|^2$ and $P(s)=\sum_{i<j}Gm_i m_j/\sqrt{Q_{ij}}$. As before take quadratics with simple nonreal roots shared by no two edges. Write $h_i=\delta m_i/m_i$. For a variation leaving $P'$ unchanged we have
$$
 \delta P=\sum_{i<j} Gm_i m_j\frac{(h_i+h_j)Q_{ij}-\delta Q_{ij}/2}{Q_{ij}^{3/2}}
                         =\text{constant}.
$$
Each summand must vanish separately by continuation around one root. Thus, as polynomial identities,
$$
     (Y_i-Y_j)\cdot(\delta Y_i-\delta Y_j)
                            =(h_i+h_j)|Y_i-Y_j|^2 .                \tag{1}
$$
These are three scalar linear equations per pair in the variations, obtained by comparing the powers $0,1,2$ of $s$. They have polynomial coefficients in the initial data.

## 2. Three flattenings of four points

We show that generically (1) forces all $h_i$ equal and the remaining change to be just a common dilation and infinitesimal rotation, modulo translation and boost. First use four labels $0,1,2,3$ with $Y_0=0$. Work throughout in coordinates relative to label 0. There are $18+4=22$ variables and 18 equations. An explicit rank witness for (1) need not separately have the simple-root property.

Take the matrix of the other three columns to be $Y(s)=1+sM$, with identity initial matrix and with $M$ having eigenvectors
$$
            (1,1,0),\qquad (1,0,1),\qquad (0,1,1)
$$
of eigenvalues $1,2,3$ respectively. They form a basis. At $s=-1/\lambda$ for each such eigenvalue, the matrix has rank two and two of its columns are opposite. Neither can be zero since the kernel is precisely the corresponding eigenline. Append to the eigenvector the coefficient $-2$ at label 0, obtaining a list $z$ with
$$
       \sum_i z_i=0,\qquad \sum_i z_i Y_i=0,\qquad
                         \sum_i z_i |Y_i|^2>0 .
$$
Multiply (1) by $z_i z_j$ and sum over all ordered pairs. The left side is zero by the first two equalities. The right side is
$$
              2\left(\sum_i z_i h_i\right)\left(\sum_j z_j |Y_j|^2\right).
$$
Thus $h_i+h_j=2h_0$ for each pair among the last three labels. This forces $h_i=h$ for all four.

Subtract $\delta Y_i=2hY_i$ and the common mass variation. The residual variation preserves the Gram pencil $Y(s)^{\mathsf T}Y(s)$. At order zero its position matrix is skew. Subtract that common infinitesimal rotation acting on both position and velocity. The remaining velocity variation $B$ satisfies
$$
                    B^{\mathsf T}=-B,\qquad M^{\mathsf T}B=BM
$$
from the linear and quadratic coefficients. On two eigenvectors of $M$ with distinct eigenvalues the bilinear form of $B$ must therefore vanish. It vanishes on each eigenvector paired with itself by skew symmetry. This proves $B=0$ and verifies rank 18.

A nonzero 18-row minor makes the same rank condition open dense for each quadruple. For larger $N$ use all quadruples $0,1,2,j$ with $j\ge3$. The same conditions hold simultaneously on an open dense set, together with independence of the first two position differences and the root conditions. All $h_i$ now agree. After subtracting the dilation the infinitesimal rotations agree too. Their differences are skew maps killing two independent position vectors in three dimensions. This proves the generic assertion about (1) without ordering or genericity assumptions on the masses.

## 3. Counting consecutive measurements

A common change $\delta m_i=h m_i,\ \delta X_i=2h X_i,\ \delta V_i=2h V_i$ multiplies the inertia to first order by $5h$. For example, $I=\sum_{i<j}m_i m_j |X_i-X_j|^2/\sum_i m_i$ gives the factor $2h+4h-h=5h$. Hence this change is impossible in the kernel of $\delta I$ unless $h=0$.

Now use the three independent free quadratic differentials from the known-mass proof, this time differentiating also with respect to the permitted mass parameters. They remain independent since they already are at fixed masses. In the kernel of these three differentials take a complement to common rotations. On that complement the functions $\delta P'$ are independent by Sections 1 and 2. Its dimension is
$$
                6(N-1)+l-3-3=D-3 .
$$
The shear $X\mapsto X+sV$ still acts triangularly on the three quadratics, for every mass choice. Thus it transports their joint kernel even under mass variation. The Wronskian and large-velocity arguments of the known-mass proof give full rank using derivatives through order $D-1$. The convergence of the pulled-back derivatives includes mass derivatives, since the acceleration is smooth in the masses away from collisions. At the prescribed mass point, fix a basis of the tangent space to the allowed mass family. With these mass directions the minor is analytic and semialgebraic in the state variables, so it gives the same open dense conclusion. The local inverse and divided differences now apply as before.

Knowing $G$ or an equivalent absolute scale matters. If $G$ can also vary without any mass normalization, replacing all masses by $b m_i$, all positions and velocities by $b^{-1/2}$ times their original values and $G$ by $b^{-5/2}G$ preserves the equations and the entire inertia history in the same time variable.

## 4. A periodic signal at a regular state

Here is a consequence for a **single** motion with fixed masses. Suppose a complete collision-free Newtonian solution has periodic inertia of period $P>0$. Suppose at one instant its known-mass observation map in the [recovery theorem](observability.md) has rank $D_0=6N-9$. Then for some integer $j\ge1$ and one fixed rotation $R\in SO(3)$ the centered phase vector at time $t+jP$ is $R$ times that at time $t$ for every real $t$.

Indeed a nonzero maximal minor along the orbit is analytic, and its zeros are discrete. Choose $t$ avoiding that zero set and all its translates by integer multiples of $P$. All the states at $t+nP$ have the same list and are regular points. There are only finitely many rotation classes of regular points in any such fiber. To see this, use the finite collection of slices obtained by choosing two independent vectors among the relative position and velocity lists. Rotate the first onto the positive first axis and the second into the first two coordinates with positive second component. Each regular point in a slice is isolated in the fiber by the inverse function theorem. The equations and strict inequalities are semialgebraic, and a semialgebraic set has only finitely many isolated points. Thus two of the times have rotation-equivalent states. Rotation covariance and uniqueness give the assertion.

An explicit, intentionally generous bound is
$$
 j\ \le\ \binom{2N-2}{2}\,4^{N(N-1)/2}\,8
                   \prod_{h=1}^{D_0-3}(1+4h) .                    \tag{2}
$$
Use the two selected vectors in their original index order. In a slice there are $D_0$ relative coordinates after the three zero components have been imposed. Add $N(N-1)/2$ reciprocal variables with polynomial equations of degree four, $s_{ij}^2 Q_{ij}(0)=1$. Their Jacobian in the added variables is invertible at positive real lengths. The first three observation equations have degree at most two using the virial identity. The remaining equations can use the derivatives of $U$ starting at the first. The polynomial field in the relative and reciprocal coordinates has degree at most five, so these equations have degrees at most $1+4h$. Every regular point of the slice is an isolated complex solution by the invertible Jacobian. Bézout's bound for isolated points, multiplied by the number of choices of the two vectors, gives (2) by the pigeonhole principle.

In fact **every** constant-inertia state is singular for this map. A regular point would force relative equilibrium by the time-vector argument. In such an equilibrium the maximal coordinate along the rotation axis would receive a strictly negative axial acceleration unless all axial coordinates were equal. They vanish by centering. Zero angular speed is impossible by $K=U>0$. Thus the positions and velocities all lie in a plane. Reflection in the plane fixes the data and reverses all perpendicular perturbations, so the known-mass kernel contains at least $2(N-1)>3$ independent vectors. This rules out a regular point. It leaves open nonrigid constant-inertia motions in the singular set.
