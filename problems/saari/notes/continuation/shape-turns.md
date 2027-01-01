# How slowly can the shape change?

**Theorem proposed for review.** Suppose the barycentric scalar inertia of a collision-free spatial Newtonian solution is constant on a real interval of positive length. For $N\ge2$ positive masses each of the following tests at one instant forces a relative equilibrium.

1. Every squared distance has zero derivatives through order three.
2. The positions are coplanar at that instant and every squared distance has zero first and second derivatives.
3. The angular momentum is zero and every squared distance has zero first derivative. In this case the instant is impossible.

These are derivatives of positive order. The tests apply also if the physical plane changes or is present only at the instant. The argument uses a sixth-order calculation with the real equations and a rank test on an imaginary-time continuation. It is independent of the four-body classification.

Without any assumption on scalar inertia there is also an exact fourth derivative criterion. Vanishing of the first four derivatives of every squared distance at one instant is equivalent to relative equilibrium. Three do not suffice in general, even for three bodies.

## 1. The label space occupied by the bodies

Take the instant at time zero. Work in a barycentric inertial frame, $G=1$, with mass-weighted position matrix $X$ whose columns are $\sqrt{m_i}q_i$. Write $V=X'$ and use the centered label space perpendicular to $(\sqrt{m_i})_i$. In this note primes and superscripts in parentheses refer to ordinary time. For the coordinate vectors $e_i$ put $b_{ij}=e_i/\sqrt{m_i}-e_j/\sqrt{m_j}$, and use
$$
 \begin{aligned}
 Q&=X^{\mathsf T}X,\qquad P=X^{\mathsf T}V,\qquad C=V^{\mathsf T}V,\\
 s_{ij}&=b_{ij}^{\mathsf T}Q b_{ij},\quad
 A=\sum_{i<j}m_i m_j s_{ij}^{-3/2}b_{ij}b_{ij}^{\mathsf T},\qquad X''=-X A .
 \end{aligned}
$$
Thus $s_{ij}=|q_i-q_j|^2$. By double centering, a derivative of $Q$ vanishes exactly when the same derivative vanishes on all $s_{ij}$. Here and below, matrices without time argument in identities at zero refer to their initial values. The matrix $A$ is positive definite on centered lists.

Suppose $Q'=Q''=0$. Then $P$ is skew and $2C=AQ+QA$. For $b\in\ker X$ this last equation gives $|Vb|^2=0$, hence $Vb=0$ and $Q A b=0$. Thus $A$ preserves $W=(\ker X)^\perp$ as well as its orthogonal complement. There is one linear map $T$ on the physical position span with $V=T X$, and the projection of $T$ back onto that span is skew by $Q'=0$. For a second useful test, in any eigenbasis of $A$ with frequencies squared $\alpha_i$ one has
$$
                    |v_i|^2=\alpha_i |x_i|^2,\qquad x_i\cdot v_i=0,              \tag{1}
$$
where $x_i,v_i$ now denote columns in that basis.

On the physical position span define $D$ by $X A=D X$, possible by kernel invariance. Its eigenvalues are those of $A$ on $W$, and it is diagonalizable. The equation for $C$ gives
$$
               \tfrac12(D+D^{\mathsf T})=T^{\mathsf T}T .
$$
Here $T$ takes values in the whole physical space.

## 2. Three or four zero derivatives

Consider the frozen equation $Y''=-Y A(0)$ through the same initial positions and velocities. In the eigenbasis just chosen, every column of $Y$ has constant length by (1). In particular $Q_0(t)=Y(t)^{\mathsf T}Y(t)$ has constant diagonal in that basis. The subscript denotes the frozen solution. All derivatives of the true $Q$ through order four agree with those of $Q_0$ at zero since $A'=A''=0$. By direct differentiation,
$$
      Q^{(3)}=2[P,A],\qquad Q^{(4)}=-[A,[A,Q]],\qquad [A,B]=AB-BA .              \tag{2}
$$
These identities also follow from (6) of the [quantitative calculation](four-derivatives.md).

If both matrices in (2) vanish, $P$ and $Q$ commute with $A$, as seen entrywise in the eigenbasis. So does $C$. The column pairs $(x_i,v_i)$ for different eigenvalues occupy orthogonal physical subspaces. Each occupied pair spans a plane by (1). Thus in three dimensions $A$ acts by just one positive eigenvalue $\alpha$ on $W$. The map $T/\sqrt\alpha$ is an isometry of the position span into physical space with skew projection back onto that span. Rank three is impossible since a skew map of odd dimension is singular. At rank two the image plane meets the starting plane in a line, so one singular value of the projected isometry is one. Both singular values of a skew map of a plane coincide. Thus the image is the same plane and the isometry is a quarter turn. At rank one the velocity is perpendicular to the position. In either case rotation at rate $\sqrt\alpha$ in a common plane solves the equations through the data since $X A=\alpha X$. Uniqueness proves the fourth derivative criterion. This proof so far never uses constancy of scalar inertia.

Now impose constant inertia. If the rank is one, $A$ is already scalar on $W$. Suppose $Q^{(3)}=0$ at rank two. If $P\ne0$, it is a nonzero skew map on the two-plane $W$. Commutation forces $A$ to be scalar there, as required. If $P=0$, all velocities are normal to the position plane, impossible by the [imaginary-time rank theorem](../reversal.md). Indeed reflection in the plane negates those velocities, so the squared distances are even in time. The rank theorem gives equality of initial position and velocity ranks, whereas these are two and at most one.

For rank three, $T$ is a nonzero skew map of physical space. Write $T u=\omega\times u$ and $\lambda=|\omega|^2>0$. Then $P=X^{\mathsf T}T X$ is nonzero on $W$. Commutation would give a repeated eigenvalue of $A$ on $W$, since a skew matrix commuting with a simple real diagonal matrix is zero. But no eigenvalue of $D$ can have two independent eigenvectors. Their plane would meet $\omega^\perp$ in a nonzero vector, so their eigenvalue would be $\lambda$ by the symmetric part of $D$. Every eigenvector for $\lambda$ lies in $\omega^\perp$ by the same quadratic form. Thus the skew part of $D$ would kill two independent vectors. It would be zero, making $D=T^{\mathsf T}T$ singular. This contradicts positivity of the eigenvalues. This proves test 1.

## 3. Two zero derivatives at a planar instant

Only rank two with $B=Q^{(3)}\ne0$ remains for test 2. The frozen Gram matrix varies only in the off-diagonal entry of its two-dimensional active block. Thus $Q^{(4)}=c B$ for a real scalar $c$. Also $\operatorname{tr}(A Q_0^{(k)})=0$ for every $k\ge1$ by the constant diagonal.

Write $H=A^{(3)}$. Since $Q'=Q''=0$ we have $H=D_Q A[B]$ and $A^{(4)}=c H$. The strict sign in the following formula will be decisive.
$$
    \operatorname{tr}(H B)=-\tfrac32\sum_{i<j}m_i m_j
              \frac{(b_{ij}^{\mathsf T}B b_{ij})^2}{s_{ij}^{5/2}}<0 .              \tag{3}
$$
Indeed the centered matrix $B$ cannot vanish on all edge squares by double centering.

Subtract the frozen derivatives from the actual ones, denoting this subtraction by $\delta$. The first differences are
$$
     \delta X^{(5)}=-X H,\qquad \delta X^{(6)}=-c X H-4 V H .
$$
Taking the Gram derivatives, with $\{A,H\}=AH+HA$, gives
$$
         \delta Q^{(5)}=-\{Q,H\},\qquad
         \delta Q^{(6)}=-c\{Q,H\}+2[P,H] .                         \tag{4}
$$
For the second identity the sixth position derivatives contribute $-4[P,H]$ besides the term in $c$. Pairing the fifth derivatives with first derivatives contributes $6[P,H]$. Here $P$ is skew.

The positive potential $U$ is constant by the virial and energy identities, with $2U'=-\operatorname{tr}(A(t)Q'(t))$. Differentiating four times gives $\operatorname{tr}(A Q^{(5)})=0$, hence $\operatorname{tr}(A\{Q,H\})=0$ by (4). Therefore the actual sixth derivative satisfies
$$
     \operatorname{tr}(A Q^{(6)})=2\operatorname{tr}(A[P,H])
                      =-\operatorname{tr}(B H).
$$
Differentiating the potential identity five times instead gives
$$
     \operatorname{tr}(A Q^{(6)})=-\binom53\operatorname{tr}(H B).
$$
Only the product of the two third derivatives survives besides the displayed sixth derivative. The coefficients $1$ and $10$ cannot agree by (3). This proves test 2.

At full spatial rank the off-diagonal block need no longer be one-dimensional. The step $Q^{(4)}=c B$ is then unavailable in general. A necessary condition for failure of the two-derivative conclusion at full rank is a simple spectrum of $A$ on $W$ by the argument about $D$ above. We do not assert test 2 there.

## 4. A zero angular momentum orbit has no stationary shape

Assume just $Q'=0$ at an instant and zero angular momentum. If the position rank is three, a vector $b\in\ker X$ has $X^{\mathsf T}V b=0$ by skew symmetry of $P$, hence $Vb=0$. Thus $V=T X$ for a skew $T$, and angular momentum paired with its rotation vector is the squared mass norm of the velocity. This is impossible since twice the kinetic energy equals the positive potential.

At rank two the same argument after projecting the velocities onto the plane gives a planar rotation as their planar part. Its contribution to the normal angular momentum forces that rotation to vanish. All velocities are normal, already excluded in Section 2. At rank one all relative velocities are perpendicular to the line by $Q'=0$, hence so are all centered velocities. The [transverse collinearity bound](../transverse.md) forces nonzero angular momentum. This proves test 3.

## 5. A sharpness example and a consequence on short intervals

For the criterion **without** the constant-inertia hypothesis take three bodies in a plane with distances $r_{12}=2,r_{13}=6,r_{23}=7$. Give them parallel normal velocities of signed magnitudes $0,2,-1$ and masses
$$
                         (94068,16464,32928)/13849 .
$$
Subtract common translation and boost if needed. All odd distance derivatives vanish by reflection. For each side, $(q_i-q_j)\cdot(q_i''-q_j'')$ is the negative of its squared relative speed. This gives the second derivatives too. The velocities are normal to a noncollinear plane, so no relative equilibrium passes through these data. The fourth derivative criterion now shows that a fourth derivative is nonzero. The [exact calculation](check_four.py) verifies this directly and also tests the two different coefficients in Section 3 with tilted velocities.

On the compact phase closure of any nonrigid constant-inertia solution, test 1 gives a uniform lower bound greater than zero on the largest absolute component of the first three distance-array derivatives. Every point of the closure has the same positive angular momentum deficit and generates a constant-inertia orbit by continuous dependence. The same reasoning uses just the first derivatives at zero angular momentum. Consequently there is a duration $\delta>0$ such that on every interval of duration $\delta$ no four distinct instants have identical labeled distance arrays. At zero angular momentum two distinct instants already cannot have identical arrays on such an interval. To see this choose at the left endpoint a component and derivative attaining the bound. It keeps strict sign on a sufficiently short uniform interval by compactness and continuity. Apply Rolle's theorem repeatedly to that component. This reasoning does not select one component for the whole trajectory.
