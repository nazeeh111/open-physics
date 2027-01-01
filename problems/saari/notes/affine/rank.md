# A linear test for one template, including exceptional shapes

The [generic theorem](fixed-affine.md) leaves an algebraic exceptional set. Here is a test for an individual template. It uses the real equations and can be applied at any one time. The first result is verified in [Lean 4](../../lean/Saari/AffineTest.lean). A second result uses derivatives at one time alone and is given as a mathematical proof.

## What to compute

Fix positive masses, a template of distinct points $b_i$ in $\mathbb R^d$, and any finite collection of affine relations, written as rows of $R$. This means
$$
 \sum_i R_{ki}=0,\qquad \sum_i R_{ki}b_i=0
$$
for each row $k$. Write $u_{ij}=b_i-b_j$. Every occurrence of a pair array below has diagonal zero. The linear measurement of an array $a$ is the list of vectors
$$
       (M a)_k=-G\sum_i R_{ki}\sum_{j\ne i}m_j a_{ij}u_{ij}.
$$
Let $D$ be the space of arrays
$$
       z_{ij}=u_{ij}^{\mathsf T}H u_{ij},\quad H=H^{\mathsf T},
       \qquad \sum_{i<j}m_i m_j z_{ij}=0 .
$$
The last equation removes the change of scale as measured by scalar inertia. One can equivalently take the span of all squared-length arrays of linear images of the template, then impose this one equation. Indeed positive semidefinite matrices are of the form $A^{\mathsf T}A$ and span all symmetric matrices. In three dimensions $D$ has dimension at most five. If the template affinely spans space, polarization on a frame gives equality.

At a collision-free configuration with lengths $r_{ij}$ the test asks whether
$$
          z\in D,\qquad M\big((z_{ij}/r_{ij}^5)_{ij}\big)=0
                  \quad\Longrightarrow\quad z=0.                 \tag{1}
$$
This is matrix rank over the reals. In three dimensions with a spanning template, make six columns using the monomials $x^2,y^2,z^2,xy,xz,yz$ on each difference. Stack the inertia row and the three scalar rows for each chosen relation. The required rank is six. The symbol $z$ in the list of monomials denotes a coordinate.

## A rank test anywhere along an affine motion

**Theorem.** Suppose a collision-free Newtonian solution in real Euclidean space has constant scalar inertia about the center of mass. Suppose at every time of its interval the positions are images of the template by an affine transformation with injective linear part. If (1) holds at one time, all distances are constant and the centered motion has a single constant skew-symmetric generator. In space this is an ordinary rotation.

An affine transformation here can change with time, and the chosen rows need not be all relations. If the hypotheses hold just on a subinterval with interior, the conclusion propagates on the original connected collision-free interval by analyticity. The Lean statement uses the hypotheses on the given interval.

**Proof.** At an arbitrary time write $q_i=A b_i+y$. Every specified relation vanishes on the positions. Twice differentiating that identity shows that it vanishes on the accelerations too. The Newtonian equation therefore gives
$$
                   A\,(M(r_{ij}^{-3}))_k=0
$$
for every row $k$. Hence the measured inverse cubes vanish identically. No derivatives of $A$ were needed.

Fix the time of (1) and let $x$ be its length array. At any other time let $y$ denote the length array there. The increment $z=y^2-x^2$ belongs to $D$ by the pair formula for inertia. For a single positive pair of lengths,
$$
      x^{-3}-y^{-3}=c(x,y)(y^2-x^2),\qquad
      c(x,y)=\frac{x^2+xy+y^2}{x^3y^3(x+y)},\qquad
      c(x,x)=\frac{3}{2x^5}.
$$
Thus $M((c(x_{ij},y_{ij})z_{ij})_{ij})=0$. By (1) this linear map on $D$ is injective at $y=x$. Injectivity persists for $y$ near $x$ since the source is finite dimensional. It follows that $y=x$ whenever $y$ is sufficiently close to $x$. The set of times with those lengths is both open and closed in the interval. It contains the chosen time, so it is the whole interval. The [rigid motion theorem](../../lean/Saari/MechanicsRigid.lean) completes the proof.

The [abstract secant argument](../../lean/Saari/Secants.lean) applies on any connected parameter space with squared-length increments in a prescribed subspace and a fixed linear measurement of inverse cubes. The values of the measurement may be nonzero constants.

## A test using just one instant of an unrestricted motion

No assumption that the template is kept for a time interval is needed in the next argument. At the instant in question use the actual positions as $b_i$. Write $s_{ij}=r_{ij}^2$. A superscript in parentheses denotes a time derivative. Say the affine relations hold through order $l$ when
$$
     \sum_i a_i q_i^{(j)}=0 \quad (1\le j\le l)
     \quad\text{whenever}\quad \sum_i a_i=0,\quad \sum_i a_i b_i=0 .        \tag{2}
$$
Here **all** affine relations are tested, even if the matrix in (1) uses only a subset. This is equivalent to writing each derivative list through order $l$ as $q_i^{(j)}=A_j b_i+y_j$. Indeed the specified values on columns $(b_i,1)$ then respect every linear dependency and so define a linear map on their span, which can be extended.

**Finite-order theorem.** In three dimensions assume (1). If (2) holds through order six and the first four scalar inertia derivatives vanish, the motion is a relative equilibrium. Under constant scalar inertia it is enough for (2) to hold through order five. If the positions at the instant are coplanar, the latter order can be lowered to four.

To see the mechanism take any $k\ge1$. Assume (2) through order $k+2$ and scalar inertia derivatives zero through $k$. We show that all $s^{(j)}$ vanish for $1\le j\le k$. First $M(r^{-3})=0$ by the second derivative in (2). Proceed by induction on $j$. In the $j$th derivative of the acceleration equation summed with a row of $R$, the left hand side is zero by (2). The term where all $j$ derivatives land on the edge vectors is $A_j M(r^{-3})$, also zero. Every intermediate term vanishes because the lower derivatives of $s$ vanish. The one remaining term is
$$
              -\tfrac32 M\big((s_{ab}^{(j)}/r_{ab}^{5})_{ab}\big)
$$
by differentiating the inverse cubes. Here $s^{(j)}$ is in $D$, since differentiating squared norms of the differences gives quadratic forms on the $u_{ij}$ by (2), and the inertia row is zero. The test gives $s^{(j)}=0$, completing the induction.

For $k=4$ use the [sharp theorem on four derivatives](../../lean/Saari/DistanceDerivatives.lean). For $k=3$, or $k=2$ at a coplanar instant, use the respective [constant-inertia refinements](../continuation/shape-turns.md). Only the first conclusion uses the formally verified four-derivative theorem. The induction and the refinements in this section have not been formalized.

### A sign test that saves one derivative in space

Suppose also that the template spans space and that the acceleration at the instant is $-D_0 b_i+y$ with positive definite symmetric part $(D_0+D_0^{\mathsf T})/2$. Then (2) through order **four** and just $I'=I''=0$ are already impossible. Indeed the induction would give $s'=s''=0$. The velocity has form $A_1 b_i+y_1$, so the first derivatives force $A_1$ skew by polarization on a frame. The second force $A_1^{\mathsf T}A_1=(D_0+D_0^{\mathsf T})/2$ by the same polarization. A skew matrix in odd dimension has a kernel, giving the contradiction.

The [six-body trajectory](six.md) passes the linear test (1) and preserves all affine relations through order three. Its first five scalar inertia derivatives vanish. It shows the need for care with a test that stops after three derivatives of the affine relations.
