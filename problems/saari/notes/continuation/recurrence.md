# A compactness and auxiliary-function criterion for all finite body counts

Use the real centered frame and let $K=\sum m_i|v_i|^2$ be twice the kinetic energy. Let $U=G\sum_{i<j}m_i m_j/r_{ij}$ be the positive potential, $I=\sum m_i|q_i|^2$, $L=\sum m_i q_i\times v_i$. On a constant-inertia solution, $I''/2=K-U$ and energy conservation make $K=U>0$ constant. This identity propagates by analyticity on the maximal collision-free solution. Positions and velocities stay bounded, and $r_{ij}\ge Gm_i m_j/U$, so the solution exists for every real time.

Set $D=IK-|L|^2$ and $\omega=L/I$. The identity
$$
 D=I\sum_i m_i|v_i-\omega\times q_i|^2+I\sum_i m_i(\omega\cdot q_i)^2
$$
shows that on such a solution $D$ is a nonnegative constant, zero precisely for a relative equilibrium. To check the converse, let $a$ be the constant angular velocity of a relative equilibrium. The projections $z_i=a\cdot q_i$ are constant. Taking the mass pairing of $z$ with its acceleration gives
$$
 0=-\sum_{i<j}\frac{Gm_i m_j(z_i-z_j)^2}{r_{ij}^3}.
$$
Thus all $z_i=0$ by positivity and centering. The angular momentum is then $Ia$ and both square terms vanish. See [the Lean proof](../../lean/Saari/Deficit.lean).

In particular a nonrigid trajectory cannot approach a relative equilibrium in either time direction. Its compact orbit closure and every compact invariant subset retain the same strictly positive $D$. A minimal nonempty compact invariant subset exists by nested compactness. Every point there returns to each of its neighborhoods with bounded gaps, since its forward limit set is again nonempty and invariant, and finitely many reverse translates of any neighborhood cover the minimal set. Averaging any forward orbit there gives an invariant probability along a weakly convergent subsequence. The support must be the whole minimal set.

Thus any counterexample implies a recurrent counterexample. No convergence assumption about the original trajectory and no recurrence of an arbitrarily selected initial state is required. The possibility of a transient trajectory connecting only rigid invariant sets is excluded by the same constant $D$. The diagnostic
$$
 h=\sum_{i<j}[(q_i-q_j)\cdot(v_i-v_j)]^2
$$
has strictly positive integral under every invariant probability on a compact nonrigid level. Otherwise its support would consist of complete orbits of constant distances, hence relative equilibria by the last section of [the entire trajectory argument](entire.md), which works for every finite body count. On any compact invariant set of complete constant-inertia motions with the same positive deficit, for each fixed $T>0$ the integral of $h$ on every time window of length $T$ is bounded away from zero uniformly over that set, by compactness and analyticity.

## A finite positive derivative is equivalent to exclusion on a fixed compact level

Fix the positive masses, $G$, $I=I_0>0$, $K=U=K_0>0$, and $D=D_0>0$. Introduce variables $s_{ij}=1/r_{ij}$, imposing $s_{ij}>0$ and $s_{ij}^2 |q_i-q_j|^2=1$. The centered states with these equalities form a compact set $S$. Indeed the kinetic and inertia constraints bound $v,q$, the potential bounds the positive $s$, and no $s$ can tend to zero. The lifted vector field is polynomial,
$$
 q_i'=v_i,\qquad v_i'=-G\sum_{j\ne i}m_j(q_i-q_j)s_{ij}^3,\qquad
 s_{ij}'=-s_{ij}^3(q_i-q_j)\cdot(v_i-v_j).
$$
Let $X$ denote differentiation along this vector field. Set $f_0=I-I_0$ and $f_j=X^j f_0$. The following are equivalent for nonempty $S$.

1. There is no complete orbit in $S$.
2. Some finite $n\ge1$ and $c>0$ satisfy $\sum_{j=1}^n f_j^2\ge c$ on $S$.
3. A polynomial $P$ satisfies $XP>0$ on $S$.
4. There is no probability supported in $S$ satisfying $\int XP=0$ for every polynomial $P$.

For 1 implying 2, the closed sets in $S$ where the first $n$ derivatives vanish are nested. A point in their intersection would have locally constant inertia by analyticity. Its initial energy fixes $K=U=K_0$ there, and it continues for all real time as above, keeping $D$ constant.

For 2 implying 3, take $0<\epsilon<1$, define $a_1=1$, $a_j/a_{j-1}=\epsilon^{n+1-j}$ for $2\le j\le n$, and set
$$
 P=\sum_{j=1}^n a_j f_{j-1}f_j.
$$
Then $XP=\sum a_j f_j^2+\sum a_j f_{j-1}f_{j+1}$. The first cross term vanishes. For $2\le j<n$ we have $a_j^2=\epsilon a_{j-1}a_{j+1}$, so the absolute sum of these terms is at most $\sqrt\epsilon\sum a_j f_j^2$. For $n\ge2$, writing $M=\max_S|f_{n+1}|$, the final term has absolute value at most $a_{n-1} f_{n-1}^2/4+\epsilon a_n M^2$. Thus $\sqrt\epsilon\le1/4$ and $\epsilon M^2<c/2$ suffice for strict positivity. For $n=1$ it is immediate. Statement 3 implies 4 by integration, and a complete orbit would give an invariant probability by time averaging, proving 4 implies 1.

The [polynomial detector](../detector.md) gives a direct construction uniform in masses. It identifies the vanishing of its derivative with the complete constant-inertia condition on the chosen level. To force strict positivity on the positive-deficit set one still needs to exclude the corresponding invariant trajectories. A state with a long finite string of zero derivatives does not establish such an orbit.

## A limitation of spectral bounds without the Newtonian distance relation

A bounded matrix oscillator can have constant positive determinant and constant inertial and kinetic traces even with arbitrarily small stiffness variation. For $0<b<1/10$ use
$$
 D_b=\operatorname{diag}(2,b,1),\quad r=-7b/12,\quad w=2b/(3-7b^2/3),
\quad \Omega=(w,0,1)^\times,\quad \Sigma=(1,0,r)^\times,
$$
where the superscript denotes the skew matrix for cross product. Put $X(t)=e^{t\Omega}D_b e^{t\Sigma}$. Then
$$
 X''=-XB(t),\qquad B(t)=e^{-t\Sigma} B_0 e^{t\Sigma},\qquad
 B_0=-D_b^{-1}(\Omega^2D_b+2\Omega D_b\Sigma+D_b\Sigma^2).
$$
Multiplication gives the entries verified in [check_hill.py](check_hill.py), with symmetry following from $w(3+4br)=2b$. The diagonal entries tend to 1 and the off-diagonal entries tend to zero, so the spectrum is uniformly pinched near 1 for sufficiently small $b$. Orthogonality makes $\det X=2b$ and both squared Frobenius norms of $X,X'$ constant. Symmetry conserves angular momentum. This comparison system has moving Gram matrix and is not claimed to obey the gravitational relation between $B$ and mutual distances.

## A consequence of the proposed complex continuation criterion

Subject to [the isolated singularity argument](isolated.md), a spatial four-body counterexample would give a compact minimal set of counterexamples with one of the following two properties.

* There is a finite list of pairs of complex-time paths starting at zero and a fixed positive number $\delta$. Each pair has a common endpoint. For every initial state in the minimal set, both paths in some pair admit continuation, but the two resulting positions at their common endpoint differ by at least $\delta$. The same test applies from every real time on every orbit in the set.
* Every orbit has single-valued continuation on its maximal planar domain in the complex time plane. The closed set of omitted times is nonempty and has no isolated points.

If two paths from one state give distinct position germs at a common endpoint, extend both by a short identical segment so that the endpoint positions themselves differ. The two paths can be chosen polygonal and avoiding all distance zeros, since zeros along ordinary analytic germs are isolated. Use a finite chain of overlapping regular domains along each path. Holomorphic dependence through those chains gives a relatively open neighborhood of states with a positive lower bound on the discrepancy. The property of admitting two such paths is invariant under real translation of the initial state, by prefixing both paths with the same real-time segment and translating the time parameter. An open invariant subset of a minimal compact set is empty or the entire set, since its complement is closed and invariant. A finite subcover then gives the finite list and uniform bound. The use of two paths avoids any assumption that one of the distinct endpoint germs can be continued backwards along the path used to obtain the other germ.

If no such pair exists, the ordinary analytic germs glue into a single-valued function on their maximal planar domain. The isolated singularity criterion rules out isolated points of its complement and the entire case. Here “planar domain” refers to the time variable, including for spatial motions.
