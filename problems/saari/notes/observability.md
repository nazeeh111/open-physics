# Recovering a Newtonian state from one scalar observation

**Theorem proposed for review.** Fix $N\ge4$ labeled bodies in three dimensions, any strictly positive masses and $G>0$. At an instant use centered positions and inertial velocities. Set
$$
    D=6N-9,\qquad
    \mathcal J(q,v)=\big(I,I',I'',\ldots,I^{(D-1)}\big).
$$
On an open dense semialgebraic subset of the collision-free state space the map $\mathcal J$ has rank $D$. At each such point, knowing this list determines all sufficiently near centered states up to a single spatial rotation. Its differential has exactly the three infinitesimal rotations as kernel there. The exceptional set is contained in a proper real algebraic set for **each fixed mass vector**, including repeated masses.

Equivalently one can use any $D$ sufficiently close distinct observation times near a regular instant. The permitted window may depend on the state. The claim is local, and includes the level $I$ itself among the $D$ measurements. With fewer than $D$ continuous real scalar measurements one cannot have a local inverse on an open set of all shapes and velocities, by invariance of domain on a rotation slice.

A consequence for Saari's question is that a nonrigid constant-inertia orbit must remain within the exceptional set, even at every limit point of its complete real orbit. A generic-rank theorem alone cannot exclude that possibility. The proof below explains why a large number of zero derivatives need not produce a singular state.

## 1. A straight-line observation

Take positions $X_i$ and velocities $V_i$ centered in their respective mass means. Put
$$
 \begin{aligned}
 Q_{ij}(s)&=|(X_i-X_j)+s(V_i-V_j)|^2,\\
 P(s)&=\sum_{i<j}Gm_i m_j Q_{ij}(s)^{-1/2},\\
 I_0&=\sum m_i |X_i|^2,\quad B=\sum m_i X_i\cdot V_i,\quad
 K=\sum m_i |V_i|^2 .
 \end{aligned}
$$
For now $s$ is the parameter on a straight line in configuration space. Assume that each quadratic has degree two with two distinct nonreal complex roots and that no root belongs to two quadratics.

Suppose an infinitesimal variation $(\delta X,\delta V)$ satisfies $\delta P'(s)=0$ identically near zero. Then
$$
                \delta P(s)=-\frac12\sum_{i<j}Gm_i m_j
                    \frac{\delta Q_{ij}(s)}{Q_{ij}(s)^{3/2}}
$$
is constant. Continue around a simple root of a single $Q_{ij}$, using a loop from the real base point avoiding the other roots. Just that summand changes sign. A constant has trivial continuation, so the summand vanishes as a germ. This proves $\delta Q_{ij}=0$ for every pair, including all three coefficients of each quadratic. The argument needs neither a global choice of square roots nor any complex continuation of a gravitational trajectory.

We may assume additionally that the kernel of $(\delta X,\delta V)\mapsto(\delta Q_{ij})$ consists exactly of infinitesimal rotations. This is a nonempty open algebraic rank condition, as follows. Use relative columns $X_i-X_1,V_i-V_1$ for $i>1$, still denoting the matrices by $X,V$. Polarization gives zero variations of $X^{\mathsf T}X,V^{\mathsf T}V$ and $X^{\mathsf T}V+V^{\mathsf T}X$. At rank three of $X,V$ the first two identities imply $\delta X=A X,\ \delta V=B_0 V$ with skew matrices. Indeed a dependence of columns also annihilates their variations, by pairing with the spanning columns, and the induced linear map on the span is skew. Subtract a common infinitesimal rotation so that $\delta X=0$. Choose the first three relative position columns to form the identity matrix and the corresponding velocity columns a nonsingular diagonal matrix with distinct diagonal entries. On this block the last Gram variation says that the remaining skew matrix commutes with that diagonal matrix, forcing it to vanish. The other columns are allowed to be arbitrary.

The particular diagonal example is used only for this minor. The conditions on the roots are separately open dense polynomial conditions. Each edge can have independent nonparallel relative position and velocity. For each two distinct edges their two sets of relative data can be prescribed independently, even when they share a vertex, since the two edges form a forest. Thus each discriminant and each two-edge resultant can be made nonzero. The product of finitely many such nonzero polynomials with the nonzero minor is nonzero. We also take $X,V$ linearly independent in centered configuration space, as in the diagonal example. Pick a real point with all these properties. Centering the chosen data is an isomorphism from relative columns to centered lists for any positive masses.

## 2. Consecutive derivatives at one instant

The three real functions $I_0,B,K$ have independent differentials at the chosen state, by linear independence of $X,V$ in the mass metric. Restrict variations to the common kernel of these three differentials, and choose a complement in that kernel to the three-dimensional orbit of infinitesimal rotations. Its dimension is $6(N-1)-6=D-3$.

For a basis of this complement, the $D-3$ analytic functions $\delta P'(s)$ are linearly independent by Section 1. Their Wronskian is nonzero at some real $s_0$ arbitrarily close to zero. For completeness, elementary column elimination of Taylor series produces a basis of distinct leading orders. The leading coefficient of its Wronskian is the product of the leading coefficients times the Vandermonde determinant in these orders, because the falling factorials are monic. This proves nonvanishing as a germ.

Move the free initial state from $(X,V)$ to $(X+s_0 V,V)$. On variations this shear acts by the same linear transformation. It takes the three quadratic observables to
$$
                  I_0+2s_0 B+s_0^2 K,\qquad B+s_0 K,\qquad K .
$$
It thus preserves the common kernel under transport and commutes with rotations. At the transported state the differential of
$$
               \big(I_0,B,K,P'(0),\ldots,P^{(D-3)}(0)\big)         \tag{1}
$$
has rank $D$. The last block on the transported complement is precisely the nonsingular Wronskian. Here $P$ in (1) is formed anew at the transported point. This time shift explains why the first consecutive derivatives suffice even though the root argument initially used an entire germ.

## 3. Returning to the Newtonian equations

At the transported point keep the positions and multiply all velocities by $R>0$. With physical time $t=s/R$, let $X_R(s)$ be the true Newtonian motion through these data, expressed in the time $s$. Its initial velocity in $s$ is $V$ and its acceleration in $s$ is the Newtonian field multiplied by $R^{-2}$. Thus every fixed jet in $s$ of the potential, together with its differential in the unscaled initial data, tends to the corresponding straight-line jet as $R\to\infty$. This follows from analytic dependence near the collision-free initial point or directly by differentiating the equations.

Use $U=G\sum_{i<j}m_i m_j/|q_i-q_j|$ for the magnitude of gravitational potential energy. For the physical motion, $I'=2B_{\rm phys},\ I''=2K_{\rm phys}-2U$ and $I^{(j+2)}=2U^{(j)}$ for $j\ge1$ by energy conservation. Pull back the rows of $\mathcal J$ to the unscaled data by the invertible velocity scaling. Divide the second and third rows by $2R,2R^2$, respectively, and row $I^{(j+2)}$ by $2R^j$ for $j\ge1$. The resulting map tends in first derivatives to (1). The minor stays nonzero for large finite $R$.

The map $\mathcal J$ is real analytic and semialgebraic on centered collision-free states. In fact its entries are rational expressions with the positive square roots of squared distances. The domain is connected, since collisions remove only finitely many linear subspaces of codimension three from the centered linear space. Thus the selected minor is nonzero on an open dense set by the real analytic identity theorem. Its zero set is semialgebraic with empty interior and lies in a proper algebraic set, by writing a Boolean formula in finitely many polynomial signs and discarding identically zero polynomials. This proves the generic claim.

Where the union of the position and velocity lists spans at least a plane, the rotation action is free and a local slice is obtained by placing two independent vectors in a fixed oriented frame. The kernel at a full-rank point is precisely the infinitesimal rotations by dimension. If the lists together lie in a line, rotational symmetry about the line forces all transverse variations into the kernel, precluding full rank. This proves the local inverse assertion. To pass to observations at $D$ close distinct times, take successive divided differences of the samples. Their differentials converge uniformly as all nodes coalesce to the derivative rows divided by factorials, by the integral formula for divided differences applied to each initial-data derivative. This formula follows by iterating the fundamental theorem of calculus. The change from samples to divided differences is invertible for distinct nodes, so the same local rank follows.

## 4. The exceptional case in Saari's question

Along a constant-inertia solution the time vector belongs to the kernel. If it is an infinitesimal rotation at a single point, the centered phase vector has
$$
                  \dot q_i=\Omega\times q_i,\qquad
                  \dot v_i=\Omega\times v_i
$$
there with one fixed $\Omega$. By rotation covariance and uniqueness, rotating that phase point at the indicated constant rate solves Newton's equations for all time. Thus a nonrigid constant-inertia motion must lose rank everywhere. Indeed on any such motion $K_{\rm phys}=U=-2E_{\rm phys}>0$ by the virial identity. Each separation is at least $Gm_i m_j/U$, and the fixed inertia and kinetic energy bound all positions and velocities. Analyticity extends these identities over the maximal real interval, so the motion is complete and its closure compact. For the angular momentum $L$ the deficit $I K_{\rm phys}-|L|^2$ is nonnegative and constant. If zero, the sum of $m_i(|v_i-\Omega\times q_i|^2+(\Omega\cdot q_i)^2)$ with $\Omega=L/I$ vanishes by expansion, forcing a rigid rotation. Thus the closure of a nonrigid constant-inertia motion has the same constant levels and strictly positive deficit, and all the maximal minors vanish on it.

There is a stronger statement. Every nonrigid constant-inertia state belongs to a positive-dimensional fiber even after rotations are removed, since time evolution gives an arc in that fiber. Conversely a positive-dimensional fiber of a *short* derivative list need not consist of constant-inertia solutions. The finite determining property of a sufficiently long list is a separate result. The calculations here give a lower bound on how many state parameters the observation can detect. They give no universal upper bound on the order required to certify constancy.

## 5. A regular state with all but the last tested derivative zero

There is another route to maximal rank at the states of the [spatial construction](spatial-contact.md). Put $d=D-1=6N-10=6r+2$. We show that the even and odd controls already proved there can be augmented to give the entire observation list, including $I$ and $I^{(d)}$, at fixed masses. This is a separate argument because the high-speed proof above only gives generic rank. It does not say where the states with long contact lie.

Use the notation of that construction and $G=1$. For arbitrary $G>0$ the time substitution $s\mapsto\sqrt G\,s$ multiplies initial velocities and each derivative row by nonzero scale factors, preserving rank. Allow a relative change $z\mapsto z t$ near $t=1$ and simultaneously change $\lambda_r$ to $\lambda_r/t^2$. This preserves every physical mass since $w_r=\eta z^2\lambda_r$. The outer distance stays one. The physical initial velocities include the conversion from the time scale $(zt)^3$. Resolve all the lower even equations using the same even controls, keeping the reflection so that the odd equations vanish. The controls exist and are analytic by the invertible blocks already proved. We will use their derivative in $t$.

The normalized next coefficient has a nonzero limit **constant in $t$**. To see this, apply the same three successive implicit function arguments with $t$ as an additional parameter. At the first boundary the only effect of the relative change after the normalizations is the factor $1/t^2$ in the last weight of (4) of the spatial construction. The special-node ratio is unchanged. Thus $c_1$ and the constant $K$ in (5) of that proof are unchanged. The last weight change is absorbed by $c_r\mapsto t c_r$, allowed near one. All positive choices remain in their open ranges. The lower-weight perturbation in $\eta$ and the final one in $\epsilon$ take place at already fixed positive preceding scales, with the same $t$ parameter. Consequently the limit is valid also for the $t$ derivative, by analyticity at each of the three boundaries in its own step.

More explicitly put $B(t)=I(0)/\epsilon$ and
$$
      A(t)=\frac{I^{(d)}(0)}
                  {\epsilon^2\eta(zt)^{12-3d}}
$$
in physical time at the continued data. Take $\epsilon\to0$ first, then $\eta\to0$, then $z\to0$. In each limit the prior implicit solution is understood. Then $B\to1$ and $A\to-K\ne0$, together with their first $t$ derivatives. Indeed $I/\epsilon$ tends to the weighted sum of the squared radii, of which only the outer one remains after the second limit. The last derivative test has sign $(-1)^{2r-1}$, all preceding derivatives vanish, and $d/dt_{\rm phys}=(zt)^{-3}D$ for fixed parameters. These are the normalizations of (3)–(5) in the spatial construction.

Now allow also the Newtonian scaling $q(s)\mapsto h q(h^{-3/2}s)$ for $h$ near one. It preserves the zero lower derivatives and multiplies the inertia and its derivative of order $d$ by $h^2$ and $h^{2-3d/2}$, respectively. Divide the two outputs by the fixed factors $\epsilon$ and $\epsilon^2\eta z^{12-3d}$. Their limiting functions of $h,t$ are
$$
                h^2,\qquad -K h^{2-3d/2} t^{12-3d}.
$$
The Jacobian at $h=t=1$ is nonsingular since $K\ne0$ and $12-3d\ne0$. It remains so for sufficiently small successive positive parameters. These two directions preserve all lower zeros, and the previous construction gave independent controls for orders $1,\ldots,d-1$. Thus $\mathcal J$ has full rank at such a state. This also persists for nearby masses by the continuation at fixed derivative constraints.

In particular a regular observation state may agree with a relative equilibrium through all orders $0,\ldots,D-2$ at one time. The last derivative is necessary to distinguish these two states from their initial lists. This is consistent with local recovery, which uses the full list and only asserts uniqueness in a neighborhood.
