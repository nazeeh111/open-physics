# The local gauge average and independent star endpoints

I verified Stack+ packet ee2b24506a61dd01ab9da26bb7b8f1e799d2a929e1d2d96475b18e49d264875a in the workspace root against work/channel14/charged-star.md SHA-256 06416ad307e582fb74f5ec1b357eb1e092c7075fbd8ff8501cebd438d5fd7072. The independent endpoint comparison and Feynman–Kac steps pass. The final scalar-component subtraction needs a correction. The desired theorem follows by retaining the whole equivariant vector. Below I give a finite countertest to the scalar step, the repair and the endpoint details.

## The scalar issue

For a noninvariant scalar component $f$, the assumption $A_v f=0$ does not give $A_v|f|=|f|$. From the kernel comparison $T\ge c T_g A_v$ the immediate subtraction is $c\langle |f|,T_g A_v|f|\rangle$. Replacing this with $c\langle |f|,T_g|f|\rangle$ can fail. For example take a finite transitive orbit with averaging projection $A$, $T=T_g=(1-a)I+aA$, and $c=a$ for $0<a<1$. Then $T\ge c T_g A$ on nonnegative functions. A unit scalar $f$ with $Af=0$ and nonconstant modulus satisfies
\[
 \langle f,Tf\rangle=1-a>
        (1-a)(1-a+a\|A|f|\|^2)
            =(1-c)\langle |f|,T|f|\rangle .
\]
Thus this step requires a different test in the comparison.

For the stated theorem take the full Hilbert-valued equivariant vector $F$ in an irreducible component of the product representation. Choose a vertex $v$ where that representation has no invariant vector. Then $A_v F=0$ and $A_v|F|=|F|$ since the fiber norm is invariant. The scalar operator $T$ acts componentwise. Apply Cauchy in the fiber to the nonnegative remainder kernel $T-c T_g A_v$ to obtain
\[
   \langle F,TF\rangle
      \le \langle |F|,T |F|\rangle
                     -c\langle |F|,T_g |F|\rangle .
\]
This uses no selfadjointness of the restricted kernel. The norm chain rule gives $Q_*(|F|)\le Q_*(F)$ and the norm is a scalar test, so all good-path estimates apply to it without any dimension-dependent factor. For a reducible representation take the irreducible components separately. The nontrivial local factor may be at a different vertex for each. The same constant applies by the graph hypotheses.

Alternatively keep an arbitrary scalar condition $A_v f=0$ and lift the test to $F(x)(g)=f(g_v\cdot x)$ in $L^2(G,\dd g)$. The scalar norm of $F(x)$ is invariant under local rotations, and $A_vF=0$. The norm, form energy and semigroup pairing are unchanged by this operation after integration over $x$, by symmetry of the original form. This proves a uniform comparison for that entire scalar complement.

## Lifted edge and path restrictions

For a separate pair of endpoints on one edge, $Y_b(U)=e_b U$ gives $[Y_b,Y_c]=-Y_{[e_b,e_c]}$. The derivative of $-\operatorname{Ad}(U^{-1}) e_c$ along $Y_b$ is $\operatorname{Ad}(U^{-1})[e_b,e_c]$. Thus for $z=[e_b,e_c]$,
\[
     [X_b,X_c]+X_z=-(z,\operatorname{Ad}(U^{-1})z)\cdot\partial_p .
\]
A further bracket with $X_d$ gives $(0,\operatorname{Ad}(U^{-1})[e_d,z])\cdot\partial_p$. Since the Lie algebra is perfect, these span the right vertical directions and then also the left ones. Projecting separate endpoint variables by addition at repeated vertices gives the graph fields, including loops. An incidence is needed at each vertex to span its vertical directions.

For one edge write the free process as $U_t=V_t U_0$ with $\dd V_t=(\circ\dd W_t)V_t$. The two displacement coordinates are
\[
  -W_t,\qquad
    \operatorname{Ad}(U_0^{-1})
      \int_0^t\operatorname{Ad}(V_s^{-1})\circ\dd W_s .
\]
The second stochastic integral has zero correction on conversion to Itô, because each matching differentiation gives a bracket of a vector with itself. Its quadratic covariation matrix is $tI$. Each displacement separately is a Euclidean Brownian motion, with no independence required between the two endpoint motions on an edge. Supremum tails are uniform in $U_0$, and the tail event for their norms can be written as an event of the independent driving noises alone. Distinct edges use independent noises before weighting.

The smooth positive free density follows from the stated bracket argument, support by controls and hypoellipticity. For the positivity argument it is enough that each half-time density is continuous and has full support. By symmetry the two densities as functions of the common midpoint are positive on open dense sets, which intersect in an open set, giving a positive full-time kernel. The free stochastic flow is nonexplosive and preserves Haar times Lebesgue for each realization by translation in the group coordinate and translation in each additive coordinate with coefficients depending only on the initial group point. This also gives the symmetric realization of the divergence-free sum of squares.

A separate boundary regularity theorem for a killed process is unnecessary. Fix compact initial and terminal sets for the one-edge density, and restrict the midpoint of the free process to a fixed compact set $C$ of positive volume. The unrestricted contribution through $C$ is bounded below by a positive constant from the two half-time densities. The part leaving a larger additive ball in the first half is bounded by the supremum of the second density on $C$ and the terminal set times the uniform exit probability in the first half. The part leaving in the second half is bounded in the reverse direction by the corresponding supremum of the first density and the exit probability of the reversed free process starting at the terminal point. This reversal follows by symmetry for finite-dimensional cylinder events, then by continuity for exits. Both tails vanish uniformly as the larger radius increases. This proves a uniform positive lower bound for paths confined in the additive variables with the prescribed endpoints. The bound concerns the joint law of the edge group and both separate endpoint increments.

## Exterior evolution and the local energy bound

Assume the touching interactions are nonnegative term by term or that the sum of their sup norms or oscillations is uniformly bounded. In the latter case subtract each term's minimum so all are nonnegative. Constant shifts cancel from the normalized comparison. A bound on the sum of ordinary suprema of signed interactions alone would not give this property.

Removing the incident edges leaves the other $X$ fields acting only on the exterior, together with its original momentum coordinates. It is legitimate that some remaining vertices are isolated. The reduced bottom may be used as an infimum without assuming it is an eigenvalue. For its upper trial, convolution of a probability density $u^2$ in the neighboring momentum variables with a fixed Gaussian and taking the square root does not increase the kinetic energy. Indeed each retained $X$ commutes with constant momentum translations, and Cauchy over the Gaussian gives the bound. Differentiating the translated Gaussian instead bounds each pure neighboring momentum energy by a constant from its Fisher information. The additional quadratic potential is the Gaussian second moment and there are at most $D$ such neighbors. A fixed Gaussian in $p_v$ and independence of the new edge group variables now give bounded cost for each added field, including the sum of both endpoint actions on a loop. Approximation by positive smooth densities and cutoffs is possible on each finite system. This proves the stated uniform local estimate.

Fix the free noises of the deleted edges and their initial group values. At every exterior vertex $w$ the displacement due to these noises is a known continuous trajectory $d_w(t)$. The remaining stochastic dynamics is the reduced one. Omitting $|p_v|^2/2$ and touching potential terms increases the nonnegative kernel. The remaining quadratic potential uses $p_w+d_w(t)$. Each frozen generator is unitarily conjugate to the reduced one by constant shifts in the exterior momenta, since all kinetic coefficients depend only on group variables. Its norm over duration $h$ is at most $\exp(-h E_{\rm red})$. Step-function approximations to the known path therefore give the bound $\exp(-E_{\rm red})$ at time one. The Feynman–Kac path weights converge for each continuous sample, are bounded by one and can be integrated first against bounded compactly supported tests. Density yields the operator pairing bound. Terminal shifts at exterior vertices are isometries. The simultaneous changes of the initial star variables to their terminal values also preserve measure by the explicit triangular flow. Cauchy in those initial variables bounds the restricted contribution by the reduced norm times the unweighted tail probability. This justification does not freeze a stochastic path depending on exterior data.

For the remaining bad events put $f_0=|F|$ and $h_s=\exp[-s(H_*-E_0)]f_0$. Both the norm and the form excess of $h_s$ are bounded by the corresponding initial values. The one-vertex estimate gives $\||p_w|h_s\|_2\le C$ uniformly for every involved vertex. Thus a large initial value costs $C/R$ by a single Cauchy inequality, while insertion of $\int_0^1|p_w(t)|^2\,dt$ in the semigroup pairing costs at most $\int_0^1\||p_w|h_s\|_2\||p_w|h_{1-s}\|_2\,ds\le C$. Truncate the multiplication before applying the semigroup law and pass by monotone convergence. The corresponding tail costs $C/R^2$.

## Domination at the terminal vertex

Fix initial data and all nonincident edge paths. On good paths the exterior contributions to each neighboring momentum trajectory have $L^2$ norm at most $(1+D)R$ because the separate star increments are bounded. For each incident edge retain independent endpoint coordinates in the sense of separate variables $(U_e(1),d_{e,l},d_{e,r})$, with their joint density. A local terminal gauge acts by left or right multiplication, or conjugation for a loop. Rotate every increment at $v$ by the adjoint action and add $(\operatorname{Ad}g-I)p_v(0)$ at a single chosen incidence. This translates a variable by a vector of length at most $2R$, preserving volume. The resulting endpoint sum is exactly the rotated final momentum. Neighboring final momenta are unchanged. When both ends of one edge meet $v$, rotate both but insert the correction at only one of them.

On the source set the free density is uniformly bounded above on its compact endpoint range. On the transformed compact endpoint range the confined density is uniformly positive by the midpoint argument. All confined target paths have affected potential integral bounded by a constant depending on $R,G,D,D'$ and the chosen confinement radius. This follows from the exterior $L^2$ bound, the degree and the pointwise bound on the confined increments. The unaffected potential weight cancels. Comparing the two endpoint integrals gives the claimed domination against every nonnegative terminal test, uniformly for each gauge value and hence after averaging. This comparison uses no absolute continuity between pinned path laws with different prescribed endpoints.

Finally, for unit $F$ with excess $\eta\le1$, choose $R$ so the normalized omitted term is at most $1/(2e)$. Then the normalized good contribution is at least $1/(2e)$ and the repaired subtraction gives $\exp(-\eta)\le 1-c_R/(2e)$. This gives a constant strictly positive separation, with the trivial alternative $\eta>1$ already acceptable. Reversing momentum and convex combination handle the remaining velocities. The proof controls the charged sectors of the specified mixed Hamiltonian. No uniform gap in the gauge-neutral sector of the original Wilson theory follows.

The independent control work/dynamics-resume/star_spatial_check.py, SHA-256 7c1d4d478003a577af6675cf69490cb1086357a30c351036668000d6a6ea6017, checks 144 strict failures of the uncorrected scalar inequality and their averaged repairs, 24 rotated bracket spans and 1,944 endpoint and loop shifts each. Omitting the initial momentum correction fails 1,656 cases.
