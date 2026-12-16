# Charged sectors, endpoint diffusion, and the neutral obstruction

I verified Stack+ packet ee2b24506a61dd01ab9da26bb7b8f1e799d2a929e1d2d96475b18e49d264875a in the project root against work/channel14/charged-star.md SHA-256 06416ad307e582fb74f5ec1b357eb1e092c7075fbd8ff8501cebd438d5fd7072. The model, scope and comparison mechanisms have the following requirements. I found a substantive distinction between the vector and scalar uses of group averaging. The lead has incorporated the vector version in the subsequent local-neutral.md. The graph Hamiltonian describes a compact transverse field with one Lie algebra coordinate per vertex and its covariant gradients. It does not coincide with a Wilson theory at arbitrary four-dimensional cutoff.

## Endpoint diffusion and positive comparison

For a single edge with separate endpoint momenta let \(Y_b\) generate multiplication by \(\exp(t e_b)\) on the left and \(X_b=Y_b-B_b\). These are right-invariant base derivatives, so \([Y_b,Y_c]=-Y_{[e_b,e_c]}\). With \(z=[e_b,e_c]\), one obtains
\[
 [X_b,X_c]+X_z=-(z,\operatorname{Ad}(U^{-1})z)\cdot\partial_p .
\]
The next bracket isolates the second endpoint. Perfectness gives both vertical spaces, hence the full bracket condition. Identifying endpoint increments by summing them gives the loop case. The lifted fields on different edges commute before adding the potential. In the Stratonovich equation each separate additive increment is a Brownian martingale with identity covariance up to the overall diffusion scale, since the transport matrix is orthogonal and its derivative along the matching \(Y_b\) vanishes. The target increment length and the uniform path bound do not depend on the starting matrix.

A bounded positive lower bound on compact endpoint sets still holds when restricting the additive paths to a sufficiently large ball. For the unrestricted smooth positive heat kernel at time one half, symmetry and semigroup Cauchy bound off-diagonal values by diagonal ones of that same time. The diagonal supremum is finite since the additive coordinates are translation invariant and \(G\) compact. A bad path exiting the large ball either exits in the first half or has the reversed path exit in its first half. The first half costs at most its unconditional exit probability times the bounded kernel of the remaining half. The second half has the same bound by symmetry under path reversal, starting at the specified terminal point. The resulting uniform bound tends to zero for endpoints in a fixed compact by the Brownian martingale tails. Subtract this from the strictly positive minimum of the unrestricted kernel at time one. This argument avoids a boundary regularity assumption on killed kernels.

For fixed paths on the remaining graph, the separate star endpoint variables have the product reference measure indicated in the plan. A fixed final gauge at \(v\) rotates the corresponding endpoint contributions and translates one of them by \(\operatorname{Ad}(g)p_v(0)-p_v(0)\). The combined map is measure preserving and bounded on the stated compact, even for a loop by using its two endpoint contributions before summing. The subtracted exterior neighbor paths already have bounded squared-time integrals on the original good event. For all target paths of bounded increments the affected potential action is then bounded by a constant depending only on that radius, degree, and the total interaction bound. The other potentials cancel in the comparison. This is a positivity comparison of kernels on nonnegative inputs.

For the subtraction step take the entire equivariant vector \(F\) in a nontrivial irreducible factor at \(v\). Indeed \(A_v F=0\) whereas \(A_v|F|=|F|\) holds for its **vector norm** by unitarity. A single real scalar component of \(F\) need not have invariant absolute value. For the nonnegative residual kernel \(S=T-c_R T_g A_v\),
\[
 \Re\langle F,T F\rangle
   =\Re\langle F,S F\rangle
   \le \langle |F|, T|F|\rangle
                 -c_R\langle |F|,T_g|F|\rangle .
\]
The vector form estimates and moment estimates apply by summing components before taking the norm contraction. For arbitrary unitary representations decompose into irreducible factors. A trivial factor need not be treated because the hypothesis excludes fixed vectors. No statement about the ground orthogonal complement in the trivial representation follows.

## A translation-invariant long-range example

Take \(G=\mathrm{SU}(2)\), a periodic connected \(d\)-dimensional spatial graph with \(M=H^d\) vertices, ordinary nearest-neighbor edges and a loop at each vertex. Write \(s_x=\operatorname{Tr}(U_x)/2\) for its loop. For any nontrivial character \(\chi\) set
\[
 m=\frac1M\sum_x\chi(x)s_x,\qquad
 V=\frac{\lambda}{M}\sum_{x,y}
 (1-\Re(\chi(x)\overline{\chi(y)})s_x s_y)
                =\lambda M(1-|m|^2).
\]
All terms are smooth, nonnegative and gauge invariant, and the sum of suprema of terms touching any vertex is at most \(4\lambda\). Interactions are allowed to be long range under this hypothesis. Choose a normalized product test with loop supports close to the central signs of \(\Re\chi(x)\), a constant on each connecting link, and fixed Gaussians on the scalar coordinates. The noninteracting costs, including scalar gradients across ordinary links, are \(O(M)\). On its support \(\Re m\ge (1-\epsilon)M^{-1}\sum|\Re\chi(x)|\ge (1-\epsilon)/2\) by the second moment of the real character part. Thus for fixed sufficiently large \(\lambda\) the ground energy is at most \(\lambda M(1-c)\) for a fixed \(c>0\). Nonnegativity gives \(\langle |m|^2\rangle_{\psi^2}\ge c\) for the normalized scalar ground \(\psi\).

The positive simple ground is gauge and translation invariant. Thus \(m\psi\) is an orthogonal singlet with nonzero translation character. Its Rayleigh excess is at most \(C/M\) by the exact ground-state identity and \(\sum|\nabla m|^2\le C/M\). The latter uses only one derivative per loop. For \(d\ge2\) this is smaller than the lattice scale \(1/H\) even at the first nonzero momentum. This rules out deriving a neutral momentum estimate from charged-sector strictness and bounded interaction sums alone.

## A strictly local bounded-degree graph example

Let \(D_0=128\). Use oriented edges \(x\to\pi_j(x)\), \(1\le j\le D_0\), for permutations of \(M\) vertices, and one distinguished loop at each vertex. Some such graph has an edge from each \(A\) to each disjoint \(B\) whenever both cardinalities are at least \(M/8\). Indeed a fixed pair is missed by \(D_0\) independent uniform permutations with probability at most \(\exp(-D_0M/64)\). There are at most \(3^M\) pairs. If desired add an ordinary cycle for connectivity, retaining a fixed degree bound.

Put \(m=M^{-1}\sum s_x\), and let \(V=(\lambda/D_0)\sum_{j,x}(1-s_xs_{\pi_j(x)})\). If \(|m|\le1/2\) and the mean square of the \(s_x\) is at most \(7/8\), then \(V\ge\lambda M/8\) by the arithmetic mean of the two endpoint squares. Otherwise the positive and negative sign sets each have size at least \(3M/16\), since the sum of absolute values is at least the sum of squares. At least \(M/16\) directed edges go from positive to negative, as follows by removing their origins and applying the defining property of the graph. Therefore \(V\ge\lambda M/(16D_0)\) on the whole region \(|m|\le1/2\). A trial supported near the positive center on each loop gives ground energy at most \(\lambda M/(32D_0)\) for fixed large \(\lambda\), choosing the loop support first. It follows that \(\langle m^2\rangle_{\psi^2}\ge1/8\). The simultaneous center flip of all loops leaves every term invariant, since the center acts trivially in the adjoint representation, and changes the sign of \(m\). The same ground-state comparison gives an orthogonal singlet with excess \(O(1/M)\).

In fact \(1-s_xs_y\) is the average of two Wilson word costs. If \(B=U_{xy}U_yU_{xy}^{-1}\), the \(\mathrm{SU}(2)\) identity \(B+B^{-1}=\operatorname{Tr}(B)I\) gives
\[
           1-s_xs_y=\tfrac12\{w(U_x B)+w(U_x B^{-1})\}.
\]
Both words use the connecting link twice. The nearest-neighbor translation-invariant obstruction on ordinary tori studied separately in local-neutral.md is stronger in geometry.

## Checks

The control work/trace-resume/star_hodge_check.py SHA-256 8a0aedbf98ee74bc4a3bb1088b4726ada0646e775bf14a136659883917df8115 checks 13,824 Wilson word identities in the binary tetrahedral group, 38,104 small-set neighborhood tests and 434 nontrivial-character trial estimates. Dropping the opposite-orientation average fails in 11,040 cases. These controls do not assert a physical spectrum for the infinite-volume theory.
