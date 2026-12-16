# Inverse plaquettes and a sharp topological bound

I verified Stack+ packet 1871efffb2058c2c72c15ea007618d6e3614b1a475d5ebeca23b8aa226990f59 in work/wilson-resume. For plaquette-inverse-plan.md at SHA-256 4ece0b91e9d2392893aade8a43de813acd3d67731fd16f632d3cb0627fcb738d the full fiber, area formula and conditional independence argument pass under the stated local inversion. The following improvement is due to the block dynamics specialist.

For completeness, typical fibers consist of any one solution multiplied by all closed central one-cochains. Exact one-cochains have order $|Z|^{V-1}$ because the kernel of the vertex coboundary consists of the constant functions. Each of the four periods has an independent representative given by a constant central element on the links crossing one coordinate seam. After removing the periods, a flat one-cochain is a coboundary by path integration, using elementary square moves on the cover. This gives exactly $|Z|^{V+3}$. Right translations by these cochains are isometries preserving the plaquette map, hence the area Jacobian is constant on the fiber. Using the ordinary normalization of Hausdorff measure for Riemannian volume, the area formula gives the claimed factor $\mathrm{vol}(G)^{-4V}|Z|^{V+3}$. The exceptional domain maps to a null set for the target Hausdorff measure in dimension $4dV$ by Lipschitzness. Full rank on the complement and the same area formula exclude a positive-measure regular preimage of a target exceptional null set.

## Sharpening the cut information bound

Use additive coordinates in $Z$ and choose a perfect bicharacter $\chi:Z\times Z\to\mathbb T$, for example the product of $\exp(2\pi i ab/n)$ over cyclic factors. For a central two-cocycle $\alpha$ let $p(\alpha)\in Z^6$ denote its coordinate periods. These are the sums over coordinate two-tori and are independent of the complementary coordinates by the cube identities. Let $A^+,C^+$ be the radius-four neighborhoods used for the central faces. Put
\[
 L_D=\{p(\alpha):\delta\alpha=0,\ \operatorname{supp}\alpha\subseteq D\},
 \qquad K=L_{A^+}\cap L_{C^+}.
\]
Fix the exterior labels $W_0$. Any two compatible fillings of the two unknown regions differ on the central faces by a two-cocycle supported on their union, with zero total periods. Its restrictions to the two regions, extended by zero, are separately cocycles because no cube meets both. The two period vectors are opposites. Consequently the six partial periods from $A^+$ vary, conditionally on $W_0$, inside one coset of $K$. This argument uses only compatible fillings and also applies almost surely after further conditioning on $F_B$. No independence of the fillings has been used in this support bound.

For $i<j$ let $k<l$ be the complementary pair and write $\varepsilon_{ijkl}$ for the sign of the permutation. On $Z^6$ define the perfect pairing
\[
 B(a,b)=\prod_{i<j}\chi(a_{ij},b_{kl})^{\varepsilon_{ijkl}} .
\]
For two cocycles it obeys the cellular formula
\[
 B(p(\alpha),p(\gamma))=
 \prod_x\prod_{i<j}
 \chi\big(\alpha_{ij}(x),\gamma_{kl}(x+e_i+e_j)\big)^{\varepsilon_{ijkl}}.
\]
Indeed changing $\alpha$ by $\delta c$ leaves the right side unchanged. In the factors involving $c_j$, write $\partial_i c_j(x)=c_j(x+e_i)-c_j(x)$ and shift the summation variable in the first term. The coefficient paired with $c_j(x)$ becomes
$-\sum_{i\ne j}\varepsilon_{ijkl}\partial_i\gamma_{kl}(x+e_j)$,
where $k<l$ complement $i,j$. This is the signed complementary cube sum, hence zero. Replace $\alpha$ by the representative $\alpha_{ij}(x)=p(\alpha)_{ij}\mathbf1_{\{x_i=x_j=0\}}$, using exactness at zero periods. The remaining product on each parallel coordinate two-torus is exactly the left side, proving the formula.

The two faces in any displayed factor belong to the same four-cell. Since no four-cell meets both $A^+$ and $C^+$, one has $B(L_{A^+},L_{C^+})=1$, in particular $K\subseteq K^\perp$. By character orthogonality $|K||K^\perp|=|Z|^6$ and hence $|K|\le|Z|^3$. For the entropy estimate let $J_A$ denote the partial periods. Conditional on $(W_0,J_A)$ the law of the two regions is a product because all local constraints and weights and each remaining global period condition factor. Revealing $F_B$ adds functions of the two sides separately with $W_0$ fixed, preserving this independence. Since $W_0$ is recoverable from $F_B$ and $J_A$ has conditional support of size at most $|K|$,
\[
 I(F_A;F_C\mid F_B)\le H(J_A\mid F_B)\le\log |K|\le3\log|Z|.
\]
The bound vanishes whenever one side can be avoided by all six period representatives.

## Equality in the bound

Let the first period be at least $22$ and choose $l$ at distance greater than $10$ from zero on that circle. Take $A,C$ to be all faces with base sites respectively on $x_1=0$ and $x_1=l$. For $j=2,3,4$ use the coordinate $1j$ torus with the remaining coordinates zero. The triple $J_A$ of partial $1j$ periods in the slab $\mathrm{dist}(x_1,0)\le4$ is determined by $(F_A,F_B)$ because the radius-four reads avoid $C$. The analogous triple $J_C$ is determined by $(F_C,F_B)$. Their sum is known from $F_B$, by zero full periods and recovery outside the two enlarged slabs. Thus $J_A$ is a common variable given $F_B$.

At $\beta=0$ multiply the original links by the central one-cochain
\[
 c_1(x)=0,\qquad c_j(x)=u_j\,\mathbf1_{\{1\le x_1\le l\}}\mathbf1_{\{x_j=0\}}
       \quad(j=2,3,4),
\]
with arbitrary $u_j\in Z$. This preserves product Haar and the quotient links. The only nonzero coboundary components are
$(\delta c)_{1j}(x)=u_j(\mathbf1_{\{x_1=0\}}-\mathbf1_{\{x_1=l\}})\mathbf1_{\{x_j=0\}}$.
It preserves $F_B$ and translates $J_A$ by the arbitrary triple $u$. Consequently $J_A$ is uniform given $F_B$, and
$I(F_A;F_C\mid F_B)\ge H(J_A\mid F_B)=3\log|Z|$.
This proves sharpness over the stated class, regardless of the choice of section.

For the strengthened radius-two inverse, replace the radius four for central faces by three throughout, and replace the separation threshold ten by eight. The slab example then applies for first period at least 18. The same proof works because the enlarged regions are still at distance at least three. The independent script work/dynamics-resume/plaquette_entropy_audit.py at SHA-256 b9e7b53a664c16fd0599853843cb1871b08f4a00b4871677b2c7330a74ca2395 checks 81 cellular product identities over nine cyclic groups with 65 failures after omitting the offset. On the small binary test complexes the period ranks are three on either slab and six on the full complex for both radii. On the full $18\times12^3$ geometry it checks all 186,624 oriented face values with 864 nontrivial shifts.

**Manuscript.** I verified linked packet edb5b37aa37692ec8306a3b3cb793e966bfa57ba6f8476cc728a3f8d29364e15 and checked Sections 5–6 of work/wilson-resume/plaquette-inverse.tex at SHA-256 e96be987dbcbe7e3d8f8155d52c4e7dab6be74954fc29c444e4e1e843b345af6. They pass under the radius-two inverse proved earlier in the manuscript. The basis for each subdivided circle splits off the contractible summands over the integers, so the product cochain conclusion applies to all finite abelian centers. The area factors, three-step central neighborhoods, partial-period cosets, offset in the cellular pairing, conditional chain rule and equality construction all match the checked statements above. The new separation greater than eight is sufficient.
