# Local inversion of the plaquette differential

I verified Stack+ packet 05a87b52e01e47c1a370c49a86a61b012f0646255f33c964a3b8cb90fcb4f06e in work/trace-resume. The local construction and the principal triple in bianchi-plan.md, SHA-256 f93e61e801a1a811503f8fedebfde71d790fa452681a5f0b47daf6a970ea3028, pass. I checked the geometry, differential, nonvanishing and simultaneous application to twists. The propagation, change of law, and asymptotic estimates require their own verification.

## Free paths and differentiation

Let $P_{ijk}$ denote the transport from $x$ via the three indicated steps. The three factors on the left of the cube identity are exactly the three adjacent ratios of successive paths on the list $(ijk,ikj,kij,kji)$, using $P_\alpha P_\beta^{-1}$ for each ratio. Those on the right use $(ijk,jik,jki,kji)$. The unused final link of a two-step swap cancels. Each product therefore equals $P_{ijk}P_{kji}^{-1}$. This argument works in the group itself and does not require centrality of a plaquette.

Use $d(U)=\delta U\,U^{-1}$, so $d(UV)=d(U)+\operatorname{Ad}(U)d(V)$. In particular
\[
 d(G_{i,jk})=(I-\operatorname{Ad}G_{i,jk})a_i+
                    T_i f_{jk}
\]
with the forward translation included in $T_i$. The $a(x)$ terms of the two differentiated path lists give exactly the three displayed entries of the proposed linear map. The other terms are sums of translates of $f$ composed with adjoint isometries. Inversion exchanges the order of the indices of $F$ and contributes the sign and adjoint stated in the plan. These are real linear identities and therefore extend to the complexified arrays with arbitrary translation phase of modulus one on the cover. No new background matrix depends on that phase. Under a vertex gauge change all the displayed plaquette transports at $x$ transform by conjugation at $x$. Both the row and column spaces of the local matrix use four copies of the same adjoint action. Its determinant, and hence its absolute value, is invariant.

## First-order matrix and central quotients

On the indicated small exponential field the plaquette product gives $I+\epsilon\Omega_{ij}+O(\epsilon^2)$ by adding the four linear terms. Parallel transport leaves the first-order coefficient unchanged. With $r$ the missing index in $i,j,k$, multiply the row by the orientation sign of $(r,i,j,k)$. At order $\epsilon$ the block in column $i$ is $-\operatorname{ad}((*\Omega)_{ri})$, and likewise for $j,k$ by the alternating signs. The common sign does not affect invertibility.

For a compact real form of a semisimple algebra choose the compact conjugation with $\overline E_i=-F_i$, $\overline h_i=-h_i$. The sum $H$ of all positive coroots takes value two under each simple root, since its reflection in that root changes $H$ by twice the corresponding simple coroot. Each coefficient in the simple-coroot expansion is positive. Distinct simple roots have no root difference, so the stated square-root coefficients give $[e,f]=H$ and $[H,e]=2e$, $[H,f]=-2f$. The three real compact generators in the plan have cyclic bracket exactly equal to the third. Commuting with $H$ forces membership in the Cartan algebra, by regularity. Commuting there with $e$ kills all simple roots and hence gives zero. This includes a direct sum of simple factors, with one common diagonal compact triple acting on all of them.

For the left quaternion multipliers the cross terms in $A^2$ give $\sum I_k\otimes\operatorname{ad}(t_k)$ by the cyclic commutators. Consequently a vector in the kernel would lie in the kernel of the positive operator $-I\otimes\sum(\operatorname{ad}t_i)^2$. Its kernel is zero since all three infinitesimal adjoint actions are skew-adjoint and have trivial common kernel. This proves nonvanishing in a neighborhood of the identity. No global integration of the triple into an injective copy of the simply connected group is required. A central quotient has exactly the same local Lie algebra and the same exponential germ up to local isomorphism. A nonzero center of the Lie algebra itself would instead always give a null column space.

The determinant before taking absolute value is real analytic on a connected product. Nonvanishing at one configuration implies a Haar-null zero set by the real analytic zero-set theorem. With finitely many sites the complement of the union of those zero sets still has full Wilson probability. The event is independent of the twist and on it the local inequality applies simultaneously at every twist. This last implication does not require uncountable intersections of full-measure events.

## Controls

Run python3 -IB work/wilson-resume/bianchi_local_check.py, SHA-256 8cee81b933bd46b8f1353799e2c755aaa41c3baf9bed9923b04a4b6f37cd7843. The script reduces both path lists as free words for all 24 ordered triples and rejects an interchanged pair of factors in each case. It computes the quaternion identity and the full ranks 12 and 32 at Lie algebra dimensions three and eight. The latter representation is the principal real rotation action on the direct sum of the skew and imaginary traceless symmetric matrices. The actual group-level local matrices on rational Cayley rotations have the same full ranks at each of three finite parameters. Commuting rotation controls drop to ranks eight and 24 respectively. These computations test the signs and singularity issue separately from the analytic argument.

## Manuscript confirmation

I verified the linked packet 5cb3f2c84ad7f312a2e42b545238a52954b97ec16e397a1fdc8e3e7c8e22847a at work/trace-resume, bianchi-winding.tex SHA-256 0998ff12375fc92c4251e9a700b9cd565402e8161b62f98bc62eae6bef94907a. The definitions in Section 1 and the two local lemmas in Section 2 agree with the checked argument. In particular the real differential extends complex linearly, the equation after summation controls both positive matrices at all unitary twists, and the determinant before taking absolute value is the analytic function used in the zero-set step. The new restriction $N\ge\sqrt\beta$ in the example is consistent with the quoted counting exponent at $r$ comparable to $\sqrt\beta$. The local lemmas establish variation recovery without any claim of unique nonlinear recovery. The latter requires separate control of all competing stars, addressed in plaquette-inverse-plan.md.
