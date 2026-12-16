# Resolution independence and opposite-slice comparison

I checked §§3–4 of work/dynamics-resume/residual-information.tex at SHA-256 90b168f196a833ee825afd49b6cdf294639a71b68edb6e40a56f8f8e2d38d6da. Stack+ packet 683cac603e1b1d70c02dec6dd359c74257aed978bf2e6d3ba7a965429dd51f9e verified current. Both sections pass under the stated inputs. The posterior-distance estimate used as a hypothesis is my own earlier result, reviewed separately. This review checks its use, without reestablishing it.

## Resolution

A fixed spatial widening changes the number of slab observations by order n². Conditioning throughout is on disjoint data, so the upper and lower conditional density bounds control the entropy differences uniformly. This includes the conditioning on the entire coarse exterior. The forward neighborhoods have strictly positive separation because of the unused width between k and 3k. Their conditional product property permits data processing in the asserted direction.

In reverse, adding the two coarse lists and expanding first in J and then in K gives exactly the two additional terms in the chain inequality. The first posterior bound uses all missing coarse coordinates, of which K is a subset. The second uses the exterior V as the fine observation list and J as a subset of the missing coarse coordinates. The sum over V is finite because the number of links at exterior depth l is bounded by C_i(n+k+l+1)³ and the exponential controls both depth and k. In applying the infinite-list assertion one must keep the prescribed coarse conditioning field fixed, which the proof does. Taking n to infinity first eliminates the spatial modification, and sending k to infinity next removes the additive errors at each individual resolution. Taking the supremum over w last gives the exact equality.

## Opposite information

In a fixed n-box write Z for the slab, J for the collar, and V for the remote exterior. The step needed in the upper proof is
\[
 I(Z;V\mid J)\le I(V_r(A_n);V\mid J).
\]
On the right J is precisely the full complement required by the collar hypothesis. This is implicit in the chain-rule sentence and worth making explicit. Conditioning on the unobserved points of the box instead can decrease the information and would not give the desired bound. Complete boxes on the spatial fundamental cube have identical marginals by translation symmetry. For fixed n and k the collar and the box fit without wrapping for large P. The fixed-list variation convergence controls the three entropies by the uniform bounds on their densities. Hence after the two regulator limits the order of removing k and n is justified.

The full bare opposite-slice density is the square of the nonnegative half-period transfer kernel divided by its squared Hilbert–Schmidt norm. Its affinity with the product of its equal marginals is bounded by the operator norm divided by the Hilbert–Schmidt norm because the square root of the marginal has unit norm. Jensen gives the inequality in the required direction, log W(P)≤I. The opposite spatial slices are contained in the two positive-width slabs even on the finest grid. The posterior terms in each descent use separation at least w_i in physical units for P>8w, with no registration problem at the half-open endpoints. For M=a_r/a_i and j=i−r we have M³/8^j≥M and u_i=M/2^j≥(3/2)^j. This pays for the spatial multiplicity of links after division by P³. The power 1/48 controls b_i^{30}/b_r^{30} by u_i^{5/8} and b_i^{12}/b_r^{12} by u_i^{1/4}. The remaining stretched exponential is summable, uniformly in the terminal level, with the indicated decay as w tends to infinity. The proof uses the posterior estimate only on the original tori in this descent.

## Discriminating control

Run python3 work/trace-resume/residual_opposite_audit.py at SHA-256 2f48307b63af609558fe5c67b1ac1dc95bada3c630a4032a7e9a8cb239575b50. There are 164 exact affinity controls, 50 strict entropy comparisons and 1,092 exact resolution-width checks. An additional 36 positive laws on a hidden interior bit and two noisy readings have conditionally independent readings given that bit but strictly dependent readings after it is marginalized. They distinguish the enlargement used above from wrongly imposing extra conditioning.


## Noisy parity and the collar clarification

The revised packet 7c6cb618b51db83a39bb9faafda036fddb9e1af0c34bfcfc00dbeb21c9e2e8d5 verified current at source SHA-256 95a953afa9ab42b46a2c4d04f4b00b22487a4d8801f9447eb5d98861600c2770. The new noisy parity proposition and the explicit conditional enlargement in §4.1 pass.

Each factor for one noisy edge involves only sites at mutual maximum distance one. On conditioning the complement of a finite list, a finite exterior containing this neighborhood suffices to cancel all factors external to the list. The remaining factors are positive and number at most a constant times the list size. For conditional independence of distant lists one can use a finite first list and its local conditional law, which has no dependence on the distant second list. The noise and true signs are independent inputs, proving unconditional finite-range dependence as well.

The unobserved minus-w-minus-one layer can be globally flipped without changing any observed slab coordinates. This is enough for independence of the target sign from the observed lexicographic past. Conversely a square on the plane at first spatial coordinate −1 is entirely available in the past for the observed edge data. Its true boundary labels at the earlier layer are measurable in the remote exterior. On an incorrect minimizing assignment the filled component containing the center has a connected complement containing the square boundary. Every edge on its cut has one incorrect and one correct endpoint. An incorrect outer endpoint would have joined the original component. A filled hole has no edge to the outside component. Reversal on the filled component makes the mismatch count on the cut equal to the number of corrupted edges, interchanging it with the number of uncorrupted ones. Optimality gives the half-error condition even for ties.

Extend the exterior to the entire plane. The dual of the finite cut has even degrees. Any simple cycle in it already gives a nonempty separating cut by planarity, and minimality of the original cut follows from connectivity of each side. This proves the claimed single-cycle description, including possible initial corner contacts. The ray count and independent edge error bound give the required lower correlation with a measurable sign estimator, uniformly in the remote distance. The reverse martingale therefore gives strict inclusion, without implying any excess of information per spatial volume. Removing a fixed spatial edge strip leaves independence from the full exterior for large boxes, so the strip cost indeed gives zero density.

Run python3 work/trace-resume/residual_parity_audit.py at SHA-256 529fa053b34a6bd5b7e5ee264bade99b0361060c33b52b4925e441be5ca6dc00. It checks 256 finite wrong-center patterns and threshold ties, a separate hole example, 16 global-flip controls, and the exact upper contour cost 25191/1929757812500.
