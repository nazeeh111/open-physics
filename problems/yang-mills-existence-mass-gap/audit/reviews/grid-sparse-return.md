# Applied sparse counts and the grid frame

I verified Stack+ packet 4b75cec64c5a7728a7d87df291af05dc7fb6c71634f5defc6eb4e25769a8319f against work/trace-resume/replica-grid.md SHA-256 6d09276b6ce44de3daaf7a6c9366cabda14341f7eed1c5c5bb17c2363934ee8c. Section 2 passes given the deterministic initial grid construction. The former Abel and coupled second norm arguments are checked in harmonic-gauge-return.md and convex-frame-return.md. I also checked the interfaces to the logarithmic powers in Section 3.

## Probability and temporal limit

There are at most $C q^2$ initial types plus $C n^3$ later types including time positions. For a common type in k windows the marks are distinct. The product coloring on four circles with spacing $4q+4$ for distinct same-color coordinates uses at most $C q^4\le C\beta^3$ colors. It is enough to use the actual temporal period of the long trace and let that period tend to infinity at fixed field parameters. Rectangles at cyclic seams still obey the spacing assumptions of the joint estimate. Since the longer side s gives the cost $s/\beta$, the threshold $b\sqrt s$ produces exponent $c C_*^2 L$ per mark. Choosing $C_*$ sufficiently large absorbs the factor $C$ per mark and gives $\beta^{-100}$ even for dyadic lengths near q.

For a color class with N possible starts, the expansion of $\exp(L\,\#\text{violations})$ over its subsets gives a bound $\exp(CN\beta^{-99})$. The expansion needs only joint estimates for specified subsets. Taking Hölder over the colors costs a factor $C\beta^3$ in the reciprocal exponential parameter. The log prefactor is bounded by $C kD\beta^{-99}$ even before this saving. Chernoff for $kD\beta^{-32}$ violations thus has rate at least $c kD\beta^{-35}$. If every window fails, the pigeonhole selection of a type and replica loses at most $C\beta^2$ in this exponent. The factor $2^k$ for selecting a sublist and the polynomial number of choices of types are absorbed since $D\ge c\beta^{126}$. No product independence across windows is asserted.

For the alternating trace of the failure kernel and its adjoint, retain only the forward failures. The intervening n steps keep closed intervals vertex-disjoint even at the periodic wrap. Taking roots gives the indicated norm at fixed $\beta,H$ and then the unrestricted comparison on arbitrary endpoint bridges uses two positive untested margins. The one-step normalized kernel is between $\exp(\pm C\beta D)$ by the bounded total action and its scalar normalization. The positive top function has comparable ratios by its integral equation. Thus the same order holds for all powers by integrating against that function. The outer cost $C\beta D$ is dominated by sufficiently many candidates at the asserted $C\beta^{38}$, giving a total required time bounded by $C\beta^{39}$.

## Exception sets

Use boxes with $R+1$ vertices per direction and disjoint vertex sets, where $R=q\lfloor\beta^8/q\rfloor\sim\beta^8$. The discarded remainder occupies $O(R/H)=O(\beta^{-34})$ of the torus. A violation at a prescribed time, type and spatial start discards at most $C R^3$ vertices. The union over all types discards $C D\beta^{-32+2+24}=C D\beta^{-6}$. The control on internal rectangles of a retained box follows from the tests for positive axes by choosing the lower corner and using conjugation and inversion for other orientations. No test across a discarded box is required. This conclusion would fail if one used the original counts after multiplying every discarded vertex by a full propagation volume.

The margin $C n\beta$ on every good box has fraction $C n\beta/R=O(\beta^{-13/2})$, sufficient for the initial and later filters. Conditional noise exceptional sets expanded by the same radius cost at most
\[
 C D\beta^{-20} n\log(2n)(n\beta)^3
                   \le C D\beta^{-15}\log(2\beta).
\]
Thus the spatial exceptional count is at most $C D\beta^{-6}$ on each layer. The whole setup, including the determination of which boxes to discard, may depend on the original gauge-invariant window tests. For a gauge chosen only from the initial slice one can instead discard boxes for the initial violations alone when choosing it, and count the additional bad boxes from later tests only in the proof. This makes the required initial endpoint rule independent of the later raw variables. Use the countable first-success gauge on each initially retained box and any fixed gauge on the rest. The later proof needs the deterministic properties only in boxes retaining all tests.

## Shell induction

On every retained neighborhood the deterministic bound gives the normalized straight average at scale s at most $C b/\sqrt s$. Dividing by that multiplier on each piece, including the low piece of scale n, is bounded in rescaled derivatives by the earlier sine quotient argument. The propagated initial term is therefore pointwise at most $C b/\sqrt s$ on the retained neighborhoods. The finite convolution tails outside radius $\beta$ are negligible after choosing sufficient derivatives since $s\le n\ll\beta$ and the global log and source bounds are polynomial or logarithmic. For the source, the crude current bound $C L B$ includes the temporal feedback and the previous spatial log. Summing the shell estimates over dyadic s costs at most
\[
     C b\sum s^{-1/2}+ C L^2 B^2\sum s
                    \le C' b+C' n L^2 B^2 .
\]
Here $n b L^2=O(L^{-3/2})$, so choose $C_1$ after the shell constants and then $\beta$ sufficiently large. This closes the spatial bound at B. The temporal bound $C B L$ follows from the smooth feedback with global logarithmic kernel norm. In the second norm proof a fixed rectangle sees at most $C s\beta^{-6}$ exceptional fraction and each full prefix is bounded by $C s$ trivially. Their total cost $C s^{3/2}\beta^{-3}$ is $o(b\sqrt s)$, uniformly up to n. The replacement error from $v-\xi-Fa$ on this set is $O(L\beta^{-3})$ per layer, still negligible after multiplication by $\sqrt n$. Consequently the previous closed inequalities for X and Y apply since $n B L^2=o(1)$.

For the Hessian argument $n M L^2=O(L^{-1/2})$ and $n^2 M^2 L^4=O(L^{-1})$. The three log cost terms after multiplication by $\beta D$ are of order $D\beta^{-1}L^9$, $D\beta^{-1}L^{15/2}$ and $D\beta^{-1}L^9$. The exception cost $C D n\beta^{-2}$ is negligible as claimed. This finite comparison does not become a uniform physical estimate when the lattice spacing is removed.

The shared finite control work/dynamics-resume/grid_gradient_check.py SHA-256 e11fae351c0311c4615a6d40b0afeb64b2648981f33e8387c0ff40e766b10227 checks 32 sparse schedules and the three logarithmic terms in the grid result, 729 Lie gradients and 2,496 noncommuting homogeneous rescalings, and 9,344 twist commutators with 2,496 failures on reversing the phase sign. The checks isolate finite identities and powers for the three reviews. They do not establish the analytic estimates.
