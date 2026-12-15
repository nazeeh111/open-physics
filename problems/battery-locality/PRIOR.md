# Scope and source review

Reviewed on 14 December 2026. This record describes the evidence located at the time. It does not establish priority over unknown or unpublished work.

## Which question

The [Open Quantum Problems proposal PO4](https://openquantumproblems.com/np/PO4) asks for the growth of the instantaneous commutator norm divided by the effective battery support of a charging term, the largest battery load through a site, and the operator norm of the complete charger. The [local statement](../../RESEARCH_PLAN.md#p3) is P3. The [Formal Conjectures file numbered 4](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OpenQuantumProblems/4.lean) concerns catalytic majorization. Results on entanglement depth over a charging trajectory answer another question.

The two public repository branches at the initial check were [main at 7e8d828](https://github.com/nazeeh111/open-physics/tree/7e8d828b5592cda2830c71e5b5585143de89e565) and [codex/dec14-upgrade at b5c0c84](https://github.com/nazeeh111/open-physics/tree/b5c0c8484310c4bd7384cab49ad54afcc71c25d2). Both carried the statement as a research target. The later [main revision 6998ec1](https://github.com/nazeeh111/open-physics/tree/6998ec1aebfef48cd4eacf536a54d67cb3619d4a) still listed it in the queue. Searches used the title, the Mathew identifier, the normalization and the local-Hamiltonian commutator problem as well as the catalogue labels.

## What was available

- [Kuwahara, Theorem 2.1](https://arxiv.org/pdf/1509.00521#page=4) has coefficient $6gk^2$ multiplying $q/k$, giving $6gkq$. The theorem applies to a sum of local terms with the norm taken on the whole sum. The proof of the $2k$ comparison in Section 2 of the preprint works directly with battery sites and arbitrary auxiliary operators.
- [Mathew, Eqs. (5), (8)–(10), (21)–(27) and (35)](https://arxiv.org/pdf/2609.06104v1#page=2) gives the commuting coefficient $2$ and the complete-graph example. The [supplement, Eqs. (49)–(58)](https://arxiv.org/pdf/2609.06104v1#page=7) retains the weaker coefficient $6$ after a spectral-band estimate. The effective support in (56) may omit battery sites of zero load, which only strengthens the estimate. The [star computation, Eqs. (68)–(87)](https://arxiv.org/pdf/2609.06104v1#page=10) uses a perfect matching on an even number of vertices. The conversion to $F$ is given explicitly in Section 2.2 of the present paper.
- [Wang's manuscript at 96660ab](https://github.com/vexpaer/justsomepaper/blob/96660ab7ce6bb0fe7b3a596ee1e30bcb54357fb9/papers/po4-battery-locality-partial-bounds/PO4_Battery_Locality_Manuscript.md) and [the catalogue assessment of issue 124](https://github.com/jpbruneton/open_quantum_problems/issues/124) describe two square-root results. The first assumes pairwise anticommutation, the second a total-weight restriction including intersecting supports, with $q=1$. The same manuscript gives the general linear estimate $2(k-1+1/k)$ via the [weighted matching theorem of Füredi, Kahn and Seymour](https://doi.org/10.1007/BF01303202). Its commuting argument uses an interpolation formula. Section 2.1 rederives the formula and explains both linear estimates. Only the weighted matching refinement uses that external combinatorial theorem.
- [Romero, Chen and Ban](https://arxiv.org/html/2610.28614v1) study dependence on the collection of noncommuting terms and on participation, with free-fermionic examples. Their parameters do not give the unrestricted square-root converse in this normalization.

## Ingredients and new step

[Mann and Helmuth, Appendix A](https://arxiv.org/pdf/2004.11568#page=4) group the Taylor series by disjoint connected components. [Kim, Yang and Lee, Section 3.2](https://arxiv.org/pdf/2611.26626#page=10) give an operator expansion before applying functionals. The preprint rederives that expansion and bounds its local weights directly from the supplied site loads.

The uniform converse uses extra structure. Resolving the connected operators into projections and a scalar remainder gives coefficients that decrease under inclusion after a controlled rescaling. The nested vectors implement this rescaling in an isometry. The flag matrices are projections on the real axis and triangular at the imaginary argument. Disjointness limits the numerator degree. A scalar Schwarz estimate controls all denominator factors, including a label meeting several charged sites. The resulting disk estimate has no dependence on the number of sites, the auxiliary dimension or the sum of charger term norms.

I found no earlier proof of the unrestricted asymptotic conclusion among the sources checked.
