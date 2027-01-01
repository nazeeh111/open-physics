# From an experimental bond average to distillable entanglement

A crystal contains $M$ disjoint pairs of spin halves. They need not have identical states, and different pairs can be entangled with each other or with other parts of the crystal. Only the average over the specified matching is required. This inference uses the expectation of a spin scalar, so a spin-rotation assumption is unnecessary after the average has been identified. Its experimental extraction may need extra assumptions.

Write $y=-\overline{\langle{\bf S}_i\cdot{\bf S}_j\rangle}$. The singlet projector is $I/4-{\bf S}_i\cdot{\bf S}_j$. A separable pair has singlet probability at most $1/2$. From a lower bound $y_*$ we get

$$ \overline f\ge 1/4+y_*,\qquad
  \text{fraction of entangled pair marginals}\ge\max(0,2y_*-1/2). $$

For $1/4\le y_*\le3/4$ both inequalities can be attained with a suitable mixture of singlets and separable antiparallel spins on different bonds, up to finite size rounding. In the interval $-1/4\le y_*\le1/4$ twirling a pair of product spins at the appropriate angle attains both. This count refers to the actual reduced states. It also gives a lower bound on average two-qubit concurrence, since $C\ge 2 f-1$. A cut carrying fraction $\eta>0$ of the matching has mean singlet probability across the cut at least

$$ f_*=\max\{0,1-(3/4-y_*)/\eta\}. $$

This bound allows every uncut pair to be a singlet. It holds simultaneously for **every** such cut even if the assignment of the strongest pairs is entirely unknown. In particular a cut may be an interpenetrating bipartition through the unit cells, not a single macroscopic plane. A single plane may intersect far too few dimers to conclude anything.

## Protocol and quantifiers

Assume local quantum operations inside each side, classical communication between sides, and independent copies of the whole finite specimen. Discard all but the endpoints of cut pairs. In each copy randomly permute the pairs by matching the same permutation on both sides. Across copies draw the permutations independently. Every output slot now has identical two-qubit marginals across copies. Twirl each pair by the same random spin rotation on its two ends. This makes the state Bell diagonal with probabilities $(f,p,p,p)$, $p=(1-f)/3$.

For a lower bound on distillable entanglement one may further reduce the singlet weight to the certified $f_*>1/2$ by mixing in a maximally mixed pair. This reduction exists for each compatible state. As in standard distillation the state may be learned asymptotically from a vanishing fraction of copies. The statement is about the capacity of a state, not about the experimental ability to address the spins.

For each slot apply the following two-way recurrence independently across copies. Relabel the Bell states by local unitaries, keeping the largest probability first. Choose a partner for it so the two probabilities with agreed bit label zero are $a,b$ and the others $c,d$. In a block of $k$ copies apply bilateral controlled-NOT gates from one source to the other $k-1$ targets. Measure the targets and retain the source when the bit labels all agree. The phase label on the source becomes the parity of the phase labels. Thus the four unnormalized weights are
$$
\frac{(a+b)^k\pm(a-b)^k}{2},\qquad
\frac{(c+d)^k\pm(c-d)^k}{2}.
$$
Their sum is the success probability $P$. Renormalize, sort and multiply the rate by $P/k$. After the last round apply Bell-diagonal hashing at asymptotic rate $\max(0,1-H_2)$, where $H_2$ is the base-two Shannon entropy of the four probabilities. These are standard distillation ingredients from [Bennett et al.](https://arxiv.org/abs/quant-ph/9511027) and [Bennett, DiVincenzo, Smolin and Wootters](https://arxiv.org/abs/quant-ph/9604024).

Although slots within one copy can be correlated, the composition of the separate deterministic protocols, including a replacement output on failure, gives the same marginal fidelities as separate runs. Choose fixed output sizes just below the asymptotic rates. The projectors testing the prescribed Bell outputs on distinct slots commute. The joint failure probability is at most the sum of the individual failures. Take the number of copies to infinity **at fixed finite $M$ first**. The total rate per original pair is therefore at least $\eta$ times the one-slot rate. There is no assumption of independent dimers inside a specimen, and this does not exhibit simultaneous distillation across different cuts.

## Search versus certificate

The program searches Bell relabelings and block sizes from two to five. It prunes schedules using a heuristic beam. The mathematical claim depends solely on the returned schedule. Its replay uses integer Bell weights, rational success probabilities and a conservative entropy bound. With $x$ in $[1,2]$ put $z=(x-1)/(x+1)$. After the first 15 terms in $2\sum_{i\ge0}z^{2i+1}/(2i+1)$ the remainder lies between zero and $2z^{31}/[31(1-z^2)]$. Rounding the log argument up, dividing by a lower bound on $\ln 2$ and rounding entropy up gives a one-sided guarantee. Search optimality is neither needed nor claimed.

## Copper nitrate

The [original neutron fit](https://arxiv.org/abs/cond-mat/9908201) gives $y=0.9(2)$ at 0.3 K, above the physical maximum of $0.75$. In the named sensitivity case the total absolute error of that fit is at most 0.40, **including** bias, calibration, multiple scattering, fitting assumptions and rounding. Intersecting the resulting interval with the physical range gives $y\in[0.50,0.75]$. This is a conditional interpretation. The authors did not supply a hard bound of 0.40. It is twice their printed uncertainty and carries no assigned confidence level.

At $y_*=0.50$ the minimum singlet probability is $3/4$ on a cut through the entire matching. The first round chooses the second Bell weight as partner and the next chooses the third after sorting. Both blocks have size two. This yields a certified rate above 0.0504 ideal Bell pairs per original dimer per independent copy. The protocol guarantee is new analysis here. The detection of entanglement in this material is established prior work, including [Brukner, Vedral and Zeilinger](https://arxiv.org/abs/quant-ph/0410138). The rates are one-sided attainable lower bounds under the conditions above. Losing the bound, for instance at total absolute error 0.65 or greater, leaves the state unresolved.
