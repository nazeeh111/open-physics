# Independent review of local-preparations, §§1–2

The source work/dynamics-resume/local-preparations.tex had SHA-256 5c1fee0a946a571ed8ac5f390798650f7da0676ef45906a7f466990ecba886ec. Packet bcb720ae06ae5d4708bd5ab9fe71657fc97a2f43892e72fd58e93505bbc43d9e passed current verification. I checked the mixed-state energy and entropy lemma, its use for the two opposite operations and Theorem 1.1. These statements pass as supplied. I did not review the subsequent nuclearity argument.

## Energy and entropy

For finite-rank initial data with range in dom H, the commuting unitaries from distinct sites preserve the domain, as do products. In the telescoping of U*HU−H, the increment at any site commutes with each later-site unitary, exactly what makes the energy differences additive. Cross-commutation among the increments themselves is dispensable, as stated. Finite joint effects are positive and sum to the identity by commutation across sites. Each outcome marginal depends on its own input alone. Independence of the inputs gives H(X)=ΣH(X_j). Conditional subadditivity and loss of information on processing Y to Y_j prove I(X;Y)≥ΣI(X_j;Y_j) without assuming independent errors. Compression to the span of all output ranges preserves the measurement probabilities, so the finite-dimensional information bound of [Holevo](https://www.mathnet.ru/eng/ppi903) applies with the original spectral entropies. The trace lower bound follows from scalar Jensen in each eigenvector of the averaged state and then Jensen over its finite distribution.

For arbitrary finite-mean-energy initial data only the final Gibbs inequality is needed. If the heat trace is finite, the finite-energy truncations have finite-dimensional support. The normalized initial compressions converge in trace norm and the mean energies converge by exhaustion in the spectral measure. Bounded differences, the finite output distributions and their entropies all pass to the limit. This does not require continuity of von Neumann entropy on arbitrary trace-norm bounded sets. With infinite heat trace the inequality is immediate.

## Constants

The third derivative estimate is 8C by bounded commutation, and the odd remainder is bounded by 8Ct³/3. Since t²≤a_j/(4C), the difference of responses lies between 4a_j t/3 and 8a_j t/3 in absolute value. The first outcome probability difference is at least 2a_j λ_j/(3C), giving information at least a_j³/(18 C³). The mean increase in energy at most s a_j²/(6C) costs at most half this lower bound under βs≤a_j/(6 C²). The derivatives of U_j hold in the graph norm because [H,L_j] extends to a bounded operator, and all estimates use bounded operators on either side of the limiting energy argument.

## Discriminating controls

Run python3 work/trace-resume/preparations_entropy_audit.py, SHA-256 ba1d5c72a5f5247d21dbfee9dc7134c26f17bf50d2392163d808d6d387e8dc4c. In 108 biased bit ensembles with shared output errors, exact rational checks of the exponentiated information bounds and additive mean energies passed. All 108 joint information bounds were strict. Reusing a shared input bit instead breaks the lower bound. An XOR energy gives nonadditive increments in the absence of the cross-commutation assumption. These controls are finite and do not assert physical detector locality.
