# When an ion has more than two levels

**A measurement at one temperature can constrain pairs at every distance.** [Xing et al.](https://arxiv.org/pdf/2109.00384v2#page=5) report a zero-field magnetic entropy plateau of approximately 5.8 J/mol K above 10 K for KYbSe₂ and RbYbSe₂. Choose 15 K within the [plotted plateau](https://arxiv.org/pdf/2109.00384v2#page=6). The value is a rounded summary, with no new interpolation of individual data points.

For a sensitivity calculation allow the true entropy of the magnetic ions to be up to **0.50 J/mol K lower** than this reading. Suppose each ion has four doublets, with at most **1%** average probability outside its lowest doublet. On a lattice with one magnetic ion per primitive cell this forces the **displacement-averaged two-spin state, selected on both ions occupying their lowest doublets, to be separable** for every fixed nonzero lattice vector. If translations preserve the actual state, this holds for every individual pair. The conclusion includes arbitrary spin anisotropy and correlations among level occupations.

The 1% and 0.50 allowances are explicit hypotheses. They are **not** uncertainty limits supplied by the authors. The plateau alone cannot validate them. This is a different temperature and a different observable from the [low-temperature KYbSe₂ neutron analysis](directions.md).

[Input ledger](../quantum_ruler/data/calorimetry.json) · [KYbSe₂ example](../examples/levels.json) · [Report](../reports/levels.json) · [Calculator](../quantum_ruler/levels.py) · [Matrix tests](../tests/test_levels.py)

## What comes from the experiments

The [Xing study](https://arxiv.org/pdf/2109.00384v2#page=3) reports the rhombohedrally centered structure in hexagonal coordinates with three formula units per conventional cell. The ideal description has one ytterbium site per primitive cell, with triangular planes. Measurements extend down to 0.4 K. The authors use nonmagnetic KLuSe₂ for the phonon background and describe a power-law estimate below the measured range. They report small differences between the compounds. A separate experimental assessment of each compound must allow for that difference, temperature transfer, low-temperature extrapolation, nuclear terms, addenda, sample mass, impurities, lattice subtraction and any magnetic degrees of freedom omitted from the ion census. The allowance has to cover their **combined** effect.

For magnetic ions $I$ and their surroundings $E$, subadditivity gives $S(I)\ge S(IE)-S(E)$. Thus an upper bound on actual environment entropy and a lower bound on total entropy suffice without assuming a product. An entropy measured on a different nonmagnetic crystal needs a transfer bound to $S(E)$. The raw central value exceeds $R\log 2$ by about 0.03685 J/mol K. Treating it as an exact lower bound with no higher levels would be inconsistent.

In KYbSe₂ [Scheie et al.](https://arxiv.org/pdf/2109.11527#page=3) report 17.1(3) meV for a first excited level. Their [supplement](https://arxiv.org/pdf/2109.11527#page=17) discusses a phonon contribution near the lower mode and the assignment of three crystal-field excitations. The worked model below takes 16.8 meV as a **bare** gap floor and separately budgets diagonal and mixing terms. An observed line energy does not establish those operator bounds. No KYbSe₂ gap is transferred to RbYbSe₂. The Rb inference needs its own population bound.

### Why even an exact entropy alone would be insufficient

Let the four labels be independent from site to site with probabilities $(1-p,p/3,p/3,p/3)$. Choose $p$ so their entropy in nats is $5.8/R$ (approximately $p=0.19103$). Keep qubits independent of the labels. On parallel lines of the lattice mix the two translated nearest-neighbor singlet coverings with one common random choice of translation. The qubit entropy per site is zero in the limit because there are only two global alternatives. On conditioning both endpoints of a nearest-neighbor edge along those lines to be in the lowest doublet, the marginal remains $\tfrac12 P_s+\tfrac12 I/4$, with a partial-transpose eigenvalue $-1/8$. In a second sample take a product of equal pure spins, averaged over a common spin rotation. This is separable and its qubit entropy is at most $\log(N+1)$ on $N$ spins by support in the symmetric subspace. Both samples have the same limiting entropy density. The example tests information in the scalar entropy alone. It violates the proposed 1% population cap and makes no claim to match a particular Hamiltonian.

## 1. The entropy cost after local selection

Consider $N$ ions, each with $m$ orthogonal doublets. Let the target doublet have label zero. The probability of a different label, averaged over all sites, is at most $p<1/2$. No independence is assumed. Let $s$ lower-bound the entropy in nats per ion. With $h$ binary entropy, define
$$
 H_m(p)=h(p)+p\log(m-1),\quad
 D=\log 2+H_m(p)-s,\quad \gamma=\log 2-\tfrac12\log3.
$$
If $D<0$ these premises are inconsistent. For a pair $e$ let $q_e$ be the probability both ions have label zero. Let $\rho_e$ denote the normalized two-spin marginal conditioned on this local event. We do **not** require the rest of the crystal to occupy its ground levels. For any set of disjoint paths $F$,
$$
 ND\ \ge\ \sum_{e\in F} q_e[\log 2-j(\rho_e)]
 \ \ge\ \gamma\sum_{e\in F:\rho_e\ {\rm entangled}}q_e . \tag{1}
$$
Zero-probability terms contribute zero. The function $j$ is the average conditional entropy in the [two-qubit lemma](entropy.md#the-quantity-that-carries-spatial-information).

**Proof.** Dephase the level label at each site while preserving coherence inside each doublet. This mixture of local unitaries cannot decrease entropy. The entropy after dephasing equals the classical entropy of the full label pattern plus the mean entropy of the conditional qubit states. The former is at most $NH_m(p)$ by subadditivity, equalizing the excited labels, and concavity. In each pattern keep only edges joining two target sites. Deleting edges from a path forest leaves a path forest. Apply the first inequality of [the path bound](entropy.md#why-one-measurement-can-constrain-all-distances) to its conditional qubit state. Average over patterns. For each retained edge, mixing over the other labels recovers precisely the pair marginal after local selection. The deficit $\log 2-j$ is convex, so this mixing can only reduce the cost. This proves (1) even for states initially coherent between levels.

For any fixed displacement the set of translated edges inside growing regular windows has $N-o(N)$ members. In every pattern each excited site removes at most two edges, giving $\sum q_e\ge N(1-2p)-o(N)$. If the pair average weighted by $q_e$ has an entangled limit, its deficit strictly exceeds $\gamma$ after local alignment. Convexity in (1) rules this out whenever
$$
 s\ge\log 2+H_m(p)-(1-2p)\gamma . \tag{2}
$$
Average over all translated positions before conditioning, or use the indicated success weights after conditioning. Equal weighting of already conditioned states generally gives a different quantity. With exact translation equivalence of both the state and the target projectors the average is the common pair state. The simultaneous occupancy bound is an average over those edges. Individual defective bonds can have zero occupancy. The same counting shows that the fraction of all edges with an entangled conditional state is at most $2p+D/\gamma$ and the fraction of successful weight there is at most $D/[(1-2p)\gamma]$. Clip both at one.

There is also a [bound on mean concurrence](amount.md). In (1), replace the last term by $\log(1+\sqrt2)\sum q_e C_e$. In the 1% example the upper bound per successful pair is 0.14205, even without exact translation symmetry.

This test makes no assertion of separability of the full ion pair, or of the whole crystal, or of a state obtained by global postselection. A crystal with inequivalent local defects may have some entangled bonds despite a separable observed mean. Any single fixed displacement can be tested. Summing the entropy charges from different displacements would overcount sites.

### How far can the 5.8 J/mol K reading move?

| Assumed mean excited population cap | Entropy floor sufficient by (2), J/mol K | Downward correction still allowed, J/mol K |
|---:|---:|---:|
| 0 | 4.56719 | 1.23281 |
| 0.1% | 4.64446 | 1.15554 |
| 0.5% | 4.88656 | 0.91344 |
| 1% | 5.14808 | 0.65192 |
| 1.2% | 5.24597 | 0.55403 |
| 2% | 5.61286 | 0.18714 |
| 3% | 6.03329 | open |

These numbers are sufficient comparisons rounded conservatively. Inconsistent lower limits above $\log 2+H_m(p)$ must be rejected before using the test. An overlap with the numerical enclosure of that maximum returns open. The parent paper does not establish a joint confidence interval on the input. At $p=0.01$ and 5.30 J/mol K the bound on entangled positions is about 87.30%. The more informative conclusion here is separability of every displacement average.

## 2. A population bound with an interacting exterior

Here is one way to justify a proposed cap independently of a magnetic entropy measurement. For one site use complementary projectors $P,Q$ on the target and excited labels, tensored with the identity on the exterior. Take global Gibbs equilibrium at $T>0$, with $\beta=1/(k_BT)$. Denote by $H_P,H_Q$ the compressions of the Hamiltonian to these two sectors. Suppose there is one common exterior Hamiltonian $H_E$ such that
$$
 H_P\preceq I_P\otimes H_E+aI,\qquad
 H_Q\succeq I_Q\otimes H_E+(\Delta-b)I,\qquad
 \|QHP\|\le v,\quad a+b\le w .
$$
Here $\Delta$ is a bare gap floor. All parameters in these inequalities have energy units. The matrices need not commute. A sufficient condition for $\Pr(Q)\le p$ at every site obeying these bounds is
$$
 \boxed{\Delta-w-v\sqrt{(1-p)/p}\ \ge\ k_B T\log[(m-1)/p] .} \tag{3}
$$

**Proof.** Let $|n\rangle$ diagonalize $H$ with energy $E_n$ and $|i\rangle$ diagonalize $H_Q$ on its range with energy $\lambda_i$. Write $Z=\operatorname{tr}e^{-\beta H}$, $Z_Q=\operatorname{tr}_Q e^{-\beta H_Q}$ and $q=\Pr(Q)$. Put weights $e^{-\beta E_n}|\langle i|n\rangle|^2/Z$ on the differences $d=\lambda_i-E_n$. These weights sum to $q$, and their unnormalized exponential moment at $-\beta$ is $Z_Q/Z$. Also
$$
 (\lambda_i-E_n)\langle i|n\rangle=-\langle i|QHP|n\rangle ,
$$
so the unnormalized second moment is at most $v^2(1-q)$. By scalar Jensen and Cauchy–Schwarz,
$$
 q\exp[-\beta v\sqrt{(1-q)/q}]\le Z_Q/Z .
$$
On the other hand, diagonal Jensen on a basis of $H_P$ gives $Z\ge\operatorname{tr}_P e^{-\beta H_P}$. The two compression inequalities and the ratio of sector dimensions give $Z_Q/Z\le(m-1)e^{-\beta(\Delta-w)}$. The function on the left increases with $q$. Testing it at $p$ proves (3). One can take the finite-system bounds to a local limit.

With $m=4$, $p=0.01$, $T=15$ K and $\Delta=16.8$ meV, the worked model uses $w=2$ meV. Its allowed $v$ is at least 0.74646 meV. Taking $v=0.70$ meV leaves a 0.46232 meV margin. Increasing $v$ to 0.80 meV makes this certificate inconclusive. The numerical check uses $k_B\le0.086174$ meV/K and rational outward bounds on the logarithm and square root.

An excitation energy alone is insufficient. Rotate two orthogonal doublets through 45 degrees relative to the chosen labels while keeping the two energies fixed. Their populations in those labels become equal at every temperature. The [matrix checks](../tests/test_levels.py) include this example and multiple interacting finite systems. For a decisive test, obtain level-resolved intensities or operator budgets in the same basis and at the same field as the thermodynamics. Verify the phonon subtraction independently. The inequality lets a lab trade these two experimental uncertainties explicitly.

## Replay

```sh
python3 -S -m quantum_ruler analyze examples/levels.json
python3 -S -m quantum_ruler verify examples/levels.json reports/levels.json
python3 -m unittest tests.test_levels -v
```

In `qr-levels/1` leave `mixing` out only when supplying $p$ directly as a hypothesis or independent bound. If present, (3) must pass before any pair result is returned. The main decision uses the arithmetic inputs at full precision. The [atlas report](../reports/atlas.json) separates the supplied-cap sensitivity grid from the optional KYbSe₂ model check.
