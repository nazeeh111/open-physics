# Independent audit of the battery note

**Verdict.** The attachment is correct for its stated matching Hamiltonian, original units and ground-sector initialization. The product ceiling is sharp. The entropy inequality is valid and usually loose. Two public research drafts already give the product result and the cost at perfect charging.

I used the 47 lines of `Battery-Entanglement.md` with SHA-256
`9b036ddb2b245c1fc0a16d1c1a4b9ac885cd73738c2b04bcb317ae98ed861bae`.
This audit keeps the attachment's $L=\sum_i B_i\otimes G_i$. The [manuscript](paper/initial.pdf) uses $K=L/m$ here and reserves $L$ later for a dimensionless commutator norm.

## What Mathew asked

The [conclusion on page 5](https://arxiv.org/pdf/2609.06104v1#page=5) asks whether the same enhancement is attainable from an uncorrelated start. The generator during charging is the [matching charger of Eqs. (65)–(70)](https://arxiv.org/pdf/2609.06104v1#page=9) alone. In the attachment’s range $m\ge 2$ there are $M=2m$ vertices, $m$ matching edges and $N=m(2m-1)$ battery spins. Preparation may entangle spins **within** either side of the cut.

**No, except for the smallest case $m=2$.** For $m\ge3$ even shared classical randomness cannot recover this drive's optimal peak. At equal site load, the product peak stays bounded, the commuting peak grows as $\sqrt m$ and the joint peak grows linearly in $m$. The product condition applies only at the initial time. The extra one-edge case $m=1$ outside the attachment is trivial and also attains the full peak.

## Reading the proof line by line

### Lines 1–11 · Model and signs

At a vertex take $Z$ toward smaller labels and $X$ toward larger ones. Two distinct stars have one common edge with opposite Pauli labels. A matching $Y_i$ reverses exactly the two incident stars. Mathew's auxiliary $G_i=\mathrm i\chi\gamma_i$ uses distinct Majoranas and preserves total parity. The sign changes work within either available parity.

* $R_i=(P_{2i-1}+P_{2i})/\sqrt2$ are pairwise anticommuting Hermitian involutions.
* $B_i=\mathrm iR_iY_i$ is Hermitian, squares to the identity and anticommutes with every $R_j$. The $B_i$ anticommute in pairs.
* The signs $B_i\otimes G_i$ commute because exchanging distinct indices introduces two minus signs.
* $H^2=2mI$, $C^2=mI$ and $\mathrm i[H,C]=2\sqrt2 L$.

Line 11 is correct. The sign for power delivered **to** the battery is the reverse, $\mathrm i[C,H]$. [PO4](https://openquantumproblems.com/np/PO4) attributes the unrestricted growth result to [Abdul-Hadi's locality preprint](https://github.com/nazeeh111/open-physics/tree/7b1196e005ca0e0e2be8f9eecfc1a80f99d78b27/problems/battery-locality). That operator norm question makes no restriction on initial entanglement.

### Lines 13–15 and 27 · When the peak occurs

On a ground vector $v$, $(H+\sqrt{2m})Cv=2\sqrt{2m}\Pi_+Cv$. Squaring the commutator identity gives $8\|Lv\|^2=8m\|\Pi_+Cv\|^2$. Expanding $e^{-\mathrm itC}$ gives, also by linearity for mixtures on the ground sector,

$$
w=\frac{\operatorname{Tr}\rho L^2}{m^2},\qquad
p_+(t)=w\sin^2(\sqrt m\,t),\qquad
P(t)=2\sqrt2\,m w\sin(2\sqrt m\,t).
$$

Power starts at zero. For $w>0$ the first peak occurs at $\pi/(4\sqrt m)$. This reproduces [Eqs. (111)–(113)](https://arxiv.org/pdf/2609.06104v1#page=15). With coherence between the two energies, $m=3$ admits a product peak $2\sqrt6$ exceeding the ground value $10\sqrt2/3$. Appendix A proves this example and gives a uniform bound without the ground restriction.

### Lines 17–25 · Exact separable optimum

$I-\mathrm iU$ is the Gram matrix of $B_i v_B$, and likewise on the auxiliary. For a mixed factor use Hilbert–Schmidt vectors $B_i\sqrt{\rho_B}$. Eigenvalues of $\mathrm iU$ occur in opposite pairs. Gram positivity bounds them above by one and hence below by minus one. In odd dimension at least one vanishes. Thus $\|U\|_F^2,\|V\|_F^2\le 2\lfloor m/2\rfloor$. The off-diagonal product carries a minus sign from $(-\mathrm i)^2$. Cauchy–Schwarz gives

$$
\langle L^2\rangle=m-\langle U,V\rangle_F\le m+2\lfloor m/2\rfloor.
$$

The battery pair observables commute with one another and with $H$. Pick a simultaneous eigenvector in the ground space. On the auxiliary choose opposite signs by flipping one pair at a time with a single $G_i$. Each off-pair two-point function changes sign under an imposed pair observable and vanishes. This includes correlations involving an odd leftover. The bound is attained. A convex mixture cannot improve it. Positivity forces every positive-weight component of a ground mixture to have ground support.

### Lines 29–39 · Partial transpose and Gaussian average

Partial transpose on the auxiliary is a mathematical witness. For a separable comparison $\sigma$, $\sigma^\Gamma$ is positive of trace one. The reversal sign in degree $j$ is $+,+,-,-$ modulo four. On any joint sector of the commuting transposed signs the absolute value of the real part is bounded by

$$
\left|(1-\mathrm i)\prod_i(\cosh t+\mathrm i\epsilon_i\sinh t)\right|
=\sqrt2\,\cosh(2t)^{m/2}
\le\sqrt2\, e^{mt^2}.
$$

The final step uses $\ln\cosh x\le x^2/2$. At $t=Z/(2\sqrt m)$ for standard Gaussian $Z$ the left exponential averages to $e^{L^2/(8m)}$ by the scalar moment generating function on each eigenvalue. On the right, $\sqrt2\,\mathbb E e^{Z^2/4}=2$. The factor of two in line 39 checks out.

### Lines 41–45 · What the entropy bound proves

Measure $L$ on $\rho,\sigma$, obtaining laws $p,q$. Apply data processing and compare $p$ with $q$ tilted by $e^{\ell^2/(8m)}$. This gives

$$
E_R(\rho)\ge \max\{0,mw/8-\ln 2\}\quad\text{in nats}.
$$

A support mismatch gives infinite comparison cost. For a pure input the separable mixture of its Schmidt terms has relative entropy equal to its entropy of entanglement. This proves the claimed lower bound. The same Gaussian test on the sum of squared observables on many copies works even against a separable comparison correlated across copies, because the transposed norm factors. The manuscript also bounds the regularized Rains quantity.

**Extensive here means linear in $m$, hence order $\sqrt N$ in physical spins.** For uniform interactions the minimum relative entropy is linear in $m$ exactly for targets bounded away from zero. Full power costs $\lfloor(m-1)/2\rfloor$ bits. At fixed fraction $w$ the sharp leading cost is $(m/2)[1-h_2((1+\sqrt w)/2)]$ bits. Sections 3–5 distinguish this optimum from preparation cost.

### Line 47 · Independent reproduction

| Matching edges $m$ | $\langle L^2\rangle$ at the best product | $w$ | Physical edge spins |
|---:|---:|---:|---:|
| 2 | 4 | $1$ | 6 |
| 3 | 5 | $5/9$ | 15 |
| 4 | 8 | $1/2$ | 28 |
| 5 | 9 | $9/25$ | 45 |

[states.py](checks/states.py) checks the algebra, product states and transpose norm at $t=0.61$ in reduced representations. It uses $0.61m$ for the normalized operator $K$. [physical.py](checks/physical.py) independently realizes the original stars on all edges at $m=2,3$ and both auxiliary parities. [The Lean proof](lean/README.md) proves the abstract product upper bound and attainment for every size under its stated relations. The larger entries use the algebraic reduction. No $2^{45}$-dimensional simulation is needed.

## Two pitfalls in interpreting advantage

* **Keep the normalization fixed.** At equal site load $g=2$ and charger norm $\sqrt m$, the ratio to the commuting peak is $\sqrt{m/2}\,w$. Catching up costs asymptotically $\sqrt m/(2\sqrt2\ln 2)$ bits of relative entropy. If the two batteries are rescaled separately to equal operator norm and the charger norms are matched, the ratio becomes $mw$. The best product ratio then approaches two. This constant factor comes from rescaling the batteries.
* **Keep the charger class fixed.** A fixed matching, a general one-site charger squaring to a scalar and an arbitrary static one-site charger are three different questions. For the last class one can move internally prepared entanglement across the cut during charging. Unrestricted waiting changes even the answer for a fixed battery. Sections 6–10 give the hypotheses and time bounds.

## Prior results and the additional inference

Two texts in the [26 November repository snapshot](https://github.com/LUOLINGc325/EDGE-Public/commit/e0d6e46dfac3c180f3fc95bdf736907bf8f8a02f) overlap directly with this question.

1. [Exact charging power from separable initial states in a complete-graph quantum battery](https://github.com/LUOLINGc325/EDGE-Public/blob/e0d6e46dfac3c180f3fc95bdf736907bf8f8a02f/papers/quantum-battery-separable-initialization/paper.en.md), Theorem 1, gives the separable ceiling and paired construction, including parity. Its $k(\rho)$ equals $mw$.
2. [Entanglement required for optimal charging in a Clifford battery](https://github.com/LUOLINGc325/EDGE-Public/blob/e0d6e46dfac3c180f3fc95bdf736907bf8f8a02f/papers/optimal-charging-entanglement/paper.en.md), Theorems 1–3, gives the perfect endpoint, probability caps on individual sectors and intermediate bounds and constructions. Its $\eta$ is $w$. In particular, its Theorem 2 already gives a near-perfect $m/2-o(m)$ lower bound in bits and its Eq. (11) is a one-parameter finite bound.

A useful distinction appears at **one-quarter of the joint peak**. When $4$ divides $m$, the $\binom{m}{m/4}$ relative-sign sectors with $m/4$ mismatches have precisely this power. Their number eventually exceeds $2^{\lfloor(m-1)/2\rfloor}$ because $h_2(1/4)>1/2$. The uniform distribution over them passes every individual separable sector cap. Those caps alone cannot force a positive entanglement lower bound here. The attachment's simultaneous moment bound already forces $m/32-\ln2$ nats. The manuscript sharpens the leading coefficient and gives attaining states. Passing the individual caps never establishes physical separability.

At $m=32$ the equal-power sectors alone bound the right side of the earlier Eq. (11) by $15-\log_2\binom{32}{8}<0$ at $w=1/4$, for every tilt. Its positive part gives zero. The note certifies $1/\ln 2-1\approx0.443$ bits. The attainable minimum is $1.383169456$ bits.

The search covered Mathew, the PO4 locality work, these two direct matches and related entanglement-witness, Clifford and charging results cited in the paper. The dates identify the versions examined. They do not establish priority or peer review.
