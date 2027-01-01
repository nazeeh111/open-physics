# Identical spectra, different entanglement

What would a perfect neutron experiment settle? This chapter separates four versions of that question. Each negative result comes with physical density operators, a Hamiltonian and a test that distinguishes the options under additional assumptions.

| Input | What can still agree |
|---|---|
| DIMPY's uncalibrated two-endpoint constraint at 100 mK | A rotationally invariant Gibbs state separable between legs |
| An entire fitted band in one spin component on a periodic grid | A leg-separable model and a second model requiring nearly unit weight on a factor spanning the entire system |
| Every site-resolved two-time spin correlation, all components and temperatures, zero field | Two Hamiltonians with at most four-spin interactions and opposite answers about leg separability |
| The same complete spectra including arbitrary uniform Zeeman fields | A pair of models with higher-order interactions |

A separate [eight-spin construction](rungs.md) attains unseen four-spin order with identical responses in arbitrary rung-symmetric fields and exact zero-field separation temperatures.

These are constructed alternatives. The first two use reported numbers. Neither claims agreement with all measurements on DIMPY. The last two are statements about information in a class of experiments, independent of that material. In particular these alternatives do not invalidate the [model prediction](geometry.md) under its stated assumptions.

## 1. A constructive answer for the endpoint summary

Use two rungs, with spins 1 and 2 on each leg $A,B$. Let $P_{ab}$ project onto leg spins $a,b=0,1$. Write $P_2$ for the total spin-two projector inside $P_{11}$. In meV choose
$$
 H=\Delta(P_{01}+P_{10})+hP_{11}+\Lambda(P_{11}-P_2),\quad
 \Delta=0.33,\quad\Lambda=1.55,\quad h=k_B(0.10\ \mathrm K)\log 30.
$$
The constants are fixed once. The Hamiltonian is rotation invariant and time-reversal invariant. It includes multispin terms. It is also possible to tile a ladder with independent copies. Use a single tile for the equal-weight two-point Fourier quadrature below.

Put $r=e^{-\Delta/k_BT},p=e^{-h/k_BT},z=e^{-\Lambda/k_BT}$. The unnormalized Gibbs operator is
$$ P_{00}+r(P_{01}+P_{10})+pzP_{11}+p(1-z)P_2.$$
Every term is separable between legs. For the last one, $P_2/5$ is the common-rotation average of two parallel fully polarized spin-one states. This follows from irreducibility of the maximal-spin subspace. At 100 mK, $p=1/30$.

For one odd spin component the two operators are $(J_A^z-J_B^z)/2$ and $(D_A^z-D_B^z)/2$, with $J=S_1+S_2$ and $D=S_1-S_2$. The second operator connects the leg-singlet product to the two one-triplet sectors. Its squared norm on that vector is $1/2$. The first connects spin two to spin one inside the double triplet. Its mean square in the spin-two sector is $1/6$, since $(\mathbf J_A-\mathbf J_B)^2=8-6=2$ there. Exchange parity and the vector selection rule leave just the indicated final sector.

With $Z=1+6r+5p+4pz$, the symmetrized masses of the **selected** lines are
$$ S_0=\frac{5p(1+z)}{6Z},\qquad S_\pi=\frac{1+r}{2Z}.$$
The energy-weighted coefficient $\Delta S_\pi/S_0$ lies between 5.939999999999 and 5.940000000001 meV. This fits the allowed $[5.41,6.49]$ meV in [the endpoint file](../examples/unknown.json). Choose the other coefficient to be 0.33 meV. Each mass enters with quadrature factor one half. Put the unused odd and even masses in their respective residual cells. The total odd and even masses, including elastic signal, are $1/4\mp 5p(1-z)/(12Z)$. Indeed the same-rung cross correlation per component is $5p(1-z)/(12Z)$ from the parallel spin-two sector. The remaining sectors combine into products with zero mean on each leg. Subtracting the selected lines gives residuals approximately $1/84$ and $11/42$ respectively. The exact spin sum rules hold by construction. [A direct four-spin diagonalization](../tests/test_twins.py) checks this completion against every input row.

This explains why a zero floor in the [linear program](spectroscopy.md) is consequential here. We have an actual leg-separable completion of the two-endpoint summary. It also predicts extra signal, including a weak odd transition near 0.301 meV at $\pi$. Resolving additional lines, their total weights and the even channel can challenge this explanation. The separate [two-exchange first-moment analysis](pole.md) assumes different dynamics.

## 2. A single-component ambiguity on a whole grid

Can the apparent dispersion of a sharp line by itself solve the problem? The following fixed-temperature construction describes one Cartesian spin component on a ring of $N$ rungs, $N$ even and at least eight. Its many-spin Hamiltonian is unrestricted in range. It intentionally trades microscopic plausibility for a direct test of identifiability.

At $q=2\pi j/N$, use the central dispersion and intensity shape of [Schmidiger et al., Eqs. 2–4](https://arxiv.org/pdf/1105.4832#page=2) at odd rung phase. The synthesis chooses one arbitrary common scale,
$$
 E_q^2=(0.33)^2\sin^2(q/2)+(1.55)^2\cos^2(q/2)+(2.27)^2\sin^2 q,\qquad
 b_q=\frac{1+1.42(1-\cos q)}{16E_q},
$$
where energies are entered in meV and the numerator scale is $1/16$ meV. These values satisfy $0<b_q<1$ and $0.33\le E_q<3$. This is sampling a fit on a chosen grid, not digitization of a detector image.

### A full-rank separable density operator

Work in the local $X$ basis, so the measured $S^z$ flips a bit with amplitude $1/2$. On one leg write $|v\rangle$ for the all-plus vector. Let $|q,1\rangle$ be the Fourier sum of configurations with one minus sign. Define $|q,3\rangle$ by translating a string of three consecutive minus signs instead. Each sum uses the phase of the probe and normalization $1/\sqrt N$. Both are orthonormal families. The three-flip family is invisible to a single spin flip from $v$. Set

$$
 |u_q\rangle=\sqrt{b_q}|q,1\rangle+\sqrt{1-b_q}|q,3\rangle,\qquad
 |e_q\rangle=(|u_qv\rangle-|vu_q\rangle)/\sqrt2.
$$

At $T=0.10$ K take $\beta=1/(k_BT)$, $d=e^{-4\beta}$, $p_q=e^{-\beta E_q}$, $c_q=p_q-d$, $C=\sum_q c_q$. Define one positive block
$$
 B=(1-d)P_{vv}+\sum_q c_q P_{e_q}
   +\frac{C}{4(1-d)}\sum_q c_q P_{u_qu_q}.
$$
Here $P_\psi=|\psi\rangle\langle\psi|$. The appearance of entangled eigenvectors $e_q$ alone says nothing about separability of the thermal mixture.

**Explicit decomposition.** For each $q$ take the product of the two unnormalized leg vectors
$$ (v+\xi t u_q)\otimes(v-\xi t u_q),\qquad t^2=C/[2(1-d)].$$
Average the outer product over $\xi=1,i,-1,-i$. Only the three blocks of degree zero, one and two in $\xi$ survive. They are $P_{vv}+2t^2P_{e_q}+t^4P_{u_qu_q}$. Weight this average by $(1-d)c_q/C$ and sum. The result is exactly $B$.

Let $\bar B$ be the same operator on the bit-complemented basis. The two supports are orthogonal by the allowed numbers of flips. With $M=dI+B+\bar B$ choose the **fixed** Hamiltonian $H=-\beta^{-1}\log M$. The Gibbs state at the design temperature is $M/\operatorname{Tr}M$ and is separable across legs. All entries of the spectrum of $M$ are positive. Translation acts by phases on the vectors used in the projectors. The pair of complemented sectors also restores spin reversal. The construction does not impose rotational symmetry. It makes no assertion of separability at other temperatures.

### Signal and error bound

The two vacua have energy zero. Each $e_q$ and its complement have energy $E_q$. The normalized odd probe $\sum_j e^{iqj}(S^z_{Aj}-S^z_{Bj})/\sqrt{2N}$ has squared transition strength $b_q/4$ from the appropriate vacuum. It has zero vacuum matrix element into the double-excitation blocks. All remaining vacuum transitions have energy 4 meV. The two vacua together contribute exactly $b_q(2/\operatorname{Tr}M)/4$ at positive transfer $E_q$. This uses their combined probability. Any coincident thermally excited lines count toward the remainder. Apply detailed balance if using the folded convention.

For $u=N e^{-\beta\Delta}$, probability outside the two vacua is at most
$$\epsilon=u+\frac{u^2}{4(1-d)}+2^{2N-1}d.$$
Indeed the two vacuum eigenvalues sum to two, and the other eigenvalues have at most twice this displayed total. All **other** positive-transfer intensity below 3 meV is bounded by $N\epsilon/2$ per mode, since $N/2$ bounds the squared operator norm. For $N=32$ the latter is less than $1.2\times10^{-14}$ in the stated spin normalization. These are bounds on true transition energies. A detector response with tails can mix the large high-energy signal back into view.

The [software](../quantum_ruler/twins.py) uses rational cosine enclosures and integer square roots for energies and oscillator strengths. The Boltzmann upper bound uses $e^{-x}\le (1+x/2^{22})^{-2^{22}}$ and upward-rounded fixed-point squaring. The small thermal remainder is not set to zero.

### The indistinguishable entangled partner

On every edge $A_jB_j$ and $A_jB_{j+1}$ apply a controlled sign on the two spin-down states in the **measured $Z$ basis**. Write $U$ for the product. These edges form a cycle on all $2N$ sites. Replace $H$ by $UHU^\dagger$. Every local $S_i^z$ commutes with $U$. Consequently **the entire longitudinal response at all energies agrees exactly** in both models. Even arbitrary ordered products of these time-dependent observables agree, including after adding fields along $z$. The small error above concerns agreement with the selected band, not agreement of the two models.

The two transformed vacua are the cycle graph state $|G\rangle$ and $Z^{\otimes 2N}|G\rangle$. Their span has biseparable overlap at most one half. For a cut with at least two sites on each side, delete phase gates within each side, which are local unitaries for that cut. The rows of the coefficient matrix are binary phase characters on the other side. Distinct characters are orthogonal and have equal multiplicities. There are at least four characters, because the crossing-edge matrix has binary rank at least two. A rank-one crossing matrix would give a complete bipartite crossing graph. In a cycle of length greater than four this can only be a star. Removing its center would disconnect the remaining cycle path if both sides had at least two vertices. Thus each of the two graph states has squared product overlap at most one quarter on such cuts.

For a singleton cut each graph state has maximally mixed one-site state and the transition matrix between them vanishes on that site. To see this, acting with a one-site Pauli on the graph state can only produce a phase flip on a subset of the site and its two neighbors, by conjugating through the controlled signs. It cannot produce the all-site phase flip, and distinct phase-flip strings give orthogonal states. Every normalized vector in the span therefore has the same maximally mixed singleton. Projecting a product vector into the span and taking its normalized projection proves the half bound also on these cuts.

For $N=32$ at 100 mK, at least $1-2\epsilon$ of the partner's weight is genuinely $2N$-partite entangled in every pure-state ensemble. Yet every reduced pair is separable in the example. The same cut calculation gives the maximally mixed state on any two sites for each transformed vacuum. Mixing this with arbitrary contamination of weight at most $1/3$ leaves a positive partial transpose, since the lowest eigenvalue after partial transposition of a two-qubit density matrix is at least $-1/2$ by the pure Schmidt form and convexity. For two qubits [positivity under partial transpose suffices](https://arxiv.org/abs/quant-ph/9605038). Here $\epsilon$ is far smaller. The bound must be checked again for each size. The identity term eventually dominates at fixed temperature as $N$ grows, so no bulk conclusion follows from this construction.

The construction makes predictions outside the input, including very different properties in other spin directions. Measuring those directions, resolving the missing mass or restricting the allowed Hamiltonians changes the inverse problem.

## 3. All spin directions, ordinary linear response, zero field

Use four blocks of four spin halves each. The first two blocks lie on one leg and the other two on the second leg. For a block write $T$ for total spin and $\Pi_{ij}=2\mathbf S_i\cdot\mathbf S_j+I/2$ for a swap. On its first three sites put

$$
 X=(\Pi_{23}-\Pi_{13})/\sqrt3,\quad
 Z=(2\Pi_{12}-\Pi_{13}-\Pi_{23})/3,\quad
 P=I-(\Pi_{12}+\Pi_{13}+\Pi_{23})/3 .
$$

The three spins split into a spin-$3/2$ sector and two copies of a spin-$1/2$ sector. The scalar $P$ projects onto the latter. The two operators vanish on spin $3/2$. They commute with rotations and satisfy $X^2=Z^2=P,\ XZ+ZX=0$. These identities follow by multiplying the swaps, using that the totally antisymmetric subspace of three qubits is zero. Thus they act as logical Pauli matrices on the two-dimensional multiplicity space. Adding the fourth spin gives total spin zero or one in the active sector, and one or two in the inactive sector. Logical and magnetic quantum numbers separate.

For a matching $\mathcal M$ of the blocks take
$$H_{\mathcal M}=\frac J2\sum_a T_a^2-J\sum_{ab\in\mathcal M}(X_aX_b+Z_aZ_b),\qquad J>0.$$
The interaction order is at most four physical spins. All terms respect time reversal and independent spin rotations of each block. Compare a within-leg matching and a matching of the blocks across legs. They can be repeated as independent finite cells.

**Complete equality in zero field.** For any two spins in distinct blocks their two-time tensor vanishes. Rotate just one of the blocks, an exact symmetry of the Hamiltonian, thermal state and dynamics. There is no nonzero vector invariant under all such rotations. For two spins in the same block the whole correlation function is independent of which identical partner is matched to that block, by a permutation fixing the block. This includes diagonal matrix elements, elastic intensity, arbitrary times and all temperatures. Hence even the site-resolved linear spin spectra agree. Degenerate transitions must be summed at each energy. The Hamiltonians are isospectral and have identical thermodynamics for a uniform field as well. The zero-field proof for dynamical spin correlations does not automatically extend to nonzero field.

**Different spatial entanglement.** The within-leg Gibbs state factors across legs. On the other matching locally project two matched blocks onto $P=1$. Their logical pair is a Bell-diagonal thermal state with largest probability $(1+r^2)^{-2}$, $r=e^{-J/k_BT}$. This follows from the commuting logical observables $XX$ and $ZZ$ with eigenvalues $\pm1$. The other degrees of freedom factor in this sector. For $r^2<\sqrt2-1$ the postselected pair is entangled, which excludes separability before local projection. Above that temperature the logical state is separable because a two-qubit Bell-diagonal state with no population above half is a mixture of equal mixtures of two Bell states, each separable. All remaining sectors are local products or mixtures of them, so this is the exact boundary. At zero temperature each matched pair has a unique ground state with both magnetic blocks singlets and the logical pair in a Bell state.

**A distinguishing measurement.** The scalar
$$ W_{ab}=\langle X_aX_b+Z_aZ_b-P_aP_b\rangle $$
cannot be positive for blocks separated by a product cut, even allowing arbitrary classical mixtures. Each block's mean $(X,Z)$ has length at most its active probability. Conditional on joint activity the matched value of the first two terms is $2(1-r^2)/(1+r^2)$. The joint activation probability follows by setting $g=1+3r$, $b=3r+5r^3$ and taking
$$ p=\frac{g^2(1+r^2)^2}{g^2(1+r^2)^2+r^2(4gb+b^2)}.$$
The factors count singlet and triplet levels, or triplet and quintet levels. At $r=1/2$, $p=2500/4149$ and $W=500/4149>0$. This contrast uses products of bond operators. It cannot be recovered merely by improving the resolution of a two-point spin measurement. It gives a sufficient test, with a smaller temperature range than the exact entanglement boundary.

**Why interaction order matters.** At a known positive temperature two Gibbs states of Hamiltonians of order at most two with all one- and two-spin expectations equal must coincide. The sum of their two relative entropies is $\beta\operatorname{Tr}[(\rho_1-\rho_2)(H_2-H_1)]=0$. Equality forces identical states. For spin halves, time reversal removes odd Pauli weights from a Hermitian Hamiltonian, so within this symmetric class the first possible order after two is four. The construction reaches that order. The uniqueness argument requires site-resolved complete data, beyond a general powder or finite-window experiment.

## 4. Including arbitrary uniform fields

A second construction uses higher-order interactions. Keep the same four blocks and use their two-dimensional spin-zero spaces as real logical qubits. For either matching let $|\psi\rangle$ be a product of two logical Bell states. The density matrix of each block is the maximally mixed singlet-space state in both matchings. Cross-block spin correlations vanish, since a vector operator has no matrix element between singlets. Consequently the two vectors have exactly the same one- and two-spin reduced density matrices.

Choose the Hamiltonian
$$
 H=E(I-P_\psi)-\mathbf h\cdot\mathbf T_{\rm all},\qquad E>0.
$$
The uniform field can have any magnitude or direction with a common coupling. Resolve magnetic quantum numbers along the field. The chosen vector is a singlet. Its energy is zero and the orthogonal sectors of magnetization $m$ have energy $E-|\mathbf h|m$. Begin with the known traces on complete magnetization sectors and replace the projector of the zero-magnetization sector by that projector minus $P_\psi$, treating $P_\psi$ separately. All corrections to a two-point spectral trace are linear combinations of
$\langle\psi|S_i^\alpha P_m S_j^\beta|\psi\rangle$
and products of one-spin means. Splitting a spin component into raising, lowering and longitudinal parts fixes $m$ for each term acting on the singlet. Each correction thus depends only on the common one- and two-spin data. This proves equality of all linear spectra at every temperature and uniform field, including degeneracies.

At finite temperature the unnormalized state is
$$e^{-\beta E}e^{\beta\mathbf h\cdot\mathbf T_{\rm all}}+(1-e^{-\beta E})P_\psi.$$
For a within-leg matching both contributions are separable across legs. For a crossing matching project every block onto its spin-zero space. The result is proportional to $e^{-\beta E}I_{16}+(1-e^{-\beta E})P_\psi$. The target is maximally entangled between dimension-four leg spaces. Its normalized overlap exceeds $1/4$ exactly when $e^{\beta E}>5$, proving leg entanglement in that regime. At high fields this projection can have extremely low success probability.

## Relation to earlier work and how to check

The examples build on [decoherence-free spin encodings](https://arxiv.org/abs/quant-ph/0004064), [singlet-based spin models](https://arxiv.org/abs/1001.0266), [reconstruction from local information](https://arxiv.org/abs/1407.2658) and [Hamiltonian inference from structure factors](https://arxiv.org/abs/2611.15859). Those reconstruction results use additional hypotheses. Here the alternatives deliberately test the limits of broad model classes. We make no priority claim.

```sh
python3 -S -m quantum_ruler twins
python -m unittest tests.test_twins -v
```

[Exact scalar bounds](../reports/twins.json) · [Spin matrices, transition sums and cycle-code checks](../tests/test_twins.py). The spectral equalities follow from the analytic arguments. The small-system tests are independent numerical checks of their ingredients.
