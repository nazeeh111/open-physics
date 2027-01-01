# Two different entanglement thresholds behind the same spectra

Can measuring every spin component, sweeping the field and changing temperature always decide if two chains are entangled? Here is a finite counterexample. It uses ordinary spin halves and interactions of order four. The alternative states are full-rank Gibbs states at the same strictly positive temperature.

**Theorem.** There are two Hamiltonians on four rungs with the following properties.

* Every time correlation of spin operators supported in total on at most three rungs agrees. This includes complete site-resolved linear spectra, with all polarizations, elastic contributions, frequencies, temperatures and uniform magnetic fields. It even allows different fields on different rungs, provided the two spins on each rung receive the same field.
* Write $b=J/(k_BT)$ for an energy scale $J>0$ divided by thermal energy. In zero field model E is separable across the two legs exactly for $16b\le\log 3$. Model O is separable exactly for $16b\le\log 5$. Hence for $\log 3<16b\le\log 5$ they give opposite answers. Entanglement here excludes every mixture of products of whole-leg states.
* A single four-spin expectation distinguishes the models for every positive $b$ at zero field. This is a test between two hypotheses. It is not on its own an entanglement witness against arbitrary states.

This is a constructed information limit. Neither Hamiltonian is proposed as the Hamiltonian of DIMPY. For a finite cell the temperatures are separability thresholds, with no thermodynamic singularity. Independent copies give arbitrarily long arrays. The proof also gives a family with an arbitrary even number of rungs and an increasing measurement order.

## 1. A prescription for building the two Hamiltonians

Take $m\ge4$ even, with legs $A,B$ each having $m$ spins. Write $d=2^m$, $L=d/4$ and $u=(1,\ldots,1)$. Use binary addition for masks, and binary dot products modulo two. Let $X(v)$ denote a product of Pauli $X$ operators at the marked sites, with eigenvalues $\pm1$. Similarly define $Z(v)$. These are Pauli matrices, twice the physical spin operators in units of $\hbar$.

For model E take the following $d$ masks, listing the $A$ bits first.

$$
 C_E=\{(s+\epsilon u,s):s\cdot u=0,\quad\epsilon=0,1\}.
$$

For model O interchange the two sites of any one rung in this set. Equivalently

$$
 C_O=\{(s+(s\cdot u)u,s):s\in\{0,1\}^m\}.
$$

The doubled masks $(s,s)$ with even $s$ are unchanged. The remaining masks pick one spin per rung. They select an even number of sites on $B$ in E and an odd number in O. Each set is a linear space, and every pair of masks belonging to one set has even intersection. Thus all the following Pauli products commute within each model. Write $g=(u,u)$.

$$
 H_C=-J\sum_{v\in C\setminus\{0,g\}}\left[X(v)+Z(v)\right].
$$

With four rungs there are 14 nonzero masks other than $g$. Each has weight four. There are 28 terms. The interactions are invariant under time reversal. No invariance under arbitrary spin rotations is assumed. For larger $m$ the maximum interaction order is $\max(m,2m-4)$.

## 2. The invisible swap

Consider an experiment whose inserted operators jointly miss rung $j$. Exchange the two spins on that rung. This unitary sends one Hamiltonian to the other, leaves every inserted operator fixed and commutes with a Zeeman term of the form

$$-\sum_i \mathbf h_i\cdot (\mathbf S_{Ai}+\mathbf S_{Bi}).$$

Conjugate the thermal state, every propagator and every insertion in the trace. Unitary invariance of the trace gives identical results, including degeneracies, for all times and temperatures. The argument also works for a common time history of such fields. A different untouched rung can be used for each tensor entry. By linearity, sums of products of fewer than $m$ single-spin insertions agree even if the sums range over all sites. Fourier transformation and common detector averaging preserve equality. The same unitary gives identical partition functions.

No single admissible leg-local unitary was used to identify the two states. Swapping two spins on opposite legs crosses the partition whose entanglement is in question. Fields or interactions that distinguish the two sites of every rung can break the argument.

## 3. Gibbs operator at zero field

For either mask set define

$$
 P_X=d^{-1}\sum_{v\in C}X(v),\quad U=X(g),\qquad
 P_Z=d^{-1}\sum_{v\in C}Z(v),\quad V=Z(g).
$$

The averages are projectors onto the common positive eigenspaces. In particular $UP_X=P_X$ and $VP_Z=P_Z$. The four operators commute. Set

$$
 a=e^{db}-1,\qquad t=\tanh b,\qquad q=1-t,\qquad p=aq.
$$

Ignoring an overall positive factor $e^{-2b}\cosh^2 b$, the unnormalized Gibbs operator is

$$ R=(I-tU+pP_X)(I-tV+pP_Z). $$

Indeed the $X$ part of the exponent is $b(dP_X-I-U)$. Its contribution factors as $e^{-b}\cosh b\,(I-tU)(I+aP_X)$ and the same holds for $Z$. Since only the identity Pauli product has nonzero trace, $\operatorname{Tr}R=(d+p)^2$. Normalize by this trace wherever a probability is needed.

## 4. Separable range of E

The two all-site Pauli strings on each leg commute because $m$ is even. Resolve their local signs on both legs. All terms respect these four local signs. Each local joint eigenspace has dimension $L$. The projection $P_X$ vanishes unless both signs of the local all-$X$ operator are positive, since the masks $(u,0)$ and $(0,u)$ occur. Likewise $P_Z$ requires both all-$Z$ signs positive.

Within a local sign sector, an active $P_X$ is the projector $D_X$ onto equal labels in a pair of local orthonormal bases, and similarly for $Z$. To verify this, take the even masks modulo $\{0,u\}$. There are $L$ classes. Their binary dot product is nondegenerate on the quotient, because the orthogonal complement of the even space is precisely $\{0,u\}$. Choose representatives in a linear complement. On each leg the even $X$ products form $L$ commuting operators with all characters occurring once in a fixed sign space. The nonidentity products have zero restricted trace, by expanding the sign projector. The $Z$ products translate those characters transitively, by nondegeneracy. The $X$ and $Z$ bases can thus be chosen real and related by a binary Fourier matrix. Where both projectors are active, the leg spaces have identical signs and the same bases. Their intersection is the maximally entangled line

$$
 D_XD_Z=\Phi_L,\qquad
 \Phi_n=|\phi_n\rangle\langle\phi_n|,\qquad
 |\phi_n\rangle=n^{-1/2}\sum_{i=1}^n |ii\rangle .
$$

For example, equal-label vectors in the $Z$ basis have overlap $1/L$ with each equal-label vector in the $X$ basis. This gives the displayed product. If at most one projector is active, $R$ on that sector is a nonnegative combination of identity and a sum of product projectors. It is separable.

In the all-positive sector $R/q^2$ reduces to

$$ I+a(D_X+D_Z)+a^2\Phi_L. $$

For $a^2\le L$ this is separable. Indeed $I+L\Phi_L$ is separable by transposing the second leg of $I+F_L$, where $F_n$ swaps the two $n$-dimensional factors. The latter is a positive multiple of the uniform average of $|vv\rangle\langle vv|$ for a unit vector $v$. This follows from unitary invariance on the symmetric subspace, or direct fourth moments. Transposition of one factor preserves separability in both directions.

Conversely, the overlap in this sector with $\Phi_L$ is $(1+a)^2/(L+a)^2$. For $a>\sqrt L$ it exceeds $1/L$, the largest value possible on any product state. Selecting a positive-probability sector by local projections cannot create entanglement across the legs. Thus E is separable **if and only if** $a\le\sqrt L$.

## 5. Separable range of O

Define the binary linear map $T(s)=s+(s\cdot u)u$. Since $u\cdot u=0$, $T$ is its own inverse, is orthogonal in the binary dot product and fixes $u$. Relabeling the computational basis on leg $A$ by this permutation sends both its $X$ and $Z$ masks through $T$. The two sets of Pauli terms now have masks $(s,s)$ for all $s$. This change of basis is local to one leg and preserves the entanglement under test.

In dimension $d$, $P_X=D_X$ and $P_Z=D_Z$ are the projectors on equal labels in the real binary Fourier basis and the computational basis, respectively. Again $D_XD_Z=\Phi_d$. In these bases write

$$
 E_K=\sum_i |i,i+u\rangle_K\langle i,i+u|,\qquad K=X,Z ,
$$

where $i$ is an $m$-bit label. These are product-diagonal projectors for complementary labels. Let $F=F_d$, and use $\Gamma$ for transposition on the second leg in the computational basis. The two bases are real, so either can be used in this calculation. For instance $V$ flips both labels by $u$ in the $X$ basis. Transposing the second factor of $D_XV$ sends $|ii\rangle\langle i+u,i+u|$ to $|i,i+u\rangle\langle i+u,i|$. It follows that

$$
 R^\Gamma=(I-tU)(I-tV)+p(D_X+D_Z)
           -pt(E_XF+E_ZF)+\frac{p^2}{d}F .
$$

### Necessity

Choose binary vectors $x,z$ with even weight, neither zero nor $u$, and $x\cdot z=1$. For instance mark positions 1,2 in $x$ and 2,3 in $z$. The Bell vector $(I\otimes X(x)Z(z))|\phi_d\rangle$ has $U=V=1$ and $F=-1$. It is killed by all four equal-label and complementary-label projectors because both displacement labels differ from zero and $u$. Its eigenvalue under $R^\Gamma$ is $q^2-p^2/d$. This is negative for $a>\sqrt d$. The partial transpose of a separable operator is positive, so O must be entangled there.

### Sufficiency

A positive partial transpose alone would not establish separability in this dimension. The following explicit decompositions supply the missing direction. For either $E=E_K$, both

$$ I-EF\qquad\text{and}\qquad I+F-EF $$

are separable.

1. For $I-EF$, group the labels in complementary pairs $\{i,j\}$. Inside the corresponding two-by-two product space the operator is identity minus the sum $|ij\rangle\langle ji|+|ji\rangle\langle ij|$. Average the unnormalized products $(|i\rangle+\xi|j\rangle)\otimes(|i\rangle-\xi|j\rangle)$ over the four fourth roots of unity. This gives exactly that block. All entries for different complementary pairs are the remaining diagonal product projectors.
2. For $I+F-EF$, choose one label uniformly and independently from each complementary pair, with amplitude $\sqrt{2}$ and an independent uniform fourth-root phase. Give the other label zero amplitude. For the resulting unnormalized $v$, the average of $|vv\rangle\langle vv|$ is $I+F-E-EF$. Equal indices have fourth moment two, distinct noncomplementary indices have joint second moment one, and complementary indices cannot both occur. Phases leave just equal multisets of indices. Adding $E$ completes the proof.

The positive residual $(I-tU)(I-tV)-q^2 I$ is separable since it is diagonal in joint **local** all-$X$ and all-$Z$ sign bases. The $p(D_X+D_Z)$ term is separable as well. Put $c=p^2/d$ and $h=pt/q^2$. The remaining operator equals

$$ (q^2-c)\,[I-h(E_XF+E_ZF)]+c\,[I+F-h(E_XF+E_ZF)]. $$

If $a\le\sqrt d$ then $q^2\ge c$. Also $2h=a(e^{2b}-1)=a((1+a)^{2/d}-1)\le1$. For the last inequality write $k=\sqrt d\ge4$. It suffices that $2\log(1+k)\le k^2\log(1+1/k)$. The right side is at least $k-1/2$, and $k-1/2-2\log(1+k)$ is positive at four and increasing thereafter. Each bracket is therefore a convex combination of its version with $h=0$ and the two single-projector cases proved above. All pieces are separable. Partial transpose back to $R$ to finish.

Thus O is separable **if and only if** $a\le\sqrt d$. Both exact boundaries include equality. The strict separation interval is nonempty for every even $m\ge4$.

## 6. A discriminating observation and a checkable example

Measure the product of $X$ on the whole first leg at zero field. Its expectation is $p/(d+p)$ in E and zero in O. To see this, in $R$ only the $X$ coefficient of that mask and the identity $Z$ coefficient can contribute. The mask belongs to E only. This probe touches every rung. For the four-rung example with $e^{2b}=7/6$, $a=(7/6)^8-1$ is about 2.4322, between two and four. The four-spin contrast is about 0.123 in Pauli units. Under the two-model hypothesis a total error strictly less than half that gap suffices to separate their predictions at the midpoint.

The entanglement in E in this interval can also be witnessed without trusting the two-model restriction. Project each leg locally onto its positive all-$X$ and all-$Z$ sector, then test the conditional maximally entangled fidelity against $1/L$. Require a verified positive selection probability, calibrated local projections and a joint error bound. The overlap at this example is about 0.2847 versus 0.25. This is a design for a controlled experiment.

No measurement with fewer than $m$ single-spin insertions can distinguish the models. For $m=4$ this fourth-order boundary is sharp. The interaction order is sharp as well for this correlation task. If two positive-temperature Gibbs states of Hamiltonians containing terms on at most three sites agree on all three-site marginals, the sum of their relative entropies is zero by the [Gibbs identity](limits.md). They must coincide. Under time reversal at zero field even the restriction to pair data excludes ambiguity for spin-half interactions below order four.

## 7. Scope and reproduction

The interchange proof applies to nonzero fields. The explicit separability thresholds use zero field. In the interior of the interval, strict entanglement and separability persist in a neighborhood of zero field. For E the filtered fidelity inequality is strict. For O the decomposition leaves a positive identity term $(q^2-c)(1-2h)I$. Identity is interior to the separable cone. Indeed a sufficiently small Hermitian perturbation in the product Pauli basis is absorbed as a positive linear combination of $I\pm P_A\otimes P_B$ and identity, each diagonal in local bases. Continuity of the finite Gibbs operator finishes this neighborhood claim.

### A certified open interval in field

The example also has a quantitative margin. Let $\epsilon$ bound the operator norm of the perturbation to the dimensionless exponent $-\beta H$. In the unnormalized convention of section 3, the change of $R$ has norm at most $M(e^\epsilon-1)$ with $M=q^2(1+a)^2$. To see this, interpolate the two Hermitian exponents and integrate the derivative of their exponentials. In the derivative formula $\int_0^1 e^{(1-s)K}(\Delta K)e^{sK}\,ds$, the two exponential norms multiply to $e^{\lambda_{\max}(K)}$. At interpolation parameter $y$, the top eigenvalue is bounded by the original maximum plus $y\epsilon$. The maximal eigenvalue of unperturbed $R$ is $M$ since $q(1+a)\ge1+t$ and the two projectors have a common vector.

For E the unnormalized margin of $\Phi_L-P_{\rm sector}/L$ is $B=q^2[(1+a)^2-(L+a)^2/L]$. The trace norm of this witness, embedded in the entire space by zero extension, is $L+1-2/L$. Here $P_{\rm sector}$ denotes the all-positive local sign sector. For O the identity reserve is $D=(q^2-c)(1-2h)$. In a Hilbert space of dimension $d^2$, the sum of absolute Pauli coefficients of a perturbation is at most $d^2$ times its operator norm, by orthogonality and Cauchy–Schwarz. A sufficient condition is therefore

$$
 z=\frac{1}{M}\min\left(\frac{B}{L+1-2/L},\frac{D}{d^2}\right)>0,
 \qquad \epsilon<\frac{z}{1+z}.
$$

This uses $e^\epsilon-1\le\epsilon/(1-\epsilon)$ for $0\le\epsilon<1$. With four rungs and $e^{2b}=7/6$, the two answers persist for $\epsilon<0.000124260292$. In particular the opposite answers and identical lower-order spectra hold together for any rung-symmetric fields with $\max_i\beta|\mathbf h_i|<0.000031065073$. This is a sufficient radius. Symmetry-breaking perturbations of small norm can preserve the two entanglement answers without preserving the measurement equality.

### Related work

[Entanglement marginal problems](https://quantum-journal.org/papers/q-2021-11-25-589/) study constraints on compatible states. [Thermal graph states](https://arxiv.org/abs/0909.5609) exhibit changes of entanglement type with temperature. [High-temperature Pauli bounds](https://arxiv.org/abs/2609.30149) concern universal full separability under interaction assumptions. [Hamiltonian learning from a dynamical structure factor](https://arxiv.org/abs/2611.15859) asks about recovery within specified models. The question here combines dynamics, all rung-symmetric fields and two different **exact leg-separability boundaries**. The model uses established commuting Pauli and maximally entangled state methods. This note makes no claim of priority or application to a specific compound.

The result establishes nonuniqueness for a class of many-spin interactions. It does not invalidate positive entanglement witnesses or show that a fitted Hamiltonian for a specific crystal is nonunique.

[Implementation](../quantum_ruler/rungs.py) · [Exact reference values](../reports/swaps.json) · [Independent spin-matrix checks](../tests/test_rungs.py) · [Complementary rotationally invariant constructions](limits.md)

```sh
python3 -S -m quantum_ruler swaps
python -m unittest tests.test_rungs -v
```
