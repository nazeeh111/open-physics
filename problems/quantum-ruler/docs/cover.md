# Two pairings can certify a whole ring

Choose an even number of sites. Cover them in two different ways by disjoint pairs. Require the union of the two pairings to be **one alternating cycle**. The readout in either setting asks whether *all* pairs in that covering passed their maximally entangled state tests in the same shot.

How much weight in every pure-state ensemble must involve all the sites together? For four qubits, can one force a high Schmidt rank on several cuts **in the same components**, even if the bad cut changes from term to term?

The two probabilities suffice to give **sharp** answers to both questions under the assumptions below. A dual bound rules out every decomposition below a given weight. A mixture of up to three explicitly described states attains a matching upper bound. The [calculator](../quantum_ruler/cover.py) checks both sides without enumerating partitions or building a many-body density matrix.

[Germanium application](valence.md) · [Four-site input](../examples/cover.json) · [Asymmetric test](../examples/skew.json) · [Eight sites](../examples/eight.json) · [Matrix checks](../tests/test_cover.py)

## Statement

There are $2m$ distinguishable sites of local dimension $d$, with $m,d\ge2$. Each edge tests a rank-one maximally entangled vector of its two sites. The product over edges of the first matching gives a unit vector $X$, and the second gives $Y$. Edge frames need not be known or mutually consistent, but each effect must be a calibrated projection or have an explicit error allowance. The same reduced state $\rho$ must apply in both settings. Write $P_V=|V\rangle\langle V|$ and assume only
$$
 \operatorname{tr}(\rho P_X)\ge p,\qquad \operatorname{tr}(\rho P_Y)\ge q.
$$

A split pure state is a product across at least one nontrivial bipartition of the $2m$ sites. No restriction applies within a block. A mixture of such products, with cuts changing from term to term, is biseparable. Genuine weight is the weight of pure vectors that are not split. We want a lower bound in **every** ensemble, minimized again over all compatible states and allowed test frames. All sharp examples can use aligned maximally entangled bonds. Thus if the bonds are known to be ordinary qubit singlets the same optima apply. Extra known constraints on the state or frames can strengthen the result.

Put
$$
 c=d^{1-m},\qquad
 h_a(t)=\frac{1+at+\sqrt{(1-at)^2+4c^2t}}{2},\qquad 0<t\le1 .
$$
After putting the larger probability floor first, $x=\max(p,q)$ and $y=\min(p,q)$, define
$$
 W_a(x,y)=\max\left(0,\sup_{0<t\le1}
  \frac{x+t y-h_a(t)}{h_1(t)-h_a(t)}\right).
$$

**Theorem.** For compatible floors, the sharp minimum genuine weight is $W_{1/d^2}$. When $m=d=2$, the following additional minima hold. Schmidt rank of a pure vector across a cut is the number of nonzero singular values of its coefficient matrix when sites on either side are grouped together. The two matching cuts split the square into its two rows and into its two columns. The remaining pair cut separates the two diagonals.

| $a$ | Property required of each counted component, four qubits | Largest sum on components lacking it |
|---|---|---:|
| $1/4$ | All four joined, no product across any cut | $5/4$ |
| $1/2$ | Rank at least three across **all three** pair cuts | $(6+\sqrt{20})/8$ |
| $3/4$ | Rank four across **both** matching cuts and at least three across the diagonal cut | $(7+\sqrt{17})/8$ |

The thresholds in the last column are $h_a(1)$. A violation of a row forces weight $W_a$ on that row's property. Individual minimizers can differ between rows. Full rank means that a fourth direction is mathematically unavoidable. It need not be large or make the state maximally entangled. A singleton split cannot have rank above two on a pair cut.

**Example.** The hypothetical eight-site lower probabilities 0.55 and 0.55 force over 76.12% genuine eight-site weight. Here $c=1/8$, the maximum unrestricted sum is $1.125$, and a split component has sum at most $1.0202847076$. This is a design for a new experiment. It assumes both all-pair tests, including any closing bond required by the cycle.

## Proof of the support bounds

### One loop fixes the largest overlap

A normalized maximally entangled pair has coefficient matrix $U/\sqrt d$ for a unitary $U$. Contract the two matchings. Each of their $2m$ edges contributes $1/\sqrt d$. Following the indices around the single cycle leaves the trace of a product of unitaries, with transposes and conjugations according to orientation. This product is unitary. Therefore $|\langle X|Y\rangle|\le c$. Equality holds with identity matrices on every edge, or for ordinary singlets around an even qubit loop after choosing the overall phase. With several loops the contraction has several traces, and the following cut proof also changes. The instrument rejects disconnected inputs.

For any pure state $\psi$,
$$
 p_\psi+t q_\psi
 =\max_{|z|^2+|w|^2=1}|\langle\psi|zX+\sqrt t\,wY\rangle|^2 .
$$
The squared norm of this combination is at most $A^2+2cAB+B^2$ for $A=|z|$, $B=\sqrt t\,|w|$. Maximizing the quadratic form gives $h_1(t)$, with equality in the aligned case.

### Every possible split

For a fixed cut the best squared overlap of a product with a vector is the squared largest singular value of its coefficient matrix on that cut. Use the same letters for vectors and matrices. If the cut crosses at least one bond of each matching, both probabilities are at most $1/d$. Their weighted sum is at most $(1+t)/d\le1\le h_{1/d^2}(t)$.

The remaining case preserves every edge of one matching, say $X=uv^\dagger$ with $u,v$ unit vectors. The right-hand basis has been conjugated to use matrix notation. If $k$ edges of $Y$ cross this cut, then $k$ is even and at least two by connectivity. The singular values of $Y$ are $d^{-k/2}$ with multiplicity $d^k$. Indeed internal pairs factor out and each crossing pair has a flat Schmidt spectrum. It suffices to prove, for arbitrary phases of the two terms,
$$
 \|zX+\sqrt t\,wY\|_{\rm op}^2 \le A^2+2cAB+B^2/d^2. \tag{1}
$$

For $k\ge4$, separate the right-hand direction $v$ from its orthogonal complement. Multiplying the matrix by its adjoint splits the result into two positive matrices. The first has norm $\|zu+\sqrt t\,wYv\|^2\le A^2+2cAB+B^2/d^k$. The second has norm at most $B^2/d^k$. Now $2/d^k\le1/d^2$.

The delicate case is $k=2$. The two crossings cut the loop into two paths containing $j$ and $m-j$ full $X$ bonds. Let $\Pi$ project onto the range of $Y$ on the left. It fixes the internal $Y$ pairs and leaves the two endpoint sites free. Set
$$
 a_L=\|\Pi u\|=d^{1-j},\qquad a_R=d^{1-(m-j)},\qquad
 \|Yv\|=a_R/d,\qquad a_L a_R/d=c .
$$
For the first equality contract the $j$ internal $X$ bonds against the $j-1$ internal $Y$ bras. Each contraction of a middle pair replaces two normalized bonds by one normalized bond times $1/d$, as follows by multiplying their unitary matrices. The right-hand path has the same rule. No alignment of endpoint frames is needed.

Put $\ell=\sqrt{1-a_L^2}$. For a left unit vector with projection lengths $r,s$ into $\Pi$ and its complement, use $|u^\dagger z_L|\le a_L r+\ell s$, $|(Yv)^\dagger z_L|\le a_R r/d$ and $YY^\dagger=\Pi/d^2$. Its quadratic form in the positive matrix of (1) is bounded by that of the real symmetric matrix
$$
 M=\begin{pmatrix}
 A^2 a_L^2+B^2/d^2+2ABc&
 A^2 a_L\ell+AB a_R\ell/d\\
 A^2 a_L\ell+AB a_R\ell/d&A^2\ell^2
 \end{pmatrix}
$$
on $(r,s)$. For $b=A^2+2cAB+B^2/d^2$, both diagonal entries of $bI-M$ are nonnegative and
$$
 \det(bI-M)=A^2B^2\ell^2(1-a_R^2)/d^2\ge0 .
$$
This proves (1). In particular one cannot replace the path argument just by counting crossing bonds. The small overlap around the whole loop matters.

After maximizing over $z,w$ the upper bound is the top eigenvalue of
$$
 \begin{pmatrix}1&c\sqrt t\\c\sqrt t& t/d^2\end{pmatrix}.
$$
If the split preserved $Y$, exchange the matching roles. The resulting matrix has the same determinant and trace $t+1/d^2\le1+t/d^2$. Its largest eigenvalue is no larger. This proves the required support for every cut, including noncontiguous sets of sites.

### The stronger four-site conditions

For four qubits consider the cut preserving the two $X$ dimers. On this cut $X$ is rank one and $Y$ is maximally entangled in dimension four. To bound a rank-$r$ probe, project the left side onto any subspace of dimension $r$. The squared norm of the projected $Y$ is $r/4$. That of $X$ is at most one. The cross term before multiplication by $2AB$ is bounded by $1/2$ because $X$ is a product and $Y$ has operator norm $1/2$. Maximizing gives $h_{r/4}(t)$. The reversed cut again has smaller or equal trace. On the diagonal cut both targets are maximally entangled in dimension four. Rank at most two gives weighted sum at most $(1+t)/2\le1$. This covers all ways a counted rank property can fail.

### Why the bounds are attained

Choose aligned targets with inner product $c$. Isolate one $X$ dimer as the entire left side of a cut. Let $Y'$ be $Y$ projected onto that dimer's $X$ state on the left. It has squared norm $a=1/d^2$ and overlap $c$ with $X$. For the stronger four-site conditions take instead a rank-$r$ projector containing the $X$ dimer, so that $a=r/4$. For an unrestricted vector take $Y'=Y$ and $a=1$. The projected $X$ is unchanged, and the same two-by-two matrix now gives equality. The restricted examples are products across that cut when $r=1$ and have rank at most $r$ otherwise.

A convenient exact state for any rational $u\ge0$ is
$$
 \psi_a(u)=\frac{X+u(Y'-cX)}{\sqrt{1+(a-c^2)u^2}},\qquad
 (p_\psi,q_\psi)=\frac{(1,[c+(a-c^2)u]^2)}{1+(a-c^2)u^2}.
$$
The support direction $t$ uses $u=tc/[h_a(t)-t(a-c^2)]$. If $a=c^2$ simply take $X$. For the unrestricted balanced support one obtains $\psi_1(1/(1+c))\propto X+Y$. One may interchange $X,Y$ throughout.

## From one direction to the exact weight

Write $K_a$ for the convex hull of attainable restricted score pairs for aligned targets, with all componentwise smaller pairs adjoined. Define $K_1$ similarly for unrestricted inputs. For at most $w$ weight on vectors having the required property, the allowed lower floors are precisely
$$
 (1-w)K_a+wK_1 .
$$
In one direction this follows by padding the free part with restricted terms. In the other direction an explicit mixture realizes at least the desired floors and assigns at most $w$ to the required components. Taking the closure is harmless since both underlying sets of states are compact. Work with downward-closed sets extended to negative coordinates during separation. Every finite separating normal must be nonnegative. By symmetry its larger coefficient belongs with the larger floor. Normalize the coefficients to $1,t$.

Since aligned targets attain the upper supports for every direction, every allowed choice of frames has its downward score regions inside these aligned regions. The support inequalities are thus necessary for every admitted model and sufficient for the aligned one. The directions with $t=0$ are just the individual probability limits. The positive directions give $W_a$ exactly. The interpretation is a sharp lower limit **over the specified uncertainties**, including unknown local frames, not a prediction of a unique ensemble.

For a compatibility check put $b=(1+c)/2$. If $x\le b$, the balanced unrestricted state suffices. If $x>b$, use
$$
 g_a(x)=\left(c\sqrt{x}+\sqrt{(a-c^2)(1-x)}\right)^2 .
$$
The largest possible second probability is $g_1(x)$ in that range. This follows by decomposing a normalized $Y$ along $X$ and its complement. The upper endpoint decreases with the first probability above $b$, and increases with the allowed overlap up to $c$. Purification or concavity covers mixed states. Thus $y>g_1(x)$ gives **inconsistent**, not an entanglement claim. Equality on this exposed arc, including $x=y=b$ and excluding $x=1$, forces full required weight for every profile because $h_a(t)<h_1(t)$ for $t>0$. At $x=1$ the first covering itself attains $y=c^2$.

## What the machine checks

[The certificate](../reports/cover.json) gives probability floors, restricted norms and weights. In the usual mixture case it supplies a supporting direction $t$, two amplitude ratios $u,v$, a fraction $k$ of the restricted part with reversed orientation, and an unrestricted weight $w$. With $X$ aligned to the larger floor the mixture is
$$
 (1-w)[(1-k)P_{\psi_a(u)}+k P_{\psi_a^{\rm rev}(u)}]+w P_{\psi_1(v)}.
$$
The verifier checks that its exact rational scores meet both floors. Its lower bound is the displayed support ratio with **both** support values rounded upward by integer square roots. The ratio is nonincreasing in either cap when its numerator is positive and the requested score does not exceed the unrestricted cap. The two bounds must agree within $10^{-14}$ before final display rounding. A negative lower bound is replaced by zero.

The three elementary certificate modes use the first covering alone, a restricted vector with squared $X$ overlap $x$ and second score $g_a(x)$, or the exposed unrestricted arc. For the restricted vector take the normalized combination of $X$ and $Y'-cX$ with squared component weights $x,1-x$. If $a=c^2$ the first covering already works in this case. Radical comparisons are made by squaring only after checking signs.

The proposer first tries the equal-weight face using the two orientations. If needed it bisects the direction to find a chord between the two arcs. This is a search for a short certificate, not an assumption that numerical optimality implies a proof. A search that fails the precision target stops without a verdict. The integer square root precision grows with the bit length of the inverse overlap times the inverse direction weight. The balanced exposed endpoint is checked exactly. A positive lower bound below the usual twelve decimal places is also given as an exact rational under `positive_lower_below_display_resolution`. Extreme inputs can still exceed machine resources or the search budget. The [tests](../tests/test_cover.py) compare the singular values for every bipartition of small rings, use independent local frame rotations, reconstruct attaining states and disable the proposer during verification.

**Why adapt the direction?** The [asymmetric control](../examples/skew.json) has floors 0.995 and 0.312. Their sum 1.307 misses even the balanced rank-three threshold 1.30901699. The optimized unequal-weight proof forces more than 92.63% rank at least three on every pair cut and over 85.81% with both matching ranks four and diagonal rank at least three. In contrast 0.995 and 0.254 admit a mixture of the two dimer products. These deliberately extreme numbers test the mathematics only.

## Run it

```sh
python3 -S -m quantum_ruler cycle --pairs 2 --first .78 --second .66
python3 -S -m quantum_ruler cycle --pairs 4 --first .55 --second .55
python3 -S -m quantum_ruler verify examples/skew.json reports/skew.json
python3 -S -m quantum_ruler verify examples/eight.json reports/eight.json
python -m unittest tests.test_cover -v
```

Use [`qr-cover/1`](../examples/cover.json) to supply two complete matchings on identical sites. The program walks the alternating cycle and rejects repeated labels, shared edges and separate loops. Each observation must lower-bound the probability of the **joint** event. Multiplying marginal probabilities is unsafe. Given a lower detected probability $l$, a false-positive allowance $f<1$ with effect $E\le f I+(1-f)P$, and a further probability debit $e$ after inversion, supply `reported_lower`, `false_positive_cap` and `additional_debit`. The true floor is $\max(0,(l-f)/(1-f)-e)$. Include all timing, calibration, representation and assignment costs. Reporting no additional cost is an explicit assumption.

This is a two-setting measurement with joint pair projections. Such a test can itself entangle sites. It certifies the input only under the specified effect model. An uncontrolled entangling gate before the test can invalidate the conclusion.

## Prior work and scope

[Terhal and Horodecki](https://arxiv.org/abs/quant-ph/9911117) developed Schmidt number for mixed states. [Tóth and Gühne](https://arxiv.org/abs/quant-ph/0405165) showed the power of two measurement settings for genuine multipartite witnesses. [Singh et al.](https://arxiv.org/abs/2302.09383) study genuine entanglement of RVB ladder states through polynomial representations. [Parez et al.](https://arxiv.org/abs/2212.11740) study separability of subregions, and [Lyu et al.](https://arxiv.org/abs/2505.18124) study multiparty entanglement on loops in spin liquids. The result derived here concerns an adversarial mixed input and two particular joint probabilities, with arbitrary changing cuts. The search through 30 December 2026 UTC is not a systematic priority review.
