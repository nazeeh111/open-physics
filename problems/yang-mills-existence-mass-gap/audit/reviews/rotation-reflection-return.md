# Transverse replication, angular flux and phase support

**Verdict.** Sections 2–4 and 6 pass as conditional mathematical statements on the frozen manuscript SHA-256 `b36d6c9991b92ed8394487fd3a655a95f2831c11e9ef4802e945ba084d561d07`. I verified Stack+ packet `781e52c096725e2bfd26a6c223ab0052e090024196dc981aaf8ca964aaa91b01` with the current source before review. This report also gives a stronger projection estimate and a negative test for deriving the necessary upper bound from conditional information. The real-time iteration in §5 is a separate assignment. The strict two-row estimate remains open in the Wilson trajectory.

## Checks of hypotheses and proof

* For fixed exterior words the buffered vector has a strip of analyticity under spatial translations by the forward cone. Its translates lying wholly on the far side of the chosen transverse plane suffice for totality by analytic uniqueness. The exterior words on opposite ends remain a finite list with fixed padding in the transverse direction and separation bounded below, even though their transverse spatial diameter grows with the number of repeated slabs. Only that fixed-list estimate is used. The Cauchy–Schwarz exponent is $1/(4n)$ since Jensen gives the lower bound $\|S\xi\|^{2n}$, while the transverse norm is the square root of a $4n$-point function for a single stress insertion per slab.
* For the row test the two signs from longitudinal reflection of the same mixed component cancel after transverse doubling. The two-column slab is self-adjoint. Its even moments are exactly the row values. Gapped decay follows by retaining unit padding around a pair, taking the two off-vacuum blocks with at least one heat factor, and separately rotating the vacuum element to a two-point function of centered fields. The prefactor is independent of $h$ by the assumed fixed-width two-insertion estimate.
* In the original projected pair bound, if $|s|<h/5$, then $p\ge\sqrt{21}h/10>2h/5$. Thus both signs of $s+p$ have the required lower separation with $p$ kept positive. The cross-cell bound is $h/6$ before normalization, so $h/32$ per side is available. Tensor labels remain orthogonal real contractions. Norms, rather than matrix elements of scaled spectral projections, are needed at this step.
* The angular identity for the radial window tests only separated words and supports. For $A$ rotating $w$ to $v$ with $u$ fixed, it recovers exactly $T(u,v)$, regardless of an overall Ward sign. The shell factor is $r^4|\zeta'(r)|$ after integrating in polar coordinates. Hence the constant is bounded by $2\pi^2(2/3)^4<4$. The difference of opposite rapidity-$\log 2$ boosts yields $2\sinh(\log 2)=3/2$ and $2\sinh(\log 2)\cosh(\log 2)=15/8$ for the two types of components. The factor $1/2$ in the heat radius follows from the forward cone and the two boosted generators commuting with the original Hamiltonian. The Wick factors and $u\cdot v=0$ identify the diagonal combination. For the frozen constant, $4\cdot32^8=2^{42}$ and $2^{42}\cdot96\cdot2^{-49}=3/4$.
* At revision `319ecd5274241200b27bb5b143a59133fd670ea6` of the local assessment checkout, the angular test matches `Euclid/Stress.lean` lines 72–98, and the infinitesimal tensor law matches `EveryPhase/Tensor.lean` lines 100–107. The Lorentz **label** $T^{\mathrm M}_{0i}$ is $+i\,T^{\mathrm E}_{0i}$ by that file's definition of $M$. When expressing the Euclidean insertion in terms of the Lorentz field the inverse factor is $-i$. The direction of conversion is worth making explicit to avoid confusion. Only the relative diagonal signs and absolute norms enter the proof.
* The uniform fixed-list slab estimate corresponds to `OS/Slabs.lean` lines 17–24, 107–113 and `EveryPhase/Pack.lean` lines 201–206. The source gives the larger growth $C^k (k/r)^{Qk}$ on length $k$. Applying this directly to $4n$ insertions would leave an unbounded root when $Q>0$. In `Phase/Mixture.lean`, the selection certificate supplies decomposition and chosen whole-word values at every character. `Resolution.Out.support` and `.weak` give full support and continuity, while `Resolution.barycenter` gives the unselected average on a distinct configuration. This works at the exact row geometry, including coordinate ties. Uniform lower bounds for probabilities of individual characters are unnecessary. On any phase with temporal translation covariance and reflection positivity, $Z_n^2\le Z_{n-1}Z_{n+1}$ also follows directly by reflection pairing words of $n-1$ and $n+1$ columns, with $Z_0=1$. Nonnegative roots therefore increase. These observations depend on the actual whole-word phase assumptions and the order of limits.
* A selected estimate for each fixed $n$ can be obtained after a generic approximation and passage to the continuum. A strict bound must survive the subsequent $n$th-root limit. Neither convergence at fixed $n$ nor conditional independence past a collar gives the required upper bound on these roots.

## Improved projected pair lemma

Take the angular cutoff derivative supported on $13h/20\le |y|\le 2h/3$ and normalize $h=1$. Rotate the spatial displacement to $p e_1$ and put $s=|y_0|$. The two possible time offsets are $\sigma s$, $\sigma=\pm1$. The pair lemma allows any transverse plane beyond both points, including a plane in the spatial displacement direction.

1. If $s\le1/4$, then $p\ge3/5$. Put $g=(1-s)/2$, $Q=(1+s)/2$, $b=Q/p$ and $D=2-g$. Reflect across $x_1=D/(2b)>p$ and order along $e_0+b e_1$. In each cell, before normalization, the four projected times relative to its center are
   \[
            0,\quad Q+\sigma s,\quad D-Q+\sigma s,\quad D.
   \]
   These are already ordered, with every gap including the intercell gap at least $g$. Since $b\le25/24$ and $g\ge3/8$, all normalized gaps exceed $1/4$.
2. For $1/4\le s\le1/2$, take $D=1-s/2$. Reflect across $x_2=D/(2\epsilon)$ and use $e_0+\epsilon e_2$. The relative times are $0,\sigma s,D,D+\sigma s$. The unnormalized minimum spacing is at least $\min(s,1-3s/2)\ge1/4$, including the worst case of consecutive opposite signs.
3. For $1/2\le s\le2/3$ use that same transverse geometry with $D=s/2$. The unnormalized minimum spacing is at least $\min(s/2,2-5s/2)\ge1/4$.

In the last two cases first let $n$ increase with $\epsilon$ fixed. The exterior cost depends on $\epsilon$ but its root tends to one. Then let $\epsilon$ decrease to zero. The norm $X$ is continuous at positive arguments by splitting at a fixed smaller padding, applying norm continuity of the heat operator away from zero and using the uniform one-insertion norm bound. The angular inequality improves to $X(h)\le4h^4 X(h/8)^2$. Consequently $Y(t)=2^{26}t^4X(t)$ satisfies $Y(8t)\le Y(t)^2$, and $h^4 B(h)<2^{-33}$ suffices in the same argument.

## A rare-line countertest

On $\mathbb Z^4$ take independent stationary pairs of independent chains $Y^i,S^i$ on each line parallel to the $i$th coordinate. Their stationary laws are Bernoulli of mean $\rho>0$ and uniform on $\{-1,1\}$, respectively. Both transition matrices are $(I+\Pi)/2$, where $\Pi$ resamples the corresponding law. These are strictly positive nearest-neighbor Gibbs fields with vanishing conditional information past a separating collar. Reflection positivity at coordinate planes follows from reversibility and the nonnegative transition spectrum on lines crossing the plane. Other lines are independent and occur in reflected pairs. The correlation contraction on any single line is $1/2$, uniformly in $\rho$.

Use the unnormalized difference $\Delta_i S(z)=S(z+e_i)-S(z-e_i)$ and the symmetric lattice observable
\[
         J_{ij}=\Delta_j(Y^i\Delta_i S^i)+\Delta_i(Y^j\Delta_j S^j).
\]
Under signed coordinate permutations $J_{01}$ has the mixed component's reflection parities. Take $h=2$ and spacing four. The two spatial rows are independent. In a single row all summands using the $i=1$ lines vanish in expectation because their time coordinates $t\pm1$ single out independent centered lines. In the $i=0$ terms expand the two lines shifted by $\pm e_1$. Only even counts on each line survive. For ordered even times $t_1<\cdots<t_{2m}$ spaced by at least four, the moment of $Y\Delta S$ equals
\[
 \rho\prod_{j=2}^{2m}[\rho+(1-\rho)2^{-(t_j-t_{j-1})}]
 \prod_{j=1}^m[-(3/4)^2\,2^{-(t_{2j}-t_{2j-1}-2)}].
\]
Indeed the even sign moments of $S$ pair consecutive times by conditioning from the last time backward, and the stencil supports are disjoint and remain ordered. The formula follows by expanding the differences. Every surviving sign in the one-row sum is therefore $(-1)^n$. Taking all terms from one line gives a lower bound for the absolute value. Consequently
\[
          Z_n=O_n(\rho^2),\qquad
          \liminf_n Z_n^{1/(4n)}\ge 2^{-4}(3/8)=3/128.
\]
This example lacks continuum Ward laws. It rules out a uniform estimate based only on arbitrarily small fixed lists of row values, exact collar conditioning, lattice reflection parities and uniform relaxation of the constituent chains.

Run `python3 -B work/dynamics-resume/rotation_reflection_audit.py` (SHA-256 `459d3ebf930c20f6696d1e68c83d7b899634a1286b6b525314a543adfe255f66`). The independent exact-arithmetic tests passed on 16,004 tilted adjacent-cell pairs, both signs in each cell, and 1,020 assignment tests of the line formula against direct finite-state expectation. These finite checks support the proofs above. They do not certify the selected physical row bound.
