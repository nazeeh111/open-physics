# Independent mathematical challenges

A successful solution needs the construction and the gap in one and the same physical theory for every compact simple gauge group. The first challenge below is spectral. The second is probabilistic. The third would supply a dynamical estimate along a particular route. The last deals with the physical identification. Another solution can bypass any intermediate criterion.

## 1. Raw measurements and the full spectrum

Let $H$ be a nonnegative self-adjoint generator on a complex Hilbert space. Set $C_{ij}(t)=\langle f_i,e^{-tH} f_j\rangle$. For fixed physical times $s,h>0$ and $0<r<1$, prove that

$$
r C(s)+C(s+2h)-(1+r)C(s+h)\succeq 0
$$

on every finite family in a dense linear span if and only if every real energy in $(0,-\log r/h)$ is in the resolvent of $H$. Include continuous spectrum. Specify the domain of the inverse. Determine separately what proves a one-dimensional kernel and a finite positive threshold.

**Test.** A diagonal operator with two zero levels and one positive level passes the sign test at a compatible rate. An identically zero Hamiltonian passes it at every rate. These distinguish the missing hypotheses. For the formal statement see [Acceptance.lean](formal/Acceptance.lean). The proof uses a bounded multiplier with scalar value $e^{-sE}(1-e^{-hE})(r-e^{-hE})$. It vanishes on the entire zero eigenspace.

## 2. Optimal assembly of conditional information

For two finite ordered lists $X,Y$ and common data $D$, assume the maximal correlation of $X_i,Y_j$ conditional on $D,X_{<i},Y_{<j}$ is at most $t_{ij}<1$. Find the largest possible maximal correlation of $X,Y$ given $D$ over all joint laws.

A proposed answer is obtained by applying the following two-coordinate matrices in decreasing order of the row and column indices.

$$
B_{ij}=(1-t_{ij}^2)^{-1/2}
\begin{pmatrix}1&t_{ij}\\t_{ij}&1\end{pmatrix}.
$$

Each acts on horizontal coordinate $i$ and vertical coordinate $j$. Let $K$ send the initial horizontal vector to the final vertical vector when the initial vertical vector is zero. The proposed optimum is $\|K\|/\sqrt{1+\|K\|^2}$ in the Euclidean operator norm. Prove the upper bound for arbitrary probability spaces of the kind specified in the paper, and exhibit a nonsingular Gaussian extremizer. Determine how the estimate changes if the correlation inequalities can fail on rare sets.

**Test.** Take three independent signs $X_1,X_2,Y_1$ and set $Y_2=X_1X_2Y_1$. Every opposite pair is unconditionally independent. Knowing either list determines the product of the other. A calculation using only the unconditioned pairs must fail. Compare the [proof](output/pdf/angles.pdf) and [exact matrix checks](checks/angles.py).

## 3. Estimates from the interacting field

### The fixed lattice test

**Open.** Take the Wilson measures on the matched history of [the single-lattice paper](output/pdf/words.pdf), with the original bare tuning and the noise coefficient of each individual blocking step. At each physical period first remove the ultraviolet cutoff, then let the period tend to infinity. Use a common subsequence for the fields and the marked observables. Fix one sufficiently fine level $j$, independent of the test and the period, and write $\nu_j$ for its infinite-volume law.

Let $a_j$ be one step in physical time, $\tau_k$ a translation by $k$ lattice units and $\Theta$ the time reflection with conjugation and link reversal. Find one $m_j>0$ in inverse time units such that every local gauge-invariant matrix polynomial $f$ satisfies

$$
\liminf_{n\to\infty}
\left(\mathbb E_{\nu_j}[(\Theta f)\tau_{2n}(1-\tau_2)^2 f]\right)^{1/(2n)}
\le e^{-a_j m_j}.
$$

Obtain the estimate from the dynamics. The displayed rate itself is spectral information. Positivity by reflection, an exponential bound after observing a coarser grid and exponential decay for a finite list of tests each leave this challenge open. A rate derived only for a different bare Gibbs law on that mesh does too.

One possible approach in §6 is a translation-covariant update preserving the joint law of the field and an optional static variable. Couple a field to its two-step translate with common fresh site randomness. Prove a strict expected contraction for a bounded discrepancy controlling squared polynomial differences. Also bound the sum of exponentially weighted lengths to the input sites needed for an output site, conditional on the **output** field and the static variable. The paper allows an integrable weight. Conditional control lets the path estimate be iterated. Test this on the [Ising columns and the dependent-path example](checks/words.py).

The [refinement comparison](output/pdf/lifts.pdf) and [physical identification](output/pdf/components.pdf) specify how this rate would give the sign in Challenge 1. The group, constructions and quantitative locality and matching inputs must remain the same. [OneLevel.lean](formal/OneLevel.lean) checks the abstract implication with its assumptions explicit.

### A three-strip alternative

This challenge is **open**. Use the actual four-dimensional Wilson distribution, the same bare tuning and the retained link kernels of [Finite conditional tests](output/pdf/collars.pdf). First take the finest index to infinity at fixed period $P$ in the reference physical length unit. The retained index $j$ has $b_j\sim(\log P)^{1/16}$. Use $R=\lceil b_j^{32}\rceil$ and $n=\lfloor(\log P)^{1/4}\rfloor$. The record $M(t)$ contains the links with both endpoints within $a_j\lceil R^{14}\rceil$ of time $t$, quantized at diameter at most $P^{-L}$ for fixed $L>4$.

For some fixed physical distance $d>0$, round it to $d_P$ on that grid. For $0\le k<n$ take simultaneous subsequential limits of the joint laws of

$$
D=M(-P/2+k d_P),\qquad X=M(-d_P),\qquad Y=M(0).
$$

Choose orders of the links and bounds $t_{ij}$ in the preceding challenge. At each pair and its prescribed prefixes $S=(D,X_{<i},Y_{<j})$ measure the failure by the expectation over $S$ of the following supremum over real functions of modulus at most one,

$$
\epsilon_{ij}=\mathbb E\sup_{g,h}
\left( |\operatorname{Cov}(g(X_i),h(Y_j)\mid S)|
 -t_{ij}\operatorname{sd}(g(X_i)\mid S)\operatorname{sd}(h(Y_j)\mid S)\right).
$$

For a lower limiting fraction $\alpha>0$ of the positions $k$, prove directly from the interactions that some fixed $0<\kappa_*<\infty$ and $\tau>0$ give

$$
\|K\|_{2\to2}\le\kappa_*,\qquad \sum_{i,j}\epsilon_{ij}\le P^{-\tau}.
$$

The field outside the specified conditioning data is integrated out. Uniformity is needed as $P$ grows, along a common refinement for the marked observables. Under the hypotheses of [Theorem 4.1](output/pdf/angles.pdf#page=8), the conclusion is a lower energy bound $\alpha\log(1+\kappa_*^{-2})/(2d)$ in each supported phase. All constants may depend on the group. The bound comes from a time displacement $2d$ in a reflected measurement.

### Alternative test using two conditional draws

[The two-sided test](output/pdf/cuts.pdf) replaces a uniform bound on the conditional tables by a cost for large responses. For each prefix, draw two independent pairs of links. Compare the product of their two likelihoods to the product after exchanging their second links. Half the absolute logarithm of this ratio is the response. Section 4 specifies the weighted tail integral. A positive fraction of the strip positions must have cost at most $e^{-\tau n}$ for a fixed finite allocation and some $\tau>0$. Proving that assertion on an actual Wilson trajectory is open.

Section 5 bounds the total squared hyperbolic tangent of the responses by a thermal trace via the chain rule for mutual information. The [calculation](checks/cuts.py) checks this identity on 108 conditional two-link tables from an order-two Wilson lattice. The [control with independent noisy signs](evidence/tests/cuts.log) illustrates why an extensive quadratic bound still permits almost perfect prediction.

**Tests.**

* Check the procedure on the massless limit in §5 of the same paper. Every single conditional coefficient is small. The constant mode and the Fourier limit obstruct the required estimate.
* Allow the boundary law to assign arbitrarily small probabilities. Replacing averaged covariance costs by unqualified bounds on typical rows can miss an exactly predictable rare event.
* On the alternative patch route, keep track of static components. A universal refresh estimate can fail in the [magnetic example](output/pdf/flux.pdf).
* A model with the same finite readings and a hidden massless sector invalidates any inference lacking a total set of physical vectors. The [information note](investigations/information.md) gives a second test using a whole finite set of observation times.

### Omitted links

For both the exact and noisy grids of [Locality after one observation](output/pdf/pinning.pdf), use the four-dimensional Wilson law with one face per unordered pair of axes. Prove exponential separation in the conditional law with the maximum over sampled pin sets taken inside the expectation. Then permit arbitrary different exterior values and a common change of density on the test set. The loss in distance should be at most logarithmic in the inverse coupling at fixed grid geometry.

Test the order of these operations on [the two-point example](checks/pinning.py). A total variation bound before reweighting can approach zero while the reweighted bound approaches one. The one-observation theorem concerns the bare law. The [history comparison](output/pdf/lifts.pdf) uses additional hypotheses and a different rate. Neither estimates the slow modes of the retained field itself.

### Three unnormalized integrals

For the same coupling and mesh on a spatial cube of side $P$, let $f(u)$ be log partition function at temporal length $u$. Choose $t$ an even integer with $t/\log P\to c>0$ in the reference length unit. Take the nonnegative difference

$$
X=f(t)-(2-t/P)f(P)+(1-t/P)f(2P).
$$

First take the lower limit in the finest index at fixed $P$, and write it as $X_P$. Can one obtain a bound $X_P\le P^{3-\delta}$ on unbounded selected periods for any fixed $\delta>0$? The [volume exponent theorem](output/pdf/cooling.pdf) gives the lower energy bound $\delta/c$ under its stated hypotheses. The same finite-period locality, ordered real moments and common matching must be justified for the Wilson trajectory.

The sign of $X$ alone follows from convexity in the time length. An estimate $X_P=O(P^3/(\log P)^q)$ with fixed $q>0$ would leave the exponent undetermined. A free massive field gives exponent $3-cm$ and tests the coefficient in the conclusion. A gapless field can have a thermal contribution going to zero per volume at every logarithmically decreasing temperature.

## 4. The common physical theory

For each group, identify one construction with the required local field content, covariance, positive energy, locality, vacuum, nontriviality and short-distance physics. Prove the reflection and analytic continuation statements, field normalizations and degree filtrations on the same hierarchy on which any infrared estimates are used. Match the observable words at fixed physical lags and show their span is dense. Specify which assertions use phase averages and why any selected phase inherits them. Prove finite positive spectral content by a nonconstant heat orbit or an equally strong argument.

**Test.** If a step substitutes a different subsequence or assumes all limiting phases are identical, supply the missing identification. If it merely gives $O_f(u^2)$ weight below energy $u$ for each fixed word $f$, compare with the measure $E e^{-E}\,dE$ on positive energies. That measure has the same small-window bound and reaches zero. The [source assessment](sources/AUDIT.md) and [Lean coverage](formal/README.md) locate the external and internal assumptions.
