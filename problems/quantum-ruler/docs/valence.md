# Four germanium spins, two ways to pair them

Which arrangements of entanglement could account for the joint singlet probabilities reported by [Wang et al.](https://doi.org/10.1038/s41534-023-00727-3) on a square of four quantum dots?

**The strongest result depends on whether the readouts see a common state.** For the ramp starting with horizontal dimers, suppose the two true joint probabilities on one ensemble exceed or equal 0.76 and 0.64. That charges two percentage points against each printed mean. At least **60%** of every pure-state ensemble must be genuinely four-site entangled. At least **8.76%** must have Schmidt rank four across both the horizontal and vertical cuts, and rank at least three across the diagonal cut, all in the same components. No spin Hamiltonian, symmetry of the state or restriction to the total-spin-zero subspace enters this inference.

A second result survives different ensembles for the two readout settings. Apply a fixed randomized operation to obtain one two-spin state from each experimental program. With an illustrative **five** percentage points of total error on each mean, the horizontal-start ramp supplies at least **0.12 more concurrence** than the exchange-pulse program. This compares the entanglement of the two outputs of the specified operation. It does not establish a decrease in every entanglement measure of the input.

The original pair states can also be compared directly. For one common input to both horizontal-start readouts, deducting 0.03 per mean still places every side pair above both diagonals in concurrence. The [pair-order theorem](order.md) supplies an upper limit on **each unmeasured pair**, even with independent choices of measurement axes on every bond. A separate [third-setting design](routing.md) uses a weaker diagonal signal and asks what a randomized protocol could export.

The numbers are sensitivity results. The paper does not supply these simultaneous error bounds. No new measurement was made. The [instrument](../quantum_ruler/valence.py) exposes the dependence on the chosen error and on the assumption that the two measurements concern one state.

[Source numbers](../quantum_ruler/data/valence.json) · [General theorem](cover.md) · [Proposed diagonal measurement](routing.md) · [Matrix tests](../tests/test_valence.py)

## Which data enter

[Wang et al., arXiv:2208.11505v1](https://arxiv.org/html/2208.11505) describe four hole spins in a two-by-two Ge/SiGe array at a field of 1 mT. Labels 1 through 4 run around the square. Each number below is a reported mean probability that **both pairs** read singlet in one setting. The horizontal matching uses 12 and 34. The vertical one uses 23 and 14. They are alternatives on repeated preparations. No shot tests the two directions simultaneously. No product of marginal probabilities is used.

| Preparation | Horizontal | Vertical | Source |
|---|---:|---:|---|
| Ramp from horizontal dimers to comparable exchanges | 0.78 | 0.66 | Supplement S7, Fig. S9 and main Fig. 5a |
| Ramp from vertical dimers to comparable exchanges | 0.72 | 0.66 | Supplement S7, Fig. S9 |
| Horizontal dimer initialization and an extra exchange pulse on 23, about 25 ns | 0.13 | 0.21 | Text accompanying Fig. 5d–h |

The published [article](https://www.nature.com/articles/s41534-023-00727-3) gives the approximate saturation range and the exchange-pulse means. The [preprint](https://arxiv.org/html/2208.11505) supplies the split by initial state in Supplement S7. There is a source ambiguity. The S7 prose uses overlapping indices 23 and 12 on the two vertical numbers. We interpret these as 23 and 14, following the S9 caption, main text and Methods. If that identification fails, withdraw the corresponding comparison. The caption gives ramp lengths 140, 141, 140 and 140 ns. We use no equality of ensembles based solely on those labels.

The Methods describe sequential charge identification on 34 then 12, or 23 then 14. The two analyzer sequences can change the effective state before its measurement. The supplement discusses storage, nonideal pulses, spin-orbit effects and leakage. A fit error on an exchange or the shot count in a different histogram cannot calibrate these means. Treat each row as a mean over a specified program and dwell schedule. No assertion is made at every dwell time. The [public data record](https://doi.org/10.5281/zenodo.7016327) lists the underlying archive. We used the printed summaries, without extracting or fitting its shot records. These are deliberately not assigned a confidence level.

### Assumptions to choose

* **Separate ensembles.** For each row choose one measurement direction at random and use the corresponding ensemble from the experiment. Assume four correctly identified spin qubits at the comparison time, rank-one singlet effects in known local bases and a joint interval on each true premeasurement probability. The two directions can have different input states. This supports the randomized output test.
* **Common state.** One reduced four-qubit state describes the two directions within their declared transfer errors. This stronger assumption allows the [two-covering theorem](cover.md). Each pair projector can have its own maximally entangled frame. The two settings test the same four sites. Local frame variation across different trials must preserve this measurement model, or be charged to the transfer error.
* **Common state and consistent axes.** One choice of spin basis per site makes all four edge projections ordinary singlets. This additional condition allows the total-spin, rotation, dwell and diagonal calculations. A spin-orbit interaction in the preparation alone need not invalidate these kinematic statements. A loop of inconsistent measurement axes would.

For spin loss, charge fluctuations or leakage from the two-level encoding, justify the qubit reduction and its errors independently. A measurement that filters different charge sectors in different directions may have no common input interpretation. All nuisance limits must include rounding, assignment of pairs, readout backaction before isolation, selection, drift and statistical uncertainty. Separate ensembles permit different prepared states. They do not permit uncalibrated replacement of a joint two-pair effect by an arbitrary measurement.

## Rank across both directions

The [two-covering result](cover.md) allows a different deficient cut in every component. For a pure vector the Schmidt rank is the minimum number of product terms needed across a specified cut. Rank four on a two-qubit versus two-qubit split is full rank. It can be witnessed even though the number of measured settings is only two.

The following lower bounds are percentages rounded down. With a common absolute debit $e$ use $p=\max(0,p_{\rm printed}-e)$ and $q=\max(0,q_{\rm printed}-e)$ as lower floors. These weights are sharp subject to the two floors alone. The later two-sided tests retain more assumptions.

| Start | $e$ | Genuine four-site | Rank at least 3 on all pair cuts | Rank 4 on both matching cuts and at least 3 on the third |
|---|---:|---:|---:|---:|
| Horizontal | 0, central values only | 76.00 | 68.58 | 45.26 |
| Horizontal | 0.02 | 60.00 | 47.63 | 8.76 |
| Horizontal | 0.05 | 36.00 | 16.22 | 0 |
| Vertical | 0, central values only | 52.00 | 37.16 | 0 |
| Vertical | 0.02 | 36.00 | 16.22 | 0 |
| Vertical | 0.05 | 12.00 | 0 | 0 |

The all-site threshold is $p+q>5/4$. The stronger thresholds for the sum are $(6+\sqrt{20})/8$ and $(7+\sqrt{17})/8$. Here the sum gives the optimal weight because both observations lie on the balanced part of the respective boundaries whenever that bound is positive. The [machine certificate](../reports/cover.json) verifies this with a matching constructive upper bound. At $e=0.02$ the genuine-weight minimum is attained by a mixture with 60% symmetric resonating state, 28% horizontal dimer product and 12% vertical dimer product. The true probabilities in this mixture are 0.76 and 0.64. The two stronger minima use different constructions. Do not add the percentages.

For the horizontal start the positive genuine-weight guarantee disappears at $e=0.095$. For the vertical start it disappears at $e=0.065$. At each boundary a mixture of the two dimer products fits. An error budget that erases an exclusion does not show that the actual state is separable.

A frame consistency check requires only the two probability floors. For rank-one targets, purify the input and project it onto each target, keeping the other systems. The angle between the two normalized projected vectors is at least the projective angle between the targets. The triangle inequality with the purification gives
$$
 |\langle X|Y\rangle|\ \ge\ \max\{0,\sqrt{pq}-\sqrt{(1-p)(1-q)}\}.
$$
For maximally entangled qubit bonds the overlap is one quarter the absolute trace of the unitary product around the square. The normalized absolute trace must therefore be at least 0.88799 at the first two central values. This constrains a loop of measurement frames. It is not evidence of a particular magnetic flux.

## Exact price of changing the input

Suppose the horizontal and vertical tests actually use states $\rho_x,\rho_y$ in consistent singlet axes. Write $X,Y$ for the two unit dimer products and choose signs so that $\langle X|Y\rangle=1/2$. Let $D_{\rm tr}(\rho,\sigma)=\|\rho-\sigma\|_1/2$. What is the smallest possible distance between the two input states if **both are biseparable** and each has to supply only its own probability floor?

$$
 \boxed{\,d_{\min}=\frac{2}{\sqrt3}\max(0,p+q-5/4)\,} .
$$

Indeed the sum of the two separate expectations is the expectation of $P_X+P_Y$ in the mean state plus the trace of $(P_X-P_Y)(\rho_x-\rho_y)/2$. The latter is at most $(\sqrt3/2)D_{\rm tr}$, since $P_X-P_Y$ has nonzero eigenvalues $\pm\sqrt3/2$. The first term is at most $5/4$ on a biseparable mean. With distance at most $\Delta$, the mean state has at least $\max(0,4p+4q-5-2\sqrt3\,\Delta)$ genuine weight, provided the premises are feasible.

For equality take both states to be mixtures of $P_X,P_Y$, using horizontal weights
$$
 a=\max(0,(4p-1)/3),\qquad b=\min(a,4(1-q)/3).
$$
These weights meet the respective floors and differ by $4\max(0,p+q-5/4)/3$. Their trace distance is $(\sqrt3/2)(a-b)$, proving sharpness even when biseparable decompositions are unrestricted.

For example, without a common input the two split mixtures with horizontal weights $53/75$ and $34/75$ give exactly 0.78 for the first measurement and 0.66 for the second. The pair order can also fail. Keep the first split mixture and use $\sqrt{0.66}\,Y-\sqrt{0.34/3}\,(2D+Y)$ for the other input, with $D=X-Y$. This state gives the same second reading but has vertical concurrence 0.32 and diagonal concurrence over 0.66. Neither genuine four-site weight nor strict pair ordering follows from the printed means alone.

The two printed starts require respectively 0.21939 and 0.15011 distance to explain both directions by split states at central values. At a 0.02 probability debit on the horizontal start this becomes 0.17320. An independent demonstration of $\Delta\le0.10$ would still require at least 25.35% genuine weight on the equal mixture and **20% on each input separately**. No such drift bound is supplied by the line-cut labels. Trace distance is a state-space quantity. A discrepancy in one observable is generally a lower bound on it and cannot substitute for the needed upper bound.

### Two distinct sharp guarantees

Put $e=(p+q-5/4)_+$. The following bounds are on genuine four-qubit weight in every decomposition, for a feasible trace-distance allowance $\Delta$.

| Object being bounded | Lower limit |
|---|---:|
| Each input state separately | $4(e-\Delta)_+$ |
| Their equal mixture | $(4e-2\sqrt3\,\Delta)_+$ |

The first follows because transferring the other projector expectation to either state costs at most $\Delta$. The second follows from the difference observable above. No claim is made about identifying individual trials.

Both bounds are sharp for both ramp starts over the displayed sensitivity range. Here is a construction. For $e=0$ one split mixture fits both floors. For $e>0$ set $u=4e$, $a=(4p-1-2u)/3$ and $b=(4q-1-2u)/3$. On this part of the boundary $a,b\ge0$ and $u+a+b=1$. Use triples for mixtures of $(P_S,P_X,P_Y)$ where $S=(X+Y)/\sqrt3$.

* To attain the first limit on the horizontal state take $\delta=\min(\Delta,e)$ and give it weights $(u-4\delta,a+8\delta/3,b+4\delta/3)$. For the vertical state move weight $2\delta$ from $X$ to $S$. This costs exactly $\delta$ in trace distance because $S$ and $X$ have squared overlap $3/4$. The two respective expectations are $p,q$. Reverse roles to attain the other individual minimum. At the example above the minimizing pair for the horizontal input is $(15,41,19)/75$ and $(30,26,19)/75$. For the vertical minimum use $(30,31,14)/75$ and $(15,31,29)/75$.
* To attain the second, put $v=\min(u,2\sqrt3\,\Delta)$ and take $(u-v,a+2v/3,b+v/3)$ and $(u-v,a+v/3,b+2v/3)$. The distance is $v/(2\sqrt3)$. Both have resonating weight $u-v$, so the mixture has a decomposition attaining the lower limit. The separate minima and the mixture minimum can use different states.

For general floors these formulas remain lower bounds if feasible. The instrument declares both proven sharp only in the stated region or when a common split input is possible.

### Is the distance allowance itself possible?

A third threshold checks whether **any** pair of quantum states meets both floors and the distance constraint. The following calculation includes mixed states. Project onto the span of $X,Y$ and replace any mass outside by a fixed state in that span. This channel preserves or increases both scores and cannot increase trace distance. It suffices to work on the resulting two-dimensional system. Its states fill the unit Bloch ball with distance equal to half the Euclidean separation. The two constraints cut off caps whose unit normals are at angle $120^\circ$ since the squared overlap is $1/4$.

Relabel so $p\ge q$. If a common state fits, the minimum is zero. Otherwise $p>3/4$ and
$$
 r=\tfrac14(\sqrt p+\sqrt{3(1-p)})^2<q.
$$
The exact minimum distance is
$$
 \begin{cases}
 q-r & r+q\le1,\\
 \sqrt{q(1-r)}-\sqrt{(1-q)r} & r+q>1 .
 \end{cases}
$$
To see this, at least one nearest point must be on the sphere. Two interior points would require parallel opposing normals to the cap planes. On the sphere the nearest direction to the opposite cap lies on the facing rim in the plane of the normals. Indeed distance from a spherical point to a cap increases with its angle from the cap normal. In the perpendicular-projection region this is the plane distance, and otherwise it is the chord to the facing rim divided by two. These expressions match at tangency.

For the higher floor the facing pure state achieves $r$ on the other axis. Its perpendicular projection onto that cap plane lies inside the ball exactly when $|2q-1|\le |2r-1|$, equivalent here to $r+q\le1$. Otherwise use the two facing rims. Starting at the weaker rim cannot give a shorter perpendicular projection. The weaker rim has angular radius at least as large as the stronger one, and projecting it onto the stronger plane would require the stronger radius to exceed the weaker by at least $60^\circ$. The chord formula gives the second line. The implementation compares the radicals by checking signs and then squaring. For $p=1,q=1/2$, a mixed second input reaches $1/4$ distance. Restricting both inputs to pure states would wrongly demand more.

## One operational change that needs no common input

For each program define a deterministic output channel with internal randomness.

1. Choose the horizontal or vertical setting fairly. Use the input state corresponding to that setting before invasive readout.
2. Choose one of its two edges uniformly and retain those two qubits. Map that edge's calibrated target to the ordinary singlet by local transformations.
3. Apply the same random spin rotation to both retained qubits and discard all labels. A shared random Pauli followed by a uniform cyclic permutation of the three Pauli axes suffices. These operations remove off-diagonal Bell coherences and equalize the three triplet populations.

The output is $F P_S+(1-F)(I-P_S)/3$, where $F$ is the average of the four individual singlet probabilities. Its concurrence is $C=\max(0,2F-1)$ from the [two-qubit concurrence formula](https://arxiv.org/abs/quant-ph/9709029). Concurrence ranges from zero for separable two-qubit states to one for maximally entangled ones. This is a mathematical consequence for a defined output state. The archive did not actually run the channel.

For a matching with two marginal singlet probabilities $a,b$ and joint probability $p$, the elementary event bounds give
$$
 2p\le a+b\le 1+p .
$$
For a second matching with joint probability $q$ this yields **sharp** limits with unrestricted setting-dependent inputs,
$$
 \max(0,p+q-1)\ \le C\le (p+q)/2 .
$$
Attain the lower endpoint by putting the remaining probability on two triplets in each setting, and the upper by putting it on one singlet and one triplet. No relation between the setting-dependent states is used. For intervals take lower inputs on the left and upper inputs on the right.

At the printed means the two ramp preparations give floors of 0.44 and 0.38. The pulse setting gives a ceiling of 0.17. Even allowing 0.05 on each mean, the floors become 0.34 and 0.28 while the pulse ceiling rises to 0.22. The [worked transfer](../examples/transfer.json) gives the first decrease, at least 0.12. With this model the corresponding lower bounds on the decrease vanish at per-mean errors of 0.09 and 0.07. The channel discards labels. Knowing which state or pair was selected could permit other operations and different entanglement.

## If the spin axes are consistent

The four-spin total-singlet space has dimension two. Use oriented singlets $[ij]=(|0_i1_j\rangle-|1_i0_j\rangle)/\sqrt2$ and
$$
 X=[12][34],\quad Y=-[14][23],\quad
 S=(X+Y)/\sqrt3,\quad D=X-Y=[13][24].
$$
The minus sign on $Y$ fixes the sign of the overlap and changes no measurement probability. $S$ is the symmetric resonating state and $D$ is the other singlet. **The ideal d-wave state is itself a product of the two diagonal singlets.** The exchange of sites 2 and 3 maps $X$ to $D$. A coherent superposition in a nonorthogonal dimer basis need not be genuinely four-party entangled.

Write $s,d_0$ for the $S,D$ populations, $m_0=s+d_0$ for the total-spin-zero weight and $L=p+q$. Inside the full 16-dimensional space
$$
 P_X+P_Y=\tfrac32P_S+\tfrac12P_D,\qquad
 L=\tfrac32s+\tfrac12d_0,\qquad p-q=\sqrt3\,\operatorname{Re}\langle S|\rho|D\rangle.
$$
Here $p,q$ are actual probabilities. Inverting the Gram matrix of $X,Y$ gives
$$
 \frac43(L-\sqrt{pq})\le m_0\le\min\{1,\tfrac43(L+\sqrt{pq})\}.
$$
To see sharpness, prescribe projected amplitudes $\sqrt p,e^{i\phi}\sqrt q$. The squared norm of the unique vector in the span with those amplitudes is $4(L-\sqrt{pq}\cos\phi)/3$. Any remaining norm can go in the orthogonal complement. Thus the two readings are compatible exactly when the lower endpoint is at most one.

For intervals the code minimizes $p+q-\sqrt{pq}$ on the box by taking both lower corners unless one is below one quarter of the other. Raise that coordinate toward one quarter of the larger, respecting its upper limit. This follows from the two partial derivatives, or convexity and the boundary conditions. The upper expression increases with either argument. Other reported interval bounds need only be conservative.

At the horizontal-start central values the same state would have $s\ge0.94$ and $m_0\ge0.96333$. At the pulse means $m_0\le0.67364$. Thus a model confined to total spin zero cannot fit the second row of this comparison. At least 32.63% would have to lie outside that sector if the measurements were exact. This can also signal failed assumptions, including readout bias. It does not identify the cause or prove escape from the physical qubit encoding. The inferred pulse value of $d_0$ can range from about 0.00955 to 0.67045.

### A tighter output interval

Let $H$ be the sum of the four single-edge singlet projectors around the square. Addition of the two diagonal pair spins gives
$$
 H=1-(\mathbf S_1+\mathbf S_3)\cdot(\mathbf S_2+\mathbf S_4).
$$
On the two singlets it equals $2(P_X+P_Y)$. On the three spin-one multiplets its eigenvalues are 1, 1, 2. It vanishes on spin two. Hence $2L\le\langle H\rangle\le 2L+2(1-m_0)$. The randomized output has $F=\langle H\rangle/4$. For exact compatible $p,q$ the sharp interval is
$$
 \max(0,L-1)\le C\le\max\{0,(4\sqrt{pq}-L)/3\}.
$$
Take the minimum-norm singlet projection above and put the remaining norm in the spin-two or the top spin-one sector. This realizes both extremes. The upper expression over a box is maximized at both upper endpoints unless the larger exceeds four times the smaller. In that case bring the larger toward four times the smaller, respecting its lower limit. This gives a conservative bound even if that maximizing point is unphysical.

The horizontal-start interval at printed centers is about 0.4400–0.4767. For the pulse it is 0–0.1070. At per-mean error 0.05 the guaranteed decrease is at least 0.19822 for aligned common states. The weaker 0.12 result above needs much less experimental transfer.

### Why the pulse alone leaves genuine entanglement open

The pulse means 0.13 and 0.21 admit the fully separable mixture assigning probabilities 0.52, 0.32 and 0.16 to $0101,0011,0000$. They also admit a genuinely four-site entangled pure state. Take the minimum-norm projection with real positive amplitudes, then add the remaining norm along $(|0000\rangle+|1111\rangle)/\sqrt2$. Each singleton cut has a nonzero two-by-two minor from the extreme words and zero single-flip amplitudes. Across a pair cut the same minor has diagonal entries of magnitude $\sqrt{(1-m_0)/2}$ and off-diagonal entries of magnitude at most $\sqrt{m_0}$. Here $m_0<1/3$, so the determinant cannot vanish. The [matrix test](../tests/test_valence.py) also checks every cut. Thus neither a lower nor an upper nontrivial genuine-weight bound follows for that input from those two numbers.

## A symmetry and timing check

A cyclic relabeling by one site exchanges $P_X$ with $P_Y$. The observable $P_X-P_Y$ has norm $\sqrt3/2$ and changes sign under that operation. Thus the trace distance to the quarter-turned state is at least $2|p-q|/\sqrt3$. This bound is exact for fixed compatible data. Take the real minimum-norm singlet block and put any remaining weight incoherently on $0000$. The off-diagonal $S,D$ entry changes sign and the rest is invariant. The printed first row gives a lower bound of 0.13856. At error 0.02 it still gives 0.09237. Different readout biases can also produce an apparent asymmetry.

There is a related test of idealized dynamics. Assume a common input at the start of free evolution, exactly equal isotropic edge exchanges, and the same normalized sampling window over dwell time in both orientations. If $\omega$ is the angular frequency separating $S,D$, define $G=\sum_j w_j e^{i\omega t_j}$ with nonnegative weights summing to one. Only the $S,D$ coherence contributes to the contrast. Then
$$
 |p-q|\le\sqrt{3s d_0}\,|G|.
$$
At fixed $L$, $s d_0=(L-m_0/2)(3m_0/2-L)$. Its maximum is $L^2/3$ for $L\le3/4$ and $(L-1/2)(3/2-L)$ above. Over an interval of $L$ take the point closest to 1. The first row needs $|G|\ge0.29172$ at central values or at least 0.15396 with error 0.02. An independently verified sampling window below the applicable limit would contradict at least one assumption. No dwell schedule or equality of exchanges was inferred from a figure. This test does not identify an intrinsic symmetry-breaking phase.

## Measurement contract and next run

```sh
python3 -S -m quantum_ruler valence --error .02 --distance .10
python3 -S -m quantum_ruler verify examples/cover.json reports/cover.json
python3 -S -m quantum_ruler verify examples/transfer.json reports/transfer.json
python3 -S -m quantum_ruler analyze examples/pair-counts.json
python -m unittest tests.test_cover tests.test_valence -v
```

The `--distance` input applies only to the separate mismatch calculation. Other fields state their own common-state requirements. For [`qr-transfer/1`](../examples/transfer.json) list the four sites cyclically, declaring the first edge horizontal. Provide both horizontal and vertical joint singlet intervals before and after. Choose `separate-ensembles` or `common-aligned`. No joint hidden-state membership is inferred from a mere change in output concurrence.

For each setting assume the detected effect $E$ and ideal joint projector $P$ satisfy
$$
 (1-g)P-\xi I\le E\le fI+(1-f)P+\xi I .
$$
Here $f,g$ are false positive and false negative limits and $\xi$ an operator error. These are conditions on the full two-pair effect, including coherent and sequential readout errors. Testing a single reference without controlling off-diagonal terms does not establish them. For a measured interval $[l,h]$ infer $[(l-\xi-f)/(1-f),(h+\xi)/(1-g)]$, widen by the declared drift in ideal probability and clip to physical bounds. The [count design](../examples/pair-counts.json) uses fixed independent trials with all outcomes retained. For four counts it spends one eighth of the family risk in each tail and applies Hoeffding's inequality. The example is a possible outcome for planning only.

Interleave initializations and readout directions in a new run. Freeze dwell times, trigger windows, pair labels, detector thresholds, sample size and simultaneous calibration limits before unblinding. Compare the two sequential readout orders on independent controls. Prepare both horizontal and vertical dimer products, a deliberately setting-dependent mixture, and non-singlet references. Retain losses and denominators. Test the common-state assumption or use the separate-ensemble comparison. The proposed [third matching](routing.md) is a direct test of which orientations can supply an entangled output.
