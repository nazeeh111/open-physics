# Hide the field pattern until after exposure

Can a score establish a common quantum factor on **four named sites** without trusting the final measurement? Here is one such test. It needs a trusted exposure, randomization and scorekeeper. The probe, its memories and the decoder can otherwise be adversarial.

Choose one of three ways of dividing four sites into pairs. One pair accumulates a positive phase and the other a negative phase, or vice versa. **The probe must be ready before either the pairing or the sign is chosen.** Reveal the pairing after exposure. Ask for the sign. Allow even a joint measurement of all spins and memories.

At the proposed setting the following are sharp ideal success limits, averaged over the three patterns and both signs.

| Probe class | Largest success probability, rounded up | Example attaining the exact value |
|---|---:|---|
| Four separate sensor blocks | 0.749734845907 | Four equatorial qubits |
| At least two blocks, partition can change | 0.767499989775 | One equatorial qubit and a coherent state of the other three |
| Unrestricted | 0.780241683948 | A four-spin Dicke state with two excitations |

The last strategy also works with only sequential single-site measurements and classical communication. The [numerical checks](../tests/test_blind.py) construct every measurement branch. No experiment in the archive measured this score. The proposed four-spin state is a **new preparation**. The GHZ fidelity of the published register cannot be used as its fidelity.

[Worked input](../examples/blind.json) · [Report](../reports/blind.json) · [Exact bounds](../quantum_ruler/blind.py) · [Geometry](isotope.md) · [Different game with advance knowledge](gradient.md)

## Protocol and factor definition

Order four active qubits. Site $j$ experiences one simultaneous phase query, with $Z$ the Pauli matrix with eigenvalues $+1,-1$. A referee selects a uniformly random $h$ in
$$
 \mathcal H=\{(+,+,-,-),(+,-,+,-),(+,-,-,+)\}
$$
and an independent fair sign $b$. The query and readout timing are

$$
 \rho\quad\longrightarrow\quad
 U_{h,b}=\exp[-i b\,\theta\textstyle\sum_j h_j Z_j/4]
 \quad\longrightarrow\quad h\ {\rm announced}
 \quad\longrightarrow\quad \hat b\ {\rm committed}.
$$

The probability of a correct sign is the score. A phase separation $\theta$ at one site means the sign choices produce local rotations of $\pm\theta/2$ radians, with the pattern supplying a further sign. Work throughout with $0<\theta<\pi/3$. A common sign-independent unitary after encoding can be absorbed in the decoder. Even the pattern alone must not reach the preparation or trigger control before encoding is over. No interactive queries, coherent exchanges during encoding or multiple passages are included. An idle ancilla carries identity under the ideal query.

Allow an arbitrary density operator on the four qubits and additional memories. In a pure product decomposition group each active qubit with all other systems in its factor. A term is **split** if its four active sites do not all belong to one factor. A product across any bipartition of the active sites is allowed, with arbitrary internal entanglement and with the memories allocated freely between the two blocks. Any term with more factors can be regrouped this way. The split null is the convex hull over all such cuts. It includes arbitrary classical correlations. The four-separate null requires four distinct active blocks.

A violation bounds the weight that must have one factor containing all four sites in every decomposition of the overall input. To infer genuine entanglement of the reduced four-qubit state, require that **all** decoder-accessible side information is independent of that input. This includes classical labels, preparation schedules and discarded systems later available for decoding. To pool trials into a claim about one averaged reduced state, also exclude trial-index information correlated with that state at the decoder or use one common measurement strategy. Conditioning on a preparation label instead gives a statement about the conditional ensemble. With arbitrary memories, tracing them out can destroy the correlations. One cannot infer genuine entanglement of the reduced four-spin state in that case. The result concerns the state **at the start of the single exposure**. Arbitrary entangling preparation gates are charged to that state.

**A classical record suffices to hide entanglement.** Choose four independent random bits $r$ and prepare $Z^r|D^4_2\rangle$, applying $Z$ at the sites whose bit is one. Keep $r$ for the decoder. All masks commute with the query, so undoing the mask just before readout recovers the unrestricted score. Averaging over the 16 masks kills every off-diagonal element on the four spins. Their reduced state is now a separable mixture of six product words. The overall system still requires a factor joining the four sites in part of every decomposition. The [regression test](../tests/test_blind.py) verifies these statements separately.

## Sharp limits

Set $c=\cos\theta$, so $1/2<c<1$, and $f(x)=\sqrt{1-x^2}$. The optimal score in each class is $(1+f(q))/2$, where
$$
 q_{\rm separate}=\frac{(1+c)^2}{4},\qquad
 q_{\rm split}=\frac{(1+c)(1+2c)}{6},\qquad
 q_{\rm all}=\frac{1+2c^2}{3}.
$$

For a pure probe, let $p_z$ be its diagonal probabilities on the four active qubits in the $Z$ basis, writing the basis strings as $z\in\{-1,+1\}^4$. Memories may be included. The two conditional outputs for pattern $h$ have complex overlap, up to conjugation,
$$
 a_h=\sum_z p_z e^{i\theta h\cdot z/2}.
$$
The [binary decision formula](gradient.md) makes the optimal excess score over one half equal to $f(|a_h|)/2$. On product blocks, overlaps multiply. Bounds for mixed probes follow by convexity, even if the decoder knows the classical term label. Alternatively purify a general state to upper-bound its score. The diagonal probabilities are unchanged. Use that $f$ is decreasing and concave on $[0,1]$.

### All probes

Average the real part of the overlap over the three patterns. A string with zero or four excitations contributes 1. One or three excitations contribute $c$. Each balanced string with two excitations contributes $(2+\cos(2\theta))/3=q_{\rm all}$. Since
$$
 c-q_{\rm all}=(1-c)(2c-1)/3>0,
$$
the average magnitude is at least $q_{\rm all}$. Concavity proves the bound. The normalized equal superposition of the six two-excitation words, denoted $|D^4_2\rangle$, has $a_h=q_{\rm all}$ for **each** pattern. A pattern-dependent optimal measurement attains the score.

In fact, exact equality requires the diagonal probabilities to be uniform on those six words. Equality first forces support on balanced strings. For each $h$, the imaginary part can vanish only if the probabilities of the words $h,-h$ agree. Equal real overlaps across patterns then require the three opposite pairs to have equal mass. This necessary condition does not determine phases or guarantee success. The completely dephased state has the same diagonal and gives no information about the sign.

### Separate and one-plus-three probes

Each single site's magnitude is at least $\cos(\theta/2)$. Four equatorial inputs attain the fourth power, proving the first entry.

For a three-site block either all three spins in a basis word have the same eigenvalue, giving mean real part $\cos(\theta/2)$, or one differs. In the latter case one pairing contributes $\cos(3\theta/2)$ and the other two contribute $\cos(\theta/2)$. For any choice of the singleton the three-site mean real part is therefore at least
$$
 [2\cos(\theta/2)+\cos(3\theta/2)]/3
  = \cos(\theta/2)(1+2c)/3.
$$
Multiply by the singleton magnitude floor and use concavity. Equality is achieved by an equatorial singleton and an equal superposition of the six nonconstant three-bit words. Complement symmetry cancels the imaginary parts and each pattern reaches the same magnitude $q_{\rm split}$.

### Two plus two cannot do better

For the two chosen blocks let $x,y$ be their respective probabilities of equal eigenvalues inside the pair. Write $d=1-c$. One pattern has matching signs within each block, two have opposite signs. The three overlap magnitudes are at least $A,B,B$ respectively with
$$
 A=(1-dx)(1-dy),\qquad B=(c+dx)(c+dy).
$$
Indeed the real part of a single pair overlap is either $1-dx$ or $c+dx$ and is positive. The useful cancellation is
$$
 A+B/c=1+c+d^2(1+1/c)xy\ \ge\ 1+c.
$$
Consequently $cA^2+B^2\ge c^2(1+c)$ by Cauchy–Schwarz. A second weighted Cauchy–Schwarz inequality yields
$$
 [f(A)+2f(B)]^2
 \le (1/(2c)+2)[2c f(A)^2+2 f(B)^2]
 \le (1+4c)(1+c)(1-c^2)/c .
$$
The right side is strictly smaller than $9f(q_{\rm split})^2$. Multiplying the difference by $4c$ gives exactly
$$
 (1-c)(2c-1)(4-3c+c^2+2c^3)>0.
$$

This deals with all seven bipartitions, even when they change between shots. The one-plus-three construction makes the split ceiling sharp. Its difference from the unrestricted optimum is positive throughout the stated interval because $q_{\rm split}-q_{\rm all}=(1-c)(2c-1)/6>0$.

### Selecting the phase

Maximize the ideal difference in success probabilities between unrestricted and split probes. Put $a=(1+c)(1+2c)$ and $u=2+4c^2$. Differentiating with respect to $c$ and comparing positive terms gives the derivative sign from
$$
 P(c)=a^2(a')^2(36-u^2)-u^2(u')^2(36-a^2).
$$
Substituting $c=(1+2x)/(2+2x)$ and multiplying by $(2+2x)^{10}$ gives coefficients in increasing order
$$
 (2239488,23915520,110737152,288161280,453811968,426344448,204260352,6524928,-38486016,-12386304).
$$
There is exactly one positive root by the single sign change and opposite signs at the ends. The optimal cosine lies in $[0.86067849216295,0.86067849216296]$ by rational bisection. The gap lies in $[0.01274185489196,0.01274185489197]$ by bracketing the two monotone terms separately. Choosing $\tan(\theta/2)=3/11$ gives $c=56/65$, $\theta\simeq0.5325041$ radians and a gap above 0.01274169. The threshold calculation uses the exact rational cosine. No angular precision is inferred from this optimization.

## A local measurement that reaches the unrestricted bound

After learning the pattern, **name** the plus sites first and the minus sites last. No physical swap is needed. The Dicke state is symmetric. In this order the two outputs have a common real component and an opposite imaginary component. Normalizing those orthogonal components gives

$$
 |s\rangle=\frac{c(|0011\rangle+|1100\rangle)+
 (|01\rangle+|10\rangle)(|01\rangle+|10\rangle)}{\sqrt{4+2c^2}},
 \qquad |a\rangle=i(|1100\rangle-|0011\rangle)/\sqrt 2 .
$$

The positive and negative decision eigenvectors are $(|s\rangle\pm|a\rangle)/\sqrt 2$ since the difference of output projectors is a positive multiple of $|s\rangle\langle a|+|a\rangle\langle s|$.

1. Measure the two plus sites in the Pauli $X$ and $Y$ bases, respectively, obtaining $x,y\in\{\pm1\}$.
2. On **each** remaining site apply $\operatorname{diag}((x+i y)/\sqrt2,1)$.
3. Measure the third site along $Y$, obtaining $z$.
4. Measure the last site along $(-z c X-\sqrt 2\,Y)/\sqrt{2+c^2}$. Use its signed outcome as the guess.

To check the construction let $A=c/\sqrt{4+2c^2}$, $B=\sqrt2/\sqrt{4+2c^2}$ and $C=1/\sqrt2$. After steps 1 and 2 the two original components reduce up to a common factor to $A(|00\rangle+|11\rangle)+B(|01\rangle+|10\rangle)$ and $i C(|00\rangle-|11\rangle)$. The two decision eigenvectors thus yield last-site amplitudes proportional to
$$
 \big(A+i(\pm C-z B),\, B\mp z C-i z A\big).
$$
Using $A^2+B^2=C^2$ gives opposite equatorial Bloch vectors, with the plus one along the axis in step 4. Thus the measured effects have eigenvalues 1 and 0 on the correct and incorrect decision eigenvectors. How the measurement acts on the orthogonal complement does not affect the ideal optimum. The executable check constructs all 16 terminal effects for each pattern, verifies normalization and evaluates both signs.

## Choosing positions on the measured diamond

Using all 176 tuples from the [wide nitrogen calculation](isotope.md), compare all 15 four-site subsets of the six nuclei. For each, compute the largest required phase slope over three patterns and over every admissible placement by the [affine inverse](gradient.md). A flat placement makes it impossible to realize all three patterns as centered affine fields. For exact lattice centers, **C6, nitrogen, C1, C3** (imaging sites 6, N, 9, 12) uniquely minimize the worst required norm in lattice units. They also give the largest guaranteed quartet width, 0.24391967 nm. Their diameter is at least 1.40314820 nm.

| Pair pattern on that order | Largest squared slope in lattice units | Upper norm per nm for unit separation |
|---|---:|---:|
| ++−− | 3/56 | 2.59769950 |
| +−+− | 727/6962 | 3.62679069 |
| +−−+ | 733/6962 | 3.64172606 |

The next lowest worst squared slope is $2893/5832$ on 18, N, 9, 12. This is a minimax comparison over the specified data model. A common length rescaling leaves the choice unchanged. It permits the required gradient to depend on the actual placement. It does not supply one waveform that works blindly for all possible configurations.

The diamond experiment in the archive used a different target. Preparing a new Dicke state, equalizing isotope response and realizing a centered physical gradient with a calibrated laboratory orientation are separate experimental tasks. Local addressable phase queries can test the theorem without realizing magnetic gradients. Site names alone do not certify real-space coordinates. A future score would imply the stated minimum width for the joined factor **only** under both the verified query model and the independent geometry assumptions.

## Finite trials with an untrusted final measurement

Fix $n$ independent trials in advance. Randomize the pattern and sign afresh, independently of every accessible register and memory. Do not substitute a predictable cycle or sampling without replacement. Let $W$ count correct signs. Use a one-sided lower bound on mean success and remove a channel allowance,
$$
 L=W/n-\sqrt{\log(1/\alpha)/(2n)},\qquad P=\max(1/2,L-\tau).
$$
Hoeffding gives failure probability at most $\alpha$ for the lower bound on the trial mean. All results from that same lower limit share the risk. Other experiments or selected settings require their own multiplicity allowance. Trials may have different input states. Retain every trial after randomization, counting a missing guess as wrong. This pessimistic score can only weaken an exclusion relative to filling in fair guesses.

Here $\tau$ bounds the trace distance, half the trace norm of the difference, between each actual sign- and pattern-conditioned output and the specified ideal output for the same common input. Include all accessible quantum or classical information, including an idle electron, correlated control electronics and leakage channels. Require this uniformly over inputs with arbitrary reference systems and over all six alternatives. This ensures that any decision probability changes by at most $\tau$. One sufficient contribution for residual single-site rotation errors of absolute angles $\Delta_j$ radians is $\sum_j\Delta_j/2$, by telescoping the operator norm differences and using $2|\sin(\Delta_j/4)|\le\Delta_j/2$. Add bounds for all other channels. An empirical fidelity of one test input does not give such a guarantee. Sign-dependent effects in the scorer itself, a compromised randomizer or absence of an exposure bound invalidate the test. The decoder may output any guess, without a trusted measurement model.

Let $S,B,D$ be the separate, split and unrestricted optimal scores. If $P>D$, report **inconsistent** and withhold the physical conclusions. Otherwise $P>S$ excludes four independent blocks. When $P>B$ the following lower bound holds on the mean joined weight,
$$
 w_{\rm joined}\ge (P-B)/(D-B).
$$
In every pure-state decomposition a split component is capped by $B$ and any other component by $D$. This proves the result by linearity under a common decoder, even allowing a classical description of each component. The verifier tests $P>(1+f(q))/2$ by $P>1/2$ and $(2P-1)^2+q^2>1$ in exact rationals. It rationalizes both differences before rounding the weight down. This avoids subtracting nearly equal radicals when $c$ approaches 1 or $1/2$. The fair-guess floor simply weakens vacuous bounds, since every optimal score is at least one half.

There is also a population test. Let $p_2$ be the average probability of exactly two excitations immediately before exposure. The all-state proof with concavity across trials gives
$$
 P\le[1+f(p_2 q_{\rm all}+(1-p_2)c)]/2,\qquad
 p_2\ge\max\{0,(c-\sqrt{1-(2P-1)^2})/(c-q_{\rm all})\}.
$$
This statement concerns a basis population. The argument gives no phase tomography.

### Worked inference

The [example](../examples/blind.json) sets $n=800{,}000$, $\alpha=0.01$, $\tau=0.001$ and $\tan(\theta/2)=3/11$. The calibrated split cap is at most 0.768499989775. A minimum of **616,158 correct guesses** clears it at the stated statistical risk. From 626,351 wins the lower limit contradicts even the unrestricted bound. When both thresholds are crossed at the same count there is no feasible exclusion count. With 618,400 correct the mean joined weight is at least 0.2200237331 and the two-excitation population is at least 0.6071759902. These are hypothetical inputs. No population or four-site weight has been measured in this game.

### Planning power

One stress model mixes $|D^4_2\rangle$ at fraction $v$ with an arbitrary density matrix diagonal in the sensing basis. The diagonal part is sign independent. The ideal local measurement has mean success $1/2+v(D-1/2)$. Budget a further additive decision loss $\beta$ including dropouts. The useful gap for planning is
$$
 m=1/2+v(D-1/2)-\tau-\beta-(B+\tau).
$$
The channel error acts adversely in **both** comparisons. A loss of readout contrast costs the planned probe and does not raise the optimal adversary's ceiling. For a requested risk $\alpha_0$ and miss budget $\eta$, use the planner's `decision_risk` $\alpha=\min(\alpha_0,\eta/2)$ as the `risk` in the score file. For a positive gap choose $n$ so that
$$
 \sqrt{\log(1/\alpha)/(2n)}+\sqrt{\log(1/(\eta-\alpha))/(2n)}<m .
$$
The probability of failing to cross the numerical split threshold is at most $\eta-\alpha$ under the planning model. The separate inconsistency guard can withhold the report with probability at most $\alpha$ if the full model holds. The sum is at most $\eta$. The planner allows $10^{-12}$ for rounding the sum of radii and verifies the final count. Calibration failures are outside these statistical budgets.

With $\alpha=0.01,\eta=0.05$ a sufficient ideal count is **47,811**. At $v=0.98$, $\tau=\beta=0.001$ it rises to **453,566**. At $v=0.96$ with those errors this guarantee disappears. The assumed coherent fraction in this particular mixture cannot be replaced with a measured state fidelity without a further proof. Bound the instrument costs and expected shot rate before committing a target. No assumed count establishes hardware feasibility.

### Proposed controls before acquiring a score

This protocol is exploratory. It has not been preregistered or approved for a particular laboratory. A human experimental lead should freeze specimen identity, local axes, pattern assignment, referee randomization, trial count, inclusion rules, uncertainty coverage and error allocation before any confirmatory run.

* Independently validate sign-balanced phase maps on all four sites. Reverse the applied sequence and vary field timing. Interleave controls for residual interactions and isotope-dependent gain. Verify that ancillary channels cannot observe a larger copy of the query. Do not accept a calibration based on the same wins used to infer entanglement.
* As a positive control, test the six-word coherent state against the ideal local outcomes. Use a dephased six-word mixture and a zero-field electronics run as negative controls. A sign-independent source with the same diagonal should give a fair score. Separately prepare the saturating one-plus-three strategy. A score exceeding its applicable maximum calls for a check of the query or independence model.
* Deliberately announce the pattern **too early** in a control run. Three sensors can then select a matched GHZ sign pattern at preparation. They can reach $[1+\sin(3\theta/2)]/2$, about 0.858 at the proposed separation, even with the fourth site idle. Thus a timing leak can beat even the stated unrestricted blind score. Record independent timestamps of preparation, random choices, exposure, announcement, guess and sign revelation. Keep raw counts and missing-trial flags. Any unexplained leakage, adaptive exclusions or evidence of memory between trials requires a new model before testing.
* The single score alone cannot validate those timing and calibration conditions. A failure to clear a threshold, a discrepancy in calibration or a flat solution to a position test has a different interpretation from a state exclusion.

## Replay

```sh
python3 -S -m quantum_ruler blind --tan-half 3/11
python3 -S -m quantum_ruler blind-setting --pattern '++--' --outcomes 1 -1 1
python3 -S -m quantum_ruler analyze examples/blind.json
python3 -S -m quantum_ruler verify examples/blind.json reports/blind.json
python -m unittest tests.test_blind -v
```

The `qr-blind/1` contract requires four ordered distinct site names, the source, kind (`design`, `simulation` or `measurement`), assumptions, fixed normalization, integer trials and successes, and exact decimal or fractional strings for the risk, channel bound and tangent of half the separation. The counts pool **all** randomized trials. An external lab record is needed to audit how those counts were acquired. The setting command prints a branch of the adaptive decision tree. Its three arguments are the preceding measurement outcomes in the order given above. It uses the proposed diamond labels. The general Python function accepts a different four-site order.

## Research context

[Hillery, Gupta and Zhan](https://arxiv.org/abs/2210.17254) study discrete sensor-network outcomes through state discrimination. [Eldredge et al.](https://arxiv.org/abs/1607.04646) and [Qian et al.](https://arxiv.org/abs/2011.01259) develop spatial metrology for local fields. [Walgate et al.](https://arxiv.org/abs/quant-ph/0007098) and [Virmani et al.](https://arxiv.org/abs/quant-ph/0102073) explain why local readout can distinguish two orthogonal decision states and attain pure-state discrimination. Dicke probes are widely studied, including in [wave-like signal sensing](https://arxiv.org/abs/2512.14821). The [diamond setting](https://arxiv.org/abs/2504.12533) has other multi-qubit sensing protocols. The specific results derived here are the three sharp limits for this timing and pattern distribution, the two-plus-two inequality, local decoding rule and spatial factor inference. The literature search through 30 December 2026 UTC is not exhaustive, and no claim of priority or peer review is made.
