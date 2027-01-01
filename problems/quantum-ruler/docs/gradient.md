# From a measured register overlap to a blind sign test

Can the reported five-qubit preparation do anything operational with its four nuclear positions? Consider guessing whether the phase on one pair of nuclei increased or decreased relative to the other pair. This page treats **one specified pattern per preparation**. A [second experiment](blind.md) conceals even the choice of pattern and certifies a stronger property with a different state.

**Conditional prediction.** Suppose the four nuclei plus electron reach the start of the challenge with overlap at least 0.782 with the intended state. For a 0.29 radian separation between alternatives on each nucleus, the ideal probe can succeed with probability at least **0.65454275017**. The optimal product strategy, including arbitrary collective readout, cannot exceed **0.64224371737**. These are per-prepared-probe predictions. No field challenge was performed in the [source experiment](https://arxiv.org/pdf/1905.02094v2).

## Resources and claims

Use [C5, C2, C6 and the nitrogen](isotope.md) in order. Prepare the five-qubit state including the electron. Work in the local GHZ basis in which $|G\rangle=(|0^5\rangle+|1^5\rangle)/\sqrt 2$. The reported nuclei use rotated encodings. Any change of basis and storage until exposure must preserve the assumed overlap. The [overlap transfer](register.md) is a hypothesis. The historical fitted errors do not certify a future probe.

Before preparation choose one balanced pattern $h$ from

$$
 (+,+,-,-),\quad (+,-,+,-),\quad (+,-,-,+).
$$

After input preparation a referee draws a fair secret $b\in\{-1,+1\}$. There is one simultaneous exposure of four qubits with no intersite gate during it. The ideal query is

$$
 U_b=\bigotimes_{j=1}^4 \exp[-i(c_j+b h_j x_j)Z_j/2],
 \qquad (\theta-\delta)/2\le x_j\le(\theta+\delta)/2 .
$$

Here $\theta$ is the **full phase separation per site**, $\delta$ its maximum absolute error, and $c_j$ a sign-independent baseline. Assume $0\le\theta-\delta\le\theta+\delta\le\pi/4$. The idle electron and any reference systems see no sign-dependent operation. Compare the same exposures, including equalized gyromagnetic responses. The referee withholds the sign until a binary guess is committed. Report all trials. No side information, discarded outcomes, extra queries or conditioning on successful readout are free.

For the product benchmark permit every convex mixture of independent sensor inputs with arbitrary local memories and a collective final measurement. Extra idle systems in product with these inputs are harmless. Any resource entangling different sensor blocks at the input changes the benchmark. The pattern can be used in preparation, calibration and decoding. This comparison allows the product strategy to know the actual baselines and magnitudes. Unknown sign-correlated homogeneous shifts, sensing by the electron or signal-dependent operations during preparation can invalidate the comparison.

## Exact binary discrimination

For two equally likely states the optimal success probability is $1/2+\|\rho_+-\rho_-\|_1/4$. Indeed a binary decision effect maximizes its trace against the difference by projecting onto the positive eigenspace. For pure states with overlap magnitude $r$ this gives $[1+\sqrt{1-r^2}]/2$ by diagonalizing the two-dimensional span.

For a pure state of one spin and local memory, let $p$ be the population of the positive $Z$ eigenstate. The two outputs have overlap magnitude
$$
 |p e^{ix_j}+(1-p)e^{-ix_j}|\ge\cos x_j.
$$
Multiply over four blocks. Convexity permits arbitrary classical correlation and different local probes. With no extra channel error the separable success cap is
$$
 S=\tfrac12\left[1+\sqrt{1-\cos^8((\theta+\delta)/2)}\right].
$$
At equal calibrated phases the equatorial product input with the optimal final decision attains it. Allowing more memories cannot lower the pure-state overlap.

### A five-setting measurement

For sites with $h_j=-1$, flip the logical spin just before and just after the query. The two extreme basis words acquire a relative phase with baseline $C=\sum h_j c_j$ and signal $b X$, $X=\sum x_j$. A common offset cancels. Use a fresh uniform $k$ in $\{0,1,2,3,4\}$, independent of the source, sign and errors, and measure all five qubits along
$$
 \cos\phi_k\,X_{\rm Pauli}+\sin\phi_k\,Y_{\rm Pauli},\qquad
 \phi_k=(k\pi+\pi/2)/5 .
$$
Return the product of the five outcomes times $(-1)^k$. A matrix element on a word with $r$ ones involves $e^{\pm i(5-2r)\phi_k}$. Multiplication by $(-1)^k$ and averaging gives a fifth-root sum, zero for $1\le r\le4$. Only $Y_G=i(|1^5\rangle\langle0^5|-|0^5\rangle\langle1^5|)$ remains.

Put $w=2\langle0^5|\rho|1^5\rangle$. Positivity gives $|w|\le1$. Overlap at least $g$ gives $\operatorname{Re}w\ge 2g-1$ because the two extremal populations sum to at most one. The mean success of this measurement is
$$
 P=\tfrac12[1+\operatorname{Re}(w e^{-iC})\sin X].
$$
For $\delta=C=0$ and $g>1/2$ this guarantees
$$
 P_0=\tfrac12[1+(2g-1)\sin(2\theta)] .
$$

**This is the exact minimax value for the specified GHZ-frame exposure.** In this statement the state is supplied immediately before the fixed flips and the optimized operation is the final measurement. A mixture of the two GHZ signs with weights $g,1-g$ has overlap $g$ and trace distance between its two outputs equal to $(2g-1)\sin(2\theta)$. Thus even a measurement designed for the worst state cannot guarantee more. When $g\le1/2$, a diagonal state with overlap $1/2$ carries no sign information and one can always guess fairly. This argument does not optimize arbitrary input gates on the source.

### Best separation and a threshold on the overlap

Write $v=2g-1$, $u=\tan(\theta/2)$, $t=u^2$ and $R(t)=4+6t+4t^2+t^3$. On the first lobe $0<\theta\le\pi/4$, differentiation shows the sign of the derivative of $P_0-S$ at zero phase error is the sign of

$$
 v(1-6t+t^2)\sqrt{R(t)}-1.
$$

The product multiplying $v$ decreases from 2 to 0. For example, on $0\le t\le 3-2\sqrt 2<0.18$, the derivative of the quadratic is below $-5$, $R\ge4$, $R'<8$ and the quadratic lies in $[0,1]$. This proves strict decrease. Hence the guaranteed advantage is positive for some separation **if and only if $g>3/4$**. For $g=0.782$ the optimizer has $0.14604416962973\le u\le0.14604416962974$ and the optimal gap lies in $[0.0122990331180,0.0122990331181]$. The proposed 0.29 radians is near the optimum. [The code](../quantum_ruler/gradient.py) bisects the squared sign test on the positive branch and bounds the two terms separately. The digits certify an arithmetic optimization of the inputs.

For the scalar parameter $\theta$ at zero with zero baseline, the mean of **parity multiplied by the referee’s sign after commitment** has absolute derivative at least $2v$. For the worst GHZ mixture, averaging over an undisclosed fair sign makes the raw parity uniform at every separation and erases the information. For the sign-labeled statistic the classical Fisher information is at least $4v^2$. Each product sensor with generator $h_jZ_j/4$ has quantum Fisher information at most $1/4$, so the ideal scalar ratio is at least 1.272384. This holds separately for each chosen contrast. It gives no simultaneous three-parameter advantage at fixed total exposures. For example splitting the shots evenly divides the per-direction resource by three. The binary game avoids inferring precision from a derivative alone.

## What would a magnetic gradient require?

On four noncoplanar locations $p_i$, subtract the last site's value. Let $R$ have rows $p_i-p_4$ for $i=1,2,3$. An affine scalar phase profile taking values $h_i/2$ exists uniquely. Its slope is
$$
 R^{-1}[(h_i-h_4)/2]_{i=1}^3.
$$
The three balanced vectors are independent modulo constants. The corresponding spatial slopes are independent, though generally far from orthogonal. The [geometry calculation](isotope.md) checks this inverse for every allowed tuple using integer cross products. The following upper bounds on the required norm, per unit $\theta$, assume exact lattice centers.

| Position assumptions | ++−− | +−+− | +−−+ |
|---|---:|---:|---:|
| Main, rad/nm | 25.812 | 38.112 | 60.805 |
| Wide, rad/nm | 214.862 | 591.387 | 954.282 |
| Wide with the [two broad repeats](../examples/nitrogen.json), rad/nm | 18.184 | 27.903 | 44.718 |
| Wide with the [two finer repeats](../examples/resolve.json), rad/nm | 5.155 | 7.924 | 13.280 |

The last two rows require the imagined repeat outcomes. A nearly flat geometry can require hundreds of radians per nanometre even for this small phase. A single gradient chosen without knowing the actual positions will generally implement the wrong operator. The signed change must be centered for **both** strategies. A sign-dependent extra constant can be invisible to parity and still help a product sensor.

For a magnetic implementation, calibrate the laboratory frame and all four effective phase responses. The nitrogen gyromagnetic ratio differs substantially from carbon's. One possible approach attenuates the carbon interaction with calibrated modulation. Characterize the field during the entire sequence, refocus the electron and bound its residual response. Independent local rotations can emulate the mathematical sign test, but then no external field or position has been measured. The result compares queries. It makes no throughput, field production, spatial resolution or sensitivity-per-second claim.

## Noise and what a score certifies

When $g>1/2$ and $|C|\le\epsilon\le\pi/2$, put $v=2g-1$. Minimizing a rotated real part over the allowed disk gives $v\cos\epsilon-\sqrt{1-v^2}\sin\epsilon$. A positive value $v_*$ times $\sin(2(\theta-\delta))$ bounds the parity response. If the expression is nonpositive or $g\le1/2$, choose an independent fair guess **in advance** and set the usable visibility $v_*$ to zero. The raw rotated coherence can be negative in those cases. Missing guesses can still reduce the recorded success. Use a uniform trace-distance allowance $\tau$ between actual and specified sign-conditional query outputs for every allowed input, including any accessible memories and leakage. A further additive parity score bias is bounded by $\beta$. The conservative forecast and product cap are
$$
 P_{\rm use}\ge\max\{0,\tfrac12+ v_*\sin(2(\theta-\delta))/2-\tau-\beta\},
 \qquad S_{\rm use}\le\min(1,S+\tau).
$$

The channel allowance is paid on both sides. A completely known ideal idle channel has $\tau=0$. A bound solely on a measured average gate infidelity of one probe would not suffice. The readout bias is not added to the product bound because the competitor already has arbitrary final readout. A sign leak to the analyzer counts against $\tau$, or invalidates the test. An untrusted external scorekeeper would invalidate both tests.

**A separate state test using trusted parity.** For a pure product across any cut, $|w|\le1/2$, since each block's two extreme amplitudes have product at most $1/2$. Convexity includes mixtures over different cuts. Put $s=\sin(2(\theta+\delta))$. Biseparable five-qubit inputs therefore score at most $B=1/2+s/4+\tau+\beta$. The corresponding all-state bound is $1/2+s/2+\tau+\beta$. For a lower mean score $L>B$, at least $(L-B)/(s/4)$ weight must be genuinely entangled. Use the **unclipped** gap when propagating a bias on the average. If the lower bound exceeds the physical parity ceiling, the stated model fails this check. No overlap assumption is used in these score inferences. Beating the product cap alone need not rule out all bipartitions. The [late pattern test](blind.md) removes the trusted parity assumption for a four-site claim.

The forecast assumes a fixed input ensemble per setting and independent application of the calibrated model, or valid conditional overlap and response bounds at each trial. Transferring only a mean fidelity across drifts correlated with phase errors is insufficient. For score inference use independent fixed-length binary trials, the same cut-independent bounds and a fresh fair sign. The ensemble weight statement then concerns the average of the trial ensemble weights with the corresponding operations. It need not certify one persistent state across settings.

## Proposed protocol and rejection rules

This is a design, with no preregistration, human laboratory approval or acquisition. A laboratory lead must fix the specimen, site identities, challenge interval, state acceptance rules **before** randomization, calibration data and simultaneous uncertainty budget. Independent operators should prepare, challenge and score. Retain the raw trials, timestamps, fixed exposure count, referee log, guesses, calibration record and failed triggers. Missing guesses after randomization count as errors. For planned power include missingness in the loss budget.

1. Calibrate each sensor separately. Vary the number and timing of refocusing pulses, reverse the field order and check both sign-conditional responses. Measure acquisition errors on fresh preparations. Include residual interactions, preparation leakage and the electron response. Freeze the conversion to $x_j,\epsilon,\tau,\beta$ on independent controls.
2. Run a positive control using a known coherent GHZ simulator or calibrated parity source. Run negative controls with dephased GHZ, equatorial products and no physical query while switching the electronics. Include a deliberately exposed electron as a leakage control. Unexplained predictive power with no query, sign timing visible to the guesser or anomalous responses on known inputs invalidate transfer. A coherent positive control tests the readout and cannot validate geometric calibration.
3. Predeclare three independent batches in the order listed. Record one irreversible guess per trial before disclosing the sign. Select the analyzer index independently and check randomizer logs for predictability, setting-dependent loss and drift. Do not retune the test after looking at the scores.
4. Given requested family risk $\alpha_0$ and miss budget $\eta$, use the reported `decision_risk` $\alpha=\min(\alpha_0,\eta/2)$ as the `family_risk` in the score file. For $w$ wins out of $n$ trials compute $L=w/n-\sqrt{\log(3/\alpha)/(2n)}$. Hoeffding's bound and a union bound protect all three lower limits together. Both comparisons within a pattern use the same bound. For a forecast margin $m$ above the larger null cap, a sufficient budget to clear all three with family miss at most $\eta$ requires
$$
 \sqrt{\log(3/\alpha)/(2n)}+\sqrt{\log(3/(\eta-\alpha))/(2n)}<m .
$$
   The second term reserves $\eta-\alpha$ for failing to cross a lower threshold. The first lower-confidence event also bounds the probability of a rejection above the physical ceiling by $\alpha$ under the model. This accounts for both tails even when the miss budget is smaller than the requested risk. Include $10^{-12}$ headroom for rounding the sum of radii, and verify the strict inequality. These risks are conditional on the physical assumptions. Include separate calibration failure probabilities if making a joint confidence statement. Score persistence or postselection requires a new analysis.

At $g=0.782$, $\theta=0.29$, $\delta=0.002$, $\epsilon=0.004$, $\tau=\beta=0.001$, the response floor is 0.6506972, the product cap is below 0.64418684 and the trusted biseparable cap below 0.63984135. A 1% family risk and 5% family miss give **235,299 trials per pattern**. Raising $\tau$ to 0.005 removes the guaranteed advantage in this design. The [hypothetical score](../examples/challenge.json) uses 300,000 per pattern. From 194,182 through 234,229 wins inclusive per pattern clear both tests. A greater count triggers a parity-model conflict. The two integer limits are null when no count works. The example is synthetic.

```sh
python3 -S -m quantum_ruler gradient --overlap .782 --phase .29 --error .002 --offset .004 --channel .001 --bias .001
python3 -S -m quantum_ruler gradient-setting --pattern '+-+-' --index 1
python3 -S -m quantum_ruler verify examples/challenge.json reports/challenge.json
python -m unittest tests.test_gradient -v
```

The `qr-challenge/1` file records the phase, separation error, channel bound, maximum parity score bias and family risk as strings. Supply exactly three integer trial and success counts, one per specified pattern. The separate `gradient` forecast takes the overlap and offset, which are unnecessary for testing the observed score. Sines and cosines are enclosed on the first quadrant by alternating-series truncations, then rounded out. The [independent test](../tests/test_gradient.py) constructs full 32 by 32 operators, adverse complex input states and attaining product and biseparable probes.

## Relation to previous work

The ingredients include [unitary discrimination](https://arxiv.org/abs/quant-ph/0102064), [linear functions of local fields](https://arxiv.org/abs/1607.04646), [gradient estimation with a common offset](https://arxiv.org/abs/1703.09123), [parametric field sensing](https://arxiv.org/abs/2011.01259) and [multi-qubit sensing in diamond](https://arxiv.org/abs/2504.12533). Here we derive a worst-case success guarantee from one measured overlap, connect three sign patterns to an uncertain tetrahedron, and give finite-score rejection rules. Literature checked through 30 December 2026 UTC. No priority claim is made.
