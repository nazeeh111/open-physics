# Which spins must travel through the same entangled state?

The [room-temperature diamond scan](echo.md) exposes a measurement ambiguity. Here is a way to test whether **specific named spins** must share one entangled factor, using just one electron for readout. It tolerates unknown rotation angles and arbitrary unobserved spins in the decoder. The price is control over **where** each repeated pulse acts.

These protocols are proposals. The archived one-axis trace lacks their complementary measurements.

## The simplest experiment

Prepare the same state repeatedly. Choose an electron and one target spin-half nucleus. Apply a fixed local nuclear rotation $j$ times, then the same controlled decoder. Measure the indicated electron Pauli expectation.

| Repeats $j$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Electron axis | $X$ | $Y$ | $X$ | $Y$ | $X$ |

Form

$$ C=(2X_2-X_0-X_4)/4,\qquad S=(Y_3-Y_1)/2. $$

If $|C|+|S|>1$, the electron and selected nucleus must share a factor in a positive fraction of **every** pure product decomposition of the input state. The fraction is at least $|C|+|S|-1$. This permits arbitrary entanglement of either spin with other sites. It does not imply the electron–nucleus pair is still entangled after tracing out other spins.

For simultaneous hard intervals use the smallest magnitudes compatible with them, then subtract twice the stated score bias from the fraction. The [design example](../examples/five.json) gives $|C|\ge0.57$, $|S|\ge0.56$ and a score bias at most 0.03, forcing 7% weight. Equality at the threshold is inconclusive. The protocol needs neither a specified initial nuclear polarization nor a fitted decoder angle.

## The assumptions and the theorem

Name $L$ target nuclei in addition to the electron. For nucleus $j$ only, use repeated applications of a fixed one-qubit unitary $R_j$ with eigenphase difference $\delta_j$. The operator on every other site is identity during that ideal tag. The input is the state **immediately before** these rotations. It may be mixed and correlated with unobserved spins. A common decoder acts as $|0\rangle\langle0|\otimes U_0+|1\rangle\langle1|\otimes U_1$ where $U_0,U_1$ are arbitrary unitaries on all other degrees of freedom. These degrees of freedom can include a fixed ancilla. Read two calibrated orthogonal electron axes in the plane transverse to this control basis.

For repeat vector $\mathbf m$ define the complex echo $z(\mathbf m)=\langle X_e\rangle+i\langle Y_e\rangle$. In the rotation eigenbases it expands as

$$
z(\mathbf m)=\sum_{\mathbf h\in\{-1,0,1\}^L}
 b_{\mathbf h}\exp(i\sum_j h_j m_j\delta_j).
$$

The coefficients are defined by branch expansion even for coincident frequencies. To see this, write a pure input as $\sum_{e,x}|e,x\rangle |v_{e,x}\rangle$ with the electron bit $e$, nuclear bit string $x$ and unnormalized remaining vector $v$. Then $X+iY=2|0\rangle\langle1|$ and the nuclear rotations conjugate $U_0^\dagger U_1$. Each coefficient is a sum of terms

$$2\langle x,v_{0,x}|U_0^\dagger U_1|y,v_{1,y}\rangle,\qquad h_j=y_j-x_j.$$

When every $h_j=\pm1$, **only one pair** $(x,y)$ contributes and the strings are complementary. This coefficient has magnitude at most $2\|v_{0,x}\|\|v_{1,y}\|$.

Now partition a pure vector into factors. Let $k$ count only factors meeting the named sites, including the electron. Every such factor sees two distinct complementary outcomes. If their probabilities in that factor are $p,q$, then $\sqrt{pq}\le1/2$. The product structure multiplies these contributions, including when the factor contains further sites. Hence

$$
|b_{\mathbf h}|\le 2^{1-k}\qquad (|h_j|=1\text{ for every }j).
$$

This is sharp at all $k$. Within each group take an equal superposition of its two complementary strings. Let the decoder difference flip all named nuclear bits. The chosen extreme coherence reaches the ceiling. Phases can align it with a chosen real projection. There is no assumption of independent classical mixing or a fixed partition across the ensemble.

## Extracting a bounded score with unknown angles

Apply the following complex linear filter in a single repeat coordinate. Treat the other coordinates as fixed.

$$
C f=\frac{2f(2)-f(0)-f(4)}4,\quad
S f=\frac{f(3)-f(1)}2,\quad
D_\pm=(C\mp iS)/2 .
$$

It kills constants. On $e^{ihm\delta}$ for $h=\pm1$ its response, up to the common centering convention $e^{2ih\delta}$, is $(\sin^2\delta\pm h\sin\delta)/2$. The two absolute values sum to $|\sin\delta|\le1$. Tensoring one filter per nucleus therefore removes every coefficient missing any tagged spin. The total absolute weight on the other coefficients is at most one. Any real projection of the filtered echo is bounded above by $2^{1-k}$. The proof is uniform in **every rotation angle**. If the tag acts trivially the test loses sensitivity.

Let $v$ be a lower bound on the ideal projected score after accounting for all uncertainty. For any $r=2,\ldots,L+1$ the weight on components with fewer than $r$ factors meeting the named set satisfies

$$
w_{<r}\ge \max\{0,(v-2^{1-r})/(1-2^{1-r})\}.
$$

At $r=2$ those components have all named sites together. More generally, positive weight implies a factor containing at least $\lceil(L+1)/(r-1)\rceil$ named sites. For a single nucleus $\operatorname{Re}D_\pm z=(C X\pm S Y)/2$. With simultaneous bands one may choose either orientation and sign, giving the five-setting test.

### Two new settings for a stable repeat of the archived scan

For the [Penn trace](echo.md) let $j$ count **pairs** of nominal unit pulses. Use the even filter

$$
C'X=\frac12\left(\frac{X_4+X_{12}+X_{20}}3-
\frac{X_0+X_8+X_{16}+X_{24}}4\right)
$$

and $S'Y=(Y_{14}-Y_{10})/2$. These are centered at $j=12$. The first has zero sum and real centered response $u$ with $|u|\le1$ by its absolute coefficient sum. The second has centered response $i t$ with $t=\sin(2\delta)$ for the repeat angle per step. Thus the analogues of $D_\pm$ have total response magnitude $(|u+t|+|u-t|)/2=\max(|u|,|t|)\le1$. The same decision rule applies. The last zero-phase line must keep equal filter weight even though its exposure differs. Use **20 and 28** unit pulses for the orthogonal settings.

**The error grows with the number of pulses.** For a per-pulse half diamond-distance bound $d$, a telescoping sum costs $2m d$ for $m$ physical pulses. In this longer filter, the absolute normalized weights average 24 physical pulses, so allow **$48d$** on the combined score, or $24d_{\rm pair}$ for an independent bound on a two-pulse step. The shorter five-level distribution averages only two applications. Using its $4d$ allowance here could give a false positive.

[The long-echo control](../examples/long-echo.json) demonstrates the risk. Put $r=\sqrt{673^2+76^2}$. Take a product with electron Bloch vector $(-r/1062,0,0)$ and nuclear vector $(673,-76,0)/r$, and use a controlled nuclear flip for the decoder. Replace the ideal pulse $R=\exp(-i\pi Z_n/16)$ by $\exp(i s Y_e Z_n)R$ for $s=0.015$. Its half diamond distance is $\sin s\le0.015$. The coherent error commutes with $X_e X_n$, so the entire first-axis curve is unchanged from the archived candidate. On the other axis the mean after $m$ pulses is

$$Y_m=(673\sin\phi-76\cos\phi)\sin(2ms)/r,\qquad\phi=m\pi/8.$$

This gives $|C'|\simeq0.634$ and $|S'|\simeq0.651$. A short-schedule penalty would claim a shared factor. The correct bound leaves the product control open.

An experimentally stable comparison requires a repeat or a validated drift budget between old and new preparations. The archived file alone cannot support this decision.

### Why five levels are useful

A small optimality statement concerns filters on the **complex** echo, with one bounded signed analyzer per draw. Suppose $H(\delta)=\sum_m c_m e^{im\delta}$ has integer repeat indices, $\sum|c_m|\le1$, $H(0)=0$, $|H(\delta)|+|H(-\delta)|\le1$ for every angle, and $|H(\pi/2)|=1$. Then at least five nonzero coefficients are required.

Indeed equality in the triangle inequality forces $c_m$ up to a common phase to be $p_m i^{-m}$ with $p_m\ge0$, $\sum p_m=1$. The zeros at zero and $-\pi/2$ require equal masses $1/4$ on the four residue classes modulo four. Also $H'(-\pi/2)=0$. If the derivative were nonzero, the absolute value near this zero would grow linearly while the smooth maximum near $\pi/2$ falls only quadratically, contradicting the uniform bound. Thus $\sum_m(-1)^m m p_m=0$. With only four levels, one per residue class, the sum of the two even indices and the sum of the two odd indices would have to agree. They differ by two modulo four. Our five levels attain unit response. This does not rule out other measurement architectures.

## Sampling many tags

Each filter has absolute coefficient sum one. A uniform independent three-bit symbol per nucleus implements the following distribution for $D_+$.

| Octal draw | 0 | 1 or 2 | 3 or 4 | 5 or 6 | 7 |
|---|---:|---:|---:|---:|---:|
| Repeats | 0 | 1 | 2 | 3 | 4 |
| Phase multiplier | $-1$ | $i$ | $1$ | $-i$ | $-1$ |

Conjugate the multipliers for $D_-$. Multiply them together, with a prechosen global factor $i^p$. For multipliers $1,i,-1,-i$, measure the signed electron axes $X,-Y,-X,Y$ respectively. The average signed outcome estimates the real projection exactly. The [setting compiler](../quantum_ruler/tags.py) maps supplied digits to repeats and the signed readout. A deterministic example is

```sh
python3 -S -m quantum_ruler tag-setting 257 --signs=++- --phase 0
```

This gives repeats 1, 3, 4 and readout $-X$. For experimental use draw fresh independent uniform digits. Fix the site order, signs and phase before the test, or select them on separate data. Pulse duration, readout noise and addressability still constrain the experiment.

For independent signed binary outcomes with $N$ trials, $n_+$ positive, and one-sided risk $\alpha$, Hoeffding gives the lower bound

$$v \ge 2n_+/N-1-\sqrt{2\log(1/\alpha)/N}-\epsilon,$$

where $\epsilon$ bounds the mean bias relative to the ideal score. This **additive statistical penalty** does not grow with the number of nuclei. The physical contrast may decay quickly with $L$, tag angle errors or preparation quality. Use [the design file](../examples/tags.json) for an illustrative 40,000-shot calculation with 35,000 positive outcomes, $\alpha=0.01$ and $\epsilon=0.04$. The compulsory joined weight exceeds 38.96%. These are planned outcomes. The archived photon totals are not signed binary electron outcomes.

## What can fake the effect?

* If a phase pulse acts on a different nucleus, a Bell pair of the electron with that spectator can give score one while the named nucleus is a product. This is an explicit [regression test](../tests/test_echo.py). Parallel phase operations, which occur in the [source experiment](https://arxiv.org/html/2508.08465v1), require separate address validation, refocusing or a leakage bound.
* A noncontrolled decoder can swap a rotated product nucleus into the electron. A phase-dependent decoder or correlated setting choices can also invalidate the bound. Zero-contrast or omitted trials must remain in the sampling model. The score is about the state present **before** the tags.
* One conservative budget uses a half diamond-distance error $d_j$ per application relative to the corresponding fixed local gate. Assume bounds for that use even on inputs entangled with spectators. Telescoping and the norm-one analyzer charge at most $2\sum_j m_j d_j$ for a setting. Each tag has mean repeat count two under the specified sampling, giving $\epsilon\le4\sum_j d_j$ for this source alone. Add certified preparation drift, decoder and readout errors. If they swamp the entire signal the result is open.
* For genuine reduced-pair claims see the [separate calibrated test](echo.md#a-distinct-reduced-pair-test). A shared factor here can include inaccessible spins.

For `qr-tags/1`, `bias_upper` covers all residual error on the normalized score. Supply `per_repeat_errors` as a list of half diamond-distance caps, one for each named nucleus, to charge them separately. When omitted from short schedules, include their entire effect in `bias_upper`. The `long-echo` schedule requires this list explicitly in physical pulse units. Use a zero only if the corresponding error is absent or already fully covered. The reported `bias_upper` is the sum of the residual and the computed charge.

## Relation to earlier methods

[Multiple-quantum coherence bounds](https://arxiv.org/abs/1706.01616), [GHZ verification via phase scans](https://arxiv.org/abs/1905.05720) and [randomized fidelity estimation](https://arxiv.org/abs/1104.4695) motivate different parts of the calculation. The specific target here is a named-site partition bound under a controlled decoder, with an unknown angle at each local tag and a single signed electron analyzer per draw. No historical priority claim is required for its validity.

```sh
python3 -S -m quantum_ruler analyze examples/five.json
python3 -S -m quantum_ruler analyze examples/long-echo.json
python3 -S -m quantum_ruler verify examples/tags.json reports/tags.json
python3 -m unittest tests.test_echo -v
```
