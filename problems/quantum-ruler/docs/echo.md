# A photon scan with two indistinguishable explanations

**A single electron readout can hide the difference between zero and maximal electron–nuclear entanglement.** In the archived example below, a separable mixture and a Bell state predict exactly the same mean at every phase under the same ideal decoder. Both fit the count ranges, including the calibration lines. Repeating the same measurement more precisely cannot distinguish these states.

This is an identifiability result about **one measurement family**. It does not say that the experiment prepared the separable state. Characterization of the initial state, pulse sequence, additional tomography and gate modeling can supply independent constraints. We do not analyze those as a joint record. This room-temperature specimen is separate from [the cryogenic register](register.md).

## The archive and what we actually read

[Minnella, Ouellet, Klein and Bassett](https://arxiv.org/html/2508.08465v1) study a nitrogen-vacancy electron and carbon nuclei in diamond at room temperature. The pulse scheme encodes phase on the nuclei before a controlled decoding operation and a fluorescence measurement of the electron. See the preprint's Fig. 2, Methods V.5 and Supplementary Sections VII–VIII, and the [journal article](https://doi.org/10.1038/s41565-026-02254-6).

We used the [authors' public example and acquisition code](https://github.com/penn-qel/parallel_entanglement/tree/baa90d18de014834154d0021616ca7e7560f5692/data%20processing). Their example notebook identifies the single-nucleus scan as $q_1$. The exact name is `example_data_125iMQC_L1_C0_111824.mat`. The full [Zenodo collection](https://doi.org/10.5281/zenodo.20969058) is a separate resource. We make no assertion about a match to the final plotted points or access to that full collection.

The [small ledger](../quantum_ruler/data/echo.json) contains the commit, file hash, line codes and 81 aggregated counts. The [independent reader](../quantum_ruler/echo_archive.py) checks the SHA-256 before decoding the three little-endian MATLAB 5 matrices. It verifies the calibration, scan variable, repetition settings, randomized-order flag, acquisition dimensions and every recorded line identifier. No upstream acquisition software runs.

| Segment | Repetitions | Recorded differences | Photons |
|---|---:|---:|---:|
| 1 | 38,000 | 1,025,999 | 66,621 |
| 2 | 39,000 | 1,052,999 | 67,948 |
| 3 | 23,000 | 620,999 | 39,980 |
| Total | 100,000 | 2,699,997 | 174,549 |

Each counter resets between segments. Within a segment the differences of `ctr3` follow $1,1,2,\ldots,26$ repeatedly. This supplies a line-by-line cross-check on `ctr2`, the photon counter, except that the two calibration labels coincide and their ordering comes from the stated convention. There is no difference after the last sample of each segment. The authors' reshaping convention pads it with zero. We retain the same photon totals and reduce exposure for the last line to **99,997**. This treats three absent differences as missing observations. See the [reconstruction record](../reports/acquisition.json).

The first two lines give 7,452 bright and 5,321 dark photons. The next 25 lines scan 0 to 48 nuclear gate repeats in steps of two. Denote their indices by $j=0,\ldots,24$. The acquisition is interleaved in a fixed order. Drifts synchronized to a line can mimic a signal. The counting model below cannot exclude this systematic error.

## A pair of explicit states

Use Pauli matrices with eigenvalues $\pm1$ for both qubits. Take the ideal conditional decoder of the single-nucleus example,

$$
D=\exp[-i\pi Z_e X_n/4].
$$

The nuclear phase gate is $R_\phi=\exp[-i\phi Z_n/2]$. The measured electron observable pulled back to the state before phase encoding is

$$
R_\phi^\dagger D^\dagger X_e D R_\phi
= -Y_e\otimes(X_n\cos\phi-Y_n\sin\phi).
$$

This idealization sets the phase to $\phi_j=j\pi/4$. One step then uses two nominal repeats, consistent with four repeats per quarter turn. See the authors' Table 5 for measured deviations. The mathematical ambiguity below holds for arbitrary phase values.

Define a unit vector $n=(673,-76,\sqrt{669139})/1062$. Write $|a\rangle=|+Y\rangle_e|+n\rangle_n$ and $|b\rangle=|-Y\rangle_e|-n\rangle_n$. Compare

$$
\rho_{\rm sep}=(|a\rangle\langle a|+|b\rangle\langle b|)/2,\qquad
|\Psi\rangle=(|a\rangle+|b\rangle)/\sqrt2 .
$$

The second vector has equal Schmidt weights. Both single-qubit marginals are maximally mixed in either case. The cross terms vanish in every measurement of $Y_e\otimes B_n$, so **the entire curve is identical**. The same argument works for arbitrary common changes in phase calibration.

Use candidate bright and dark means 7,560 and 5,436 per 100,000 exposures. The common predicted signal means at that exposure are

$$
\mu_j=6498-673\cos(j\pi/4)-76\sin(j\pi/4).
$$

Multiply by the actual exposure fraction on each line. Across all 27 pooled observations the largest $|y-\mu|/\sqrt\mu$ is below **1.560**. Across all 81 separate segment observations it is below **1.821**. The software checks both families independently with outward square-root rounding. These candidate parameters were selected after looking at the scan. They are an existence construction, with no fitted-parameter significance claimed.

### The ambiguity persists for arbitrary controlled rotations

Consider just an electron and one nuclear qubit. Fix any controlled decoder $D=|0\rangle\langle0|\otimes U_0+|1\rangle\langle1|\otimes U_1$ and a transverse electron readout. Up to a phase absorbed into the electron axes, $U_0^\dagger U_1=aI+i\,\mathbf b\cdot\boldsymbol\sigma$ for real $a,\mathbf b$. Pulling back the readout for **any** nuclear rotation gives a linear combination of the four observables

$$
X_e\otimes I,\qquad Y_e\otimes X_n,\quad Y_e\otimes Y_n,\quad Y_e\otimes Z_n
$$

in rotated axes. They square to identity and pairwise anticommute. Thus their mean vector $(x,\mathbf y)$ has norm at most one, by squaring the linear combination in the direction of that vector. The product of an electron with Bloch vector $(x,\|\mathbf y\|,0)$ and a nuclear spin with vector $\mathbf y/\|\mathbf y\|$ gives the very same four numbers. For zero $\mathbf y$ take a mixed nucleus. This proves a product completion for every such scan without specifying the input preparation. The explicit pair above additionally matches the two single-spin marginals.

## Counting assumptions and a second measurement

For each family separately, suppose the counts have Poisson marginals with their true means. The [count envelopes](../quantum_ruler/counts.py) use integer outward inverse tail bounds with a union bound. For $m$ lines take $t$ satisfying $2m e^{-t}\le0.05$, and $r=\lceil\sqrt{2yt}\rceil$. The interval $[\max(0,y-r-t), y+r+2t]$ covers a Poisson mean except for probability at most $2e^{-t}$. This follows by Chernoff inversion, using the lower-tail rate at least $(\mu-y)^2/(2\mu)$ for $y\le\mu$ and the upper-tail rate at least $(y-\mu)^2/(2y)$ for $y\ge\mu$. Both constructed explanations pass all intervals for $t=7$ pooled and $t=9$ by segment. A compatible mean vector does not identify the true parameters or validate Poisson statistics.

A second statistic prepares a more decisive experiment. Subtract the mean photon **rate** at $j=0,8,16,24$ from that at $j=4,12,20$, averaging lines equally within each group. Divide by the bright minus dark rate. The result is **0.626993750** rounded down. It estimates a symmetric contrast $C$ in electron Pauli units because bright population is $(1+\langle X_e\rangle)/2$ in this measurement convention. At any true fixed response it is a contrast of means. The ratio of the observed rates is a point estimate, without a claim of unbiasedness.

There is a short exact check of how much precision the file offers. The grouped counts for bright, dark, three peaks, first three troughs and final trough are $(7452,5321,21443,17515,5731)$ with exposures $(100000,100000,300000,300000,99997)$. Assume independent Poisson sums and a positive true reference gap. Under $C\le0.48$, with $w=(-0.48,0.48,1,-3/4,-1/4)$ and exposures $N_i$, the statistic

$$
E=\prod_i(1+100000w_i/(25N_i))^{y_i}
$$

has expectation at most one by the Poisson probability generating function. All factors are positive. The code bounds $\log E$ from below by 7.11056 via a fourth-order polynomial and an absolute series tail. It checks $e^7>1024$ with a positive partial sum. The probability of crossing 1,024 in a **fixed** such test is at most $1/1024$. This is a retrospective sensitivity analysis. The cutoff, test factor and choice of contrast were explored on the data. No post-selection confidence or experimental entanglement detection is claimed.

For a repeat, predeclare the contrast and independently validate the response. Measure the orthogonal electron quadrature at **20 and 28 gate repeats** on the same preparation, interleaved with the first scan. Write $S=(\langle Y_e\rangle_{14}-\langle Y_e\rangle_{10})/2$. If $|C|$ has a simultaneous lower bound 0.48, require $|S|>0.52+2\epsilon$ with $\epsilon$ a bound on bias of the combined score. [The phase-filter proof](tags.md) shows why, without equating the physical pulse angle to its nominal value. This longer schedule needs a combined score allowance of $48d$ for per-physical-pulse half diamond-distance cap $d$, plus any other errors. No archived second axis has been imputed.

## A distinct reduced-pair test

If two signed expectation intervals have actually been transferred to **Pauli products on the same reduced pair**, use [`qr-echo/1`](../examples/echo.json). Call the magnitudes' lower bounds $a,b$. Let the two electron axes have absolute dot product at most $e$, and the two nuclear axes at most $n$. A product state obeys

$$a+b\le c=\sqrt{(1+e)(1+n)}.$$

This follows by Cauchy on the two local means, whose squared sums are bounded by the largest eigenvalue of the two-axis Gram matrix. Convexity covers mixtures. A quantum pair is bounded by two, so every pure ensemble has entangled weight at least $\max(0,(a+b-c)/(2-c))$ if $c<2$. Orthogonal axes give a sharp bound. For $a+b\le1$ use a mixture of the two axis-aligned product correlations and the maximally mixed state. For $a+b>1$ mix a common Bell eigenstate of the two products with weight $a+b-1$ and the respective product correlations with weights $1-b,1-a$. Local signs can be changed to match the observations.

This stronger **marginal** claim requires an independently justified two-site operator model. The [tag method](tags.md) instead tolerates arbitrary hidden spins participating in the controlled decoder and gives a global statement.

```sh
python3 -m tools.fetch_archive --only echo
python3 -m quantum_ruler echo-archive .cache/penn
python3 -S -m quantum_ruler verify examples/echo.json reports/echo.json
```
