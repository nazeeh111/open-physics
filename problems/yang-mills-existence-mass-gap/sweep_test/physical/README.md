# Physical-time transfer pilot

This pilot measures correlations between Euclidean-time slices of a single four-dimensional periodic SU(2) Wilson configuration. The ETO sweeps only generate configurations. The lag below counts time **slices**, regardless of how many sweeps separate saved configurations.

## Fixed design before production

Use the three settings (L,β) = (4,0), (4,2.4), (6,2.4), in that order with case index i = 0,1,2. Take four fresh seeds 69100000+1000i+j for j = 0,1,2,3, alternating hot and cold starts. Burn 1,000 sweeps at β=2.4 and 32 at β=0. Save 4,096 configurations per chain at stride two. Use the original randomized spatial frame ETO update, without forks or multilevel sampling.

On each time slice perform three simultaneous spatial APE steps at α=0.5. Sum the normalized smeared spatial plaquette defects over all positions and orientations, weighting each by the sum of cos(2πxᵢ/L) over the three axes evaluated at its plaquette center. Divide by 9L³ to obtain Fₜ. Its translation-invariant equilibrium mean is exactly zero. Each saved configuration is checked against the existing whole-torus APE mode, which equals the average of Fₜ over t.

Average Fₜ Fₜ₊ₙ over all periodic time origins in each saved configuration, then over the four chains. Report C(n), C(n)/C(0), and the thermal Hankel minors M(n)=C(n−1)C(n+1)−C(n)² for 1≤n≤L/2, both raw and normalized by C(0)². Periodicity gives C(L/2+1)=C(L/2−1). Use complete configurations as observations and delete consecutive blocks **within** chains. Estimate standard errors at 64, 256 (primary), and 512 configurations per block, plus deletion of an entire chain. Report hot/cold estimates for each quantity and mean plaquette traces. No mass fit or volume extrapolation is specified.

For the positive physical transfer T and this real spatial-slice observable, the thermal covariance at integer time separation is Tr(Tᴸ⁻ⁿ F Tⁿ F)/Tr(Tᴸ). In its eigenbasis each term is a nonnegative weight times an exponential in n (or take an approximation by positive eigenvalues for a null space). Cauchy–Schwarz therefore gives M(n)≥0 for 1≤n≤L−1. At β=0 distinct time slices are independent and C(n)=0 for 0<n<L. Short periodic measurements include both propagation directions.

## Reproduction

From this directory, regenerate [the summary](summary.csv) directly from [the raw configurations' slice measurements](raw.zip):

~~~sh
python3 -B analyze.py raw.zip
~~~

To repeat the Monte Carlo calculation with a fresh local output directory:

~~~sh
c++ -std=c++17 -O3 thermal.cpp -o ./thermal
python3 -B run.py ./thermal ./new-raw --jobs 4
python3 -B analyze.py ./new-raw
python3 -B archive.py ./new-raw ./new-raw.zip
~~~

Each archive member contains one chain's ordered slice modes, sweep numbers, plaquette traces, seeds and starts. All time origins from one configuration stay together in each jackknife deletion. The normalized minors are plug-in estimates formed from the pooled covariance estimates; sampling noise can make them negative. The lattice spacing has not been calibrated in physical length units.

## Follow-up on signed temporal differences

Reusing all saved configurations, we also evaluated the oppositely oriented differences of two reflected words one time step wide,
\[
C_\Delta(n)=\mathbb E[(F_t-F_{t-1})(F_{t+n}-F_{t+n+1})]
=C(n)-2C(n+1)+C(n+2).
\]
The table uses the original \(C(0)\) for normalization. The delete-256-configuration block jackknife recomputes the three correlated lags and the denominator together. The [summary CSV](summary.csv) includes the alternate block errors, individual chains and start averages. A direct multiplication of the two differences on the archived slice data independently reproduced the table.

| Side | β | n | CΔ(n)/C(0) |
|---|---|---|---|
| 4 | 0 | 0 | 1.01399 ± 0.00941 |
| 4 | 0 | 1 | −0.01423 ± 0.01300 |
| 4 | 2.4 | 0 | 0.85539 ± 0.00930 |
| 4 | 2.4 | 1 | 0.12339 ± 0.01356 |
| 6 | 2.4 | 0 | 0.72942 ± 0.00777 |
| 6 | 2.4 | 1 | 0.10037 ± 0.00668 |
| 6 | 2.4 | 2 | 0.04046 ± 0.00963 |

At the level of equilibrium expectations each numerator is nonnegative: in the eigenbasis with nonnegative transfer eigenvalues \(t_i\), its thermal spectral weight is proportional to \(t_i^{L-n-2}t_j^n(t_i-t_j)^2|F_{ij}|^2\). The control has exact normalized answers 1 and 0. All measured signs were retained. At \(n=0\) the two words touch and the equal-slice term is unbuffered. The last listed lag on each torus uses \(C(L/2+1)=C(L/2-1)\). On side six, \(n=1\) instead uses the three distinct positive lags 1, 2 and 3, ending at the temporal midpoint. These short-period estimates do not certify a gap. Holding a nonzero difference width \(\tau\) fixed in physical time on a refining lattice would require growing the step count \(\ell\) with \(\ell a_t\to\tau\).

## Results

Each row below uses 16,384 saved configurations. Errors are 256-configuration delete-block jackknife standard errors. The complete table reports raw covariances, raw and normalized minors, alternate block sizes, whole-chain errors, starts, and individual chains.

| Side | β | n | C(n)/C(0) | [C(n−1)C(n+1)−C(n)²]/C(0)² |
|---|---|---|---|---|
| 4 | 0 | 1 | −0.00687 ± 0.00405 | 0.00020 ± 0.00537 |
| 4 | 0 | 2 | 0.00024 ± 0.00537 | 0.000047 ± 0.000056 |
| 4 | 2.4 | 1 | 0.08291 ± 0.00474 | 0.01434 ± 0.00682 |
| 4 | 2.4 | 2 | 0.02122 ± 0.00710 | 0.00642 ± 0.00072 |
| 6 | 2.4 | 1 | 0.14997 ± 0.00439 | 0.00688 ± 0.00399 |
| 6 | 2.4 | 2 | 0.02937 ± 0.00443 | 0.00051 ± 0.00071 |
| 6 | 2.4 | 3 | 0.00914 ± 0.00540 | 0.00078 ± 0.00022 |

At β=2.4 the hot/cold mean normalized plaquette traces were 0.63482/0.63486 on side 4 and 0.63179/0.63141 on side 6. The hot/cold lag-one normalized correlations were 0.08136/0.08444 and 0.15546/0.14456, respectively. The β=0 midpoint minor is quadratic in zero-mean estimated correlations. Its first derivative vanishes at the exact answer and the jackknife error there is only a diagnostic. These measurements probe the finite periodic transfer of one momentum-shell observable. Neither a mass fit nor a continuum spectral claim follows.

Archive SHA-256: `c4ce50a9dc12f1a369c98bb2bbf409ca3845cc9313ffbe3778ae41e811a14f74`.
