# A static ladder measurement beyond all pair checks

The geometry theorem accepts a single linear statistic of the equal-time spin structure factor. It can be measured with **nonnegative** weights. This matters because unobserved signal then needs no subtraction. The test applies to an even periodic ladder with at least 16 columns, or to the corresponding bulk limit. An array may be treated by separate ladder reductions with the same averaging weights. Resolving this statistic does not require that the specimen have the test Hamiltonian.

## Turn the theorem into an observable

Take the [spin convention](spectroscopy.md), including both signs of transfer, opposite momenta and the full spin trace divided by three. Write $dm_\pm$ for the even and odd measures. The total mass of their sum is exactly $1/2$. The test ratio $r$ is fixed by the analyst. Integrate
$$
W_r=\frac32\int (1-\cos q)(dm_++dm_-)+\frac{3r}{2}\int dm_-.
$$
With $u$ the mean leg dot product plus $r/2$ times the mean rung dot product, Fourier inversion gives
$$ u=3/4+3r/8-W_r.$$

Take $r=20/37$. The [independent-leg lower bound](geometry.md) for $u$ is $-0.46045$. Thus a lower bound on $W_r$ strictly exceeding $3/4+3r/8+0.46045$ suffices. Rounding up, **1.413153** is a sufficient target. A tighter measurement of the same scalar can force rectangles of spins. The implied shape does not assert the presence of pairwise entanglement between their endpoints.

The integral is in absolute per-spin units. Use the actual momentum projection, bound contributions from misassigned events, include the spin-component conversion and handle [coherence](interference.md). Missing positive signal can be dropped in a lower estimate of $W_r$. Renormalizing a partial spectrum to the full sum rule would eliminate this protection. An absolute first moment offers another route if the [exchange identity](pole.md) is justified.

## A finite positive control

The [state generator](../tools/control.py) constructs a periodic 16-rung ladder as two identical eight-rung tiles. Each tile is a normalized vector given by integer amplitudes in the zero-magnetization basis. The construction starts from all ones. For 240 steps it accumulates on each basis string the sum, over bonds with unlike spins, of its own amplitude plus the swapped amplitude times the bond weight. The weights are five on horizontal bonds and two on rungs. Each step rescales the largest amplitude to a million and rounds to the nearest integer with ties up. Finally change signs for odd up-spin parity on one sublattice. Integer products and sums use at most $2\cdot 86\cdot10^{12}+86\cdot10^6$ before rescaling and $12870\cdot10^{12}$ in overlaps. This specifies a state without any assertion about the error of an eigenvector.

Apply independent uniform spin rotations to the two tiles, and average over translations, row interchange and reflection. Twirling annihilates intertile spin correlations and preserves intratile scalar products. The swap operator gives the scalar on distinct sites as half the swap expectation minus $1/4$. The [exact dot products](../reports/static-state.json) give a leg average near −0.397868 and a rung average near −0.242288. Offset eight has zero cross-leg correlation. The remaining offsets follow by reflection. The minimum over **every** cross-leg scalar product is above −0.25. By rotational invariance each such pair is separable. No averaging over a measurement error is needed to conclude this about the constructed state.

Despite this, $u\simeq-0.463351$ and $W_r\simeq1.416053$. The [measurement file](../examples/static.json) uses $1.415053\le W_r\le1.417054$ and includes two unconstrained residual masses. Its cells represent momenta on the 16-point grid folded between zero and $\pi$. Each row coefficient encloses the exact cosine. The [verified measurement result](../reports/static.json) forces more than 6.21% of rung partners to share a factor, averaged over every product decomposition and position. The pair indicators alone are inconclusive.

## Why the period matters

On a four-rung ring take the product of two independent four-site spin-chain singlets, each mixed independently with 6% white noise. The masses in **each** channel at $q/\pi=0,1/2,1,3/2$ are $3/800,103/2400,77/480,103/2400$. The mean rung scalar vanishes and the mean leg scalar is −0.47. Applying the limit for longer rings here would incorrectly claim a violation. The [test suite](../tests/test_leakage.py) checks this through both the calibrated and counting paths. In spectrum and count records the ladder shape inference is disabled unless `periodic_columns` is explicitly set to `"bulk"` or to a qualified finite period. A short ladder still admits the pair tests.
