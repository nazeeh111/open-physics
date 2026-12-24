# A finite Bell test at visibility 173/250

The accompanying paper specifies an integer matrix with 4,194,304 settings on each side and exact unit Bloch vectors. Both parties use the same list of axes. The Bell functional on the singlet correlations uses the negative of the tabulated matrix. There is one copy, every measurement is binary and projective, and every trial counts.

## Reproduce the proof

Run from this directory or the `anc/` directory in the source archive.

```sh
python3 -ESBu verify.py
```

Use Python 3.11 or newer and a C++20 compiler with signed and unsigned 128-bit integers, checked addition, `-ftrapv` and IEEE binary64 in round-to-nearest mode. Set `CXX` to the compiler executable if needed. The script uses only the Python standard library, compiles in the system temporary directory, and disables fast math and floating-point contraction. It reads all inputs locally and needs no optimizer.

The most expensive step is verifying 654 comparison regions, with 4,565,870 control rows and 19,155,445,037 unordered pairs including diagonals. Each verification path checks all the pairs. Run time depends on the compiler and processor. Two regions are processed concurrently by default. Use `--jobs 1` for a serial run or `--jobs 4` to increase concurrency. Progress reports list the record number and an upper bound rounded **up** in billionths. Acceptance uses strict comparisons before that rounding.

The default run checks the data manifest, geometry, finite transfer, latitude estimates, polygon bounds and every record by both methods. It must exit successfully and end with

```text
Both verifications passed. The single-copy projective Werner state at v=173/250 is Bell-nonlocal.
```

The following options are for inspection. A partial check establishes only the indicated part.

| Option | Operation |
|---|---|
| `--entry 4190208 4192256` | Evaluate one coefficient as `-192398034936` by both formulas, also with indices exchanged. This query skips the manifest and global proof. |
| `--part inputs` | Check the manifest, elementary inequalities and framing of the records. |
| `--part finite` | Verify the quadrature tables, polynomial coefficients, rounding and exact final inequality conditional on the spherical bound. |
| `--part latitude` | Verify the two large-residual comparisons, including all 30 closed intervals and the 13 polygons. |
| `--part cover` | Prove that the regions cover every required amplitude and phase, conditional on their guarantees. |
| `--part charts` | Check the guarantees of all regions. |
| `--record 0 --record 1` | Check two specific regions. The first record has index zero. |
| `--path first` or `--path second` | Select one arithmetic path. |

## The finite matrix

Write $N=2048$ and $i=2Na+j$ with $0\le a<N/2$ and $0\le j<2N$. If $z_a$ is positive root number $a$ of $P_N$ in **decreasing** order and $r_a=\sqrt{1-z_a^2}$, take the direction

$$
u_i=(r_a\cos(\pi j/N),r_a\sin(\pi j/N),z_a).
$$

The file `matrix.json` specifies the integer matrix, including the exact rounding convention. Each row of `latitude` begins with an auxiliary root isolator on scale $2^{192}$. Divide the remaining three entries by $2^{128}$ to get $\tilde z_a,\tilde r_a,\tilde\omega_i$. Use the same divisor for the cosines in `azimuth` and the six coefficients of the odd polynomial $\tilde k$ in `kernel`, in increasing order. The cosines are given for indices $0$ through $N/2$ and extended by symmetry and a sign change on a shift by $N$.

For $i'=2Na'+j'$ take

$$
M_{ii'}=\left\lfloor 2^{80}\tilde\omega_i\tilde\omega_{i'}\,\tilde k
\left(\tilde z_a\tilde z_{a'}+\tilde r_a\tilde r_{a'}\widetilde{\cos}(\pi(j-j')/N)\right)\right\rfloor .
$$

The settings use the exact roots. The tildes apply only to the coefficient formula. `quadrature.py` uses scaled integer evaluation, and `confirm.py` uses rational Horner evaluation. The proof bounds the error in every entry by a uniform argument. There is no need to materialize $2^{44}$ entries.

## What the calculations certify

Let $Q=|\sum M_{ij} u_i\cdot u_j|$ and let $C$ be the largest absolute score over arbitrary deterministic signs on the two menus. The exact checks give

$$
\begin{aligned}
Q&\ge Q_-=\frac{21288401897667331001799127713355661312}{17609378500609},\\
C&\le C_+=836575458282688146356331,\\
173Q_--250C_+&=\frac{55991375758124702711556903012226}{17609378500609}>0.
\end{aligned}
$$

The proof of the classical bound starts with a degree-eleven rotationally invariant kernel. A positive quadrature rule turns every pair of sign lists into bounded responses on the whole sphere. The continuous comparison bounds the absolute score for every such pair by $691999/10^6$. The vector score before integer approximation is $(4196350/4196353)^2$. The rounding budget is below $2^{45}$ for either score. The stronger estimate $K_{\mathrm G}(3)>10^6/691999$ follows by taking the limit through finite quadrature rules.

## Inputs and arithmetic

- `laws.json` contains two lists of velocity records, with 18 and 14 nodes. `latitude.py` checks 163,559 triangle weights, the node partitions and the thresholds. `geometry.py`, `moments.py`, `spectral.py` and `segments.py` use associated Legendre polynomials, integrated moments and Schur complements. `alternate.py`, `envelope.py` and `reverse.py` use monomials, positive series bounds and integer triangular factors. Both check all intervening latitudes and all angular frequencies.
- `polygons.json` contains the regular polygon statistics. `words.cpp` with `polygons.py` uses Gray order and a Legendre recurrence. `cycles.cpp` with `cyclic.py` uses cyclic orbits and a Laurent expansion. Both include the infinite spectral tail.
- `charts.bin` contains the comparison regions. `cover.py` proves complete coverage by rectangles and `triangles.py` uses an independent triangular subdivision. Both check closed intervals of phases with inward rounding. Neither tests only a set of sample points.
- `primary/` uses certified binary64 enclosures and integer Fourier convolutions. `independent/` uses dyadic endpoints, a discrete Fourier transform with analytic tail bounds and a different harmonic basis. In both calculations the inverse and inertia, interpolation errors, mass caps and every directed charge are verified. Decimal progress diagnostics do not determine the inequalities.
- `records.py` decodes the common data. `SHA256SUMS` lists the inputs, source and these instructions. Both calculations implement the same mathematical proof. They use separate arithmetic with common data and a shared driver.

## Binary record format

The first two lines of `charts.bin` are `KG3-CHARTS-1` and the decimal number of records. Each record starts with nine newline-terminated ASCII lines of space-separated decimal integers.

1. Grid parameters $p,n,l,j_0,k_0$, three angular sizes $n_a,n_l,n_g$ and the first calculation's convolution cutoff.
2. Three nontrivial Cartesian centre coordinates on scale $10^9$, then radius, excess threshold and blend on scale $10^6$, then two prices on scale $10^9$.
3. Six field multipliers on scale $2^{46}$.
4. Three rows for Alice, then three for Bob, with the real and imaginary parts of the angular coefficients on scale $2^{46}$. The tilt uses positive odd frequencies through $2n_a-1$. The angular price and trial reciprocal use nonnegative even frequencies through $2n_l$ and $2n_g$ respectively. Use conjugation for negative frequencies.

The ninth newline is immediately followed by $2pn$ little-endian unsigned 32-bit words. The ordering is by party, then by longitude index, with the meridian index varying fastest. The low and high halves encode a positive splitting weight and a nonnegative multiplier. The paper specifies the decoding and the two rounding rules. The next record starts immediately after the words. No precomputed inverse or verification result is stored.

## Attribution and scope

The equivalence is due to [Acín, Gisin and Toner](https://arxiv.org/abs/quant-ph/0606138). The polygon method and positive transfer follow [Pokutta](https://lemmata.iol.berlin/grothendieck-lower-bounds/). The manuscript identifies the earlier kernel, polygon weights, latitude records, other prior work and contributions to the present proof. No large external search theorem or local-model calculation is a prerequisite for this violation.

The proof addresses existence of a finite violating menu. It leaves the exact visibility threshold and the minimum number of settings undetermined.
