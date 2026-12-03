# Even and odd spatial slices in the ETO sweep

Before generating these chains we fixed the first cubic momentum shell, the spatial plaquette after three simultaneous APE steps at coefficient 0.5, the ETO order, and the four-dimensional periodic Wilson model with β=2.4. Test L=4 and 6 with four new chains per side. Use seeds 47900000+100L+j with j=0,1,2,3 and hot, cold, hot, cold starts. Discard 1,000 sweeps. Retain 4,096 rows per chain, spaced by two sweeps, forking every retained row. The forward outputs share the input and the randomized spatial schedule and use independent update noise. No probe selection, training or tuning uses these chains.

Split the existing APE sum into E and O by the Euclidean time parity of each spatial face, with the original normalization for both. Check that E+O reproduces the full mode on the input U, primary output Y, and twin output Y′. Translation gives each mode mean zero at equilibrium. The primary spectral comparisons are R_E and R_O (symmetrized twin cross-moments divided by mean square), and the linear snapshot lower bound C²=Corr(E(U),O(U))², each compared only with sech²(0.75·2π/L). The exact projection inequality for this order gives R_E≥C². Also estimate R_E−C² directly. Test the snapshot identity by comparing the two moments E[O(U)(E(Y)+E(Y′))/2] and E[O(U)E(U)], both divided by the same sqrt(E[E(U)²] E[O(U)²]). Their difference should vanish in equilibrium even though the samples need not agree row by row.

Pool all chains with equal length. Estimate uncertainties by deleting one consecutive batch at a time, without crossing chain boundaries. Use 64, 256, and 512 pairs per batch, reporting the 256-pair value as primary. Also use deletion of one entire chain and record individual-chain values and mean plaquette traces by start. All errors are empirical Monte Carlo estimates. These short periodic histories do not implement the infinite-time two-neighbor bridge integral.

~~~sh
c++ -std=c++17 -O3 heatbath.cpp -o ./heatbath-parity
python3 run_parity.py ./heatbath-parity ./parity-raw --jobs 4
python3 analyze_parity.py ./parity-raw
~~~

## Observations

The normalized snapshot difference uses the same odd input in both terms and the prespecified twin average for the even output. The errors below are delete-one-batch jackknife standard errors with 256 pairs per batch. Each side has 16,384 pairs.

| L | R_E | R_O | Input Corr² | Preset ceiling | Snapshot after − before |
|---|---|---|---|---|---|
| 4 | 0.18099 ± 0.00871 | 0.13187 ± 0.00888 | 0.02969 ± 0.00315 | 0.31632 | −0.01205 ± 0.00899 |
| 6 | 0.31742 ± 0.00731 | 0.28751 ± 0.00686 | 0.08106 ± 0.00514 | 0.56993 | +0.00078 ± 0.00744 |

The linear odd-slice predictor gave a lower value than the even-output trial, with paired differences 0.15130 ± 0.00968 and 0.23635 ± 0.00760. Neither parity trial reached the finite-volume ceiling. The snapshot differences are compatible with zero at the reported precision. The largest absolute discrepancy between E+O and the independently accumulated full APE mode was 2.04×10⁻¹⁷. The [complete summary](parity_summary.csv) includes both individual snapshot terms, batch-size sensitivity, individual chains and hot/cold diagnostics. The comparison uses one odd-slice predictor; its squared correlation does not determine the nonlinear conditional expectation or the supremum over all predictors.

For this build the SHA-256 digest of the eight uncompressed CSV byte streams concatenated in lexicographic filename order was `cedc9fdede4fbf0b3b0232a949a1b04aa151b093da4c44ebe713538dec3927b8`.
