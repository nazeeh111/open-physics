# Independent APE measurement on the ETO chains

The original pilot motivated a fresh test with a spatially smeared plaquette. Before generating the follow-up chains we fixed three simultaneous spatial-only APE passes with coefficient 0.5 and the sampler's original centered first-shell phase and normalization. This is the only follow-up trial. No coefficient is trained on the new chains.

Use isotropic SU(2) at inverse coupling 2.4 on sides 4 and 6, with the ETO schedule. For side L use the four seeds from 31400000 + 100L through 31400003 + 100L, in order hot, cold, hot, cold. Discard 1,000 sweeps and keep 4,096 observations every two sweeps (9,192 total sweeps). Fork from the pre-sweep state at each retained observation, sharing the sampled color order with the primary update but using independent twin noise.

Use the exact translation-implied zero mean and pool over replicas. For primary and twin APE modes X and Y estimate the Rayleigh quotient by sum(XY)/sum((X²+Y²)/2). Compare it against sech²(0.75·2π/L) for this schedule. Report delta-method batch errors at 64, 256 and 512 paired observations per batch (respectively 128, 512 and 1,024 sweeps), four independent chain estimates, the between-chain error, and mean plaquette traces by start. Estimate errors rather than treating them as rigorous confidence bounds. A single small quotient cannot bound the full spectral radius from above.

Build the executable and run in a shell from this directory, with a fresh project-local output directory:

~~~sh
c++ -std=c++17 -O3 heatbath.cpp -o ./heatbath-followup
python3 run_ape_followup.py ./heatbath-followup ./ape-followup-raw --jobs 4
python3 analyze_ape_followup.py ./ape-followup-raw
~~~

## Results

Each side supplied 16,384 paired observations. At side 4 the estimated quotient is 0.20774 (estimated standard error 0.00824 with 256-pair blocks), against a ceiling of 0.31632. At side 6 it is 0.40624 (0.00874), against 0.56993. The 512-pair block errors are 0.00894 and 0.00902. Independently recomputing errors by a 256-pair delete-one-block jackknife gave 0.00824 and 0.00875. The [summary CSV](ape_followup_summary.csv) gives all four chain ratios per side, both start diagnostics and the predefined block comparisons.

The spatially smeared mode has a higher Rayleigh quotient than the original pilot’s bare plaquette mode at both sizes. Its estimate is still below each ceiling. An upper bound on the full sampler spectrum would require control of other observables; these measurements are finite-volume variational tests.

For this build the SHA-256 digest of the eight **uncompressed** CSV byte streams concatenated in lexicographic filename order was `15555612d6bd2c99f269d22aa8030c52ed6ba3a21775e3c0c153e3b143ce8e11`. Compiler and floating-point library differences can change the trajectories.
