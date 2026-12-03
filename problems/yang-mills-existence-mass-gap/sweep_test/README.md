# Time-ordered Wilson sweep experiments

These are finite-volume tests of the auxiliary heat-bath operator in the [cubic momentum paper](../paper/cubic-gap.pdf). Each simulation uses periodic, isotropic SU(2) Wilson theory on an even four-torus. No physical length scale is fitted.

The first experiment uses a bare plaquette, a two-by-two spatial square, and a linear combination fitted on one hot and one cold chain and evaluated on the other two. The second uses three spatial APE passes fixed before collecting fresh observations. The third compares even and odd time slices and tests the stationary intermediate-snapshot identity on fresh chains. Each Fourier weight is applied at the physical center of a face. Averaging over the first cubic momentum star preserves proper cubic rotations. The trial means vanish exactly by spatial translation symmetry. [Pilot design](pilot-design.md) · [APE follow-up](ape-followup.md) · [Time-parity follow-up](parity-plan.md)

## Reproduction

From this folder, use a C++17 compiler and Python 3. The analysis uses the Python standard library. The archived runs used Apple clang 21 on arm64 macOS. Compiler and floating-point library differences can change seeded Monte Carlo trajectories.

~~~sh
c++ -O3 -std=c++17 heatbath.cpp -o heatbath
./heatbath --self-test
python3 propagation_check.py
python3 bridge_check.py
python3 -m zipfile -e chains.zip raw
python3 analyze.py raw/pilot
python3 analyze_ape_followup.py raw/followup
python3 analyze_parity.py raw/parity
~~~

To regenerate the experiments from the recorded seeds, write to fresh directories.

~~~sh
python3 run_pilot.py ./heatbath reproduced-pilot --jobs 4
python3 run_ape_followup.py ./heatbath reproduced-ape --jobs 4
python3 run_parity.py ./heatbath reproduced-parity --jobs 4
~~~

## Interpreting the estimates

The twin sweeps use independent conditional noise and share their input and scan order. At equilibrium their normalized cross moment equals the trial Rayleigh quotient of the average of the forward–reverse operators. This gives a population lower bound on the operator norm. The estimates use finite autocorrelated chains. Hot/cold diagnostics, block standard errors and comparison with independent Haar sampling at zero coupling are recorded. None gives a rigorous upper bound on the operator norm.

At inverse coupling 2.4 the bare plaquette estimates exceed the conservative ceilings for the direction/parity scan. For the time-ordered scan, spatial smearing gives estimates of 0.208 and 0.406 on sides 4 and 6. The corresponding trial ceilings are 0.316 and 0.570, using an inner momentum radius of three quarters of the first lattice momentum separately on each box. The limiting criterion requires a single fixed physical annulus, a positive margin, control of the relevant probes and their identification in the reconstructed theory.

The [raw archive](chains.zip) contains all 40 compressed per-chain CSV files. Its SHA-256 is `17312d63cd23dc0b12d8c5d7b0e1e6a9a894ddbb4d5e345d4a74c1d2bdb400b9`.

## Physical transfer on the periodic lattice

The [physical-time experiment](physical/) measures correlations between different time slices within one Wilson configuration. Its 12 additional chains test periodic log-convexity and the reflected temporal difference on actual four-dimensional SU(2) lattices. The [exact transfer check](periodic_check.py) verifies the difference identity and illustrates the two-boundary conditional norm in a five-state model. Run it with `python3 periodic_check.py`.

The [phase-marker control](phase_marker_check.py) computes the effect of changing how fast a marked phase concentrates as the physical time separation grows. Run `python3 phase_marker_check.py` to compare exact finite-phase difference identities and the continuous-phase quadrature with the analytic rate in the [selected-phase paper](../paper/phase-threshold.pdf).
