# One-plaquette transfer and Hamiltonian calibration

Run `python3 plaquette.py` in this directory and compare standard output with [thermal-calibration.csv](thermal-calibration.csv). No external Python packages are required. The [slab paper](../paper/slab-transfer.pdf) derives the transfer and Hamiltonian matrices at fixed spatial spacing. The [earlier radial reduction](../tube.md) gives the character-basis convention.

The code uses approximate eigenvectors as candidates and rational Bessel series bounds and residual estimates to enclose eigenvalues of the infinite matrix. A min–max bound on the third eigenvalue identifies the first two. The two couplings illustrate one case within the proved range and one outside it. Only the square has been diagonalized; the spatial-volume estimate uses the separate replica proof.

A [finite-volume spatial response calculation](spatial-response.md) relates the first electric plaquette channel to the three-dimensional plaquette covariance at arbitrary fixed spatial coupling. Its remainder is volume dependent.

Run `python3 raw_swap.py` with NumPy installed for the equal-intensity SU(2) exchange integral. It compares two quadrature orders and prints the scaled limiting constant. The weak-coupling theorem averages the actual random Wilson staples analytically.

For a finite Wilson check, compile `c++ -std=c++17 -O3 link-swap.cpp -o link-swap` from this directory and run `./link-swap`. The [archived estimates](link-swap.csv) use four independently seeded pairs on a periodic 4⁴ lattice per coupling, with hot and cold starts and 256-observation primary block errors. At β=12 the Haar-frame-averaged raw estimate was 0.0016942 ± 0.0000151 and the staple-aligned estimate was 0.98837 ± 0.00018. The observations within each pair of chains are autocorrelated. These are one-link acceptance diagnostics at fixed cutoff.

For the repeated-exchange stress test, build `c++ -std=c++17 -O3 toron-relax.cpp -o toron-relax` and run `./toron-relax`. The [seeded results](toron-relax.csv) use initial link perturbations of radius at most 1/(8192n) around two flat backgrounds. The experiment compares each action increment with the escape bound and monitors a fixed winding loop. The initialization deliberately selects the trapping region.
