# One-plaquette transfer and Hamiltonian calibration

Run `python3 plaquette.py` in this directory and compare standard output with [thermal-calibration.csv](thermal-calibration.csv). No external Python packages are required. The [slab paper](../paper/slab-transfer.pdf) derives the transfer and Hamiltonian matrices at fixed spatial spacing. The [earlier radial reduction](../tube.md) gives the character-basis convention.

The code uses approximate eigenvectors as candidates and rational Bessel series bounds and residual estimates to enclose eigenvalues of the infinite matrix. A min–max bound on the third eigenvalue identifies the first two. The two couplings illustrate one case within the proved range and one outside it. Only the square has been diagonalized; the spatial-volume estimate uses the separate replica proof.

A [finite-volume spatial response calculation](spatial-response.md) relates the first electric plaquette channel to the three-dimensional plaquette covariance at arbitrary fixed spatial coupling. Its remainder is volume dependent.
