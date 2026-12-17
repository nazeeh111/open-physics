# Checking the seven-axis bound

Run `python3 verify.py` in this directory, or `python3 anc/verify.py` beside the unpacked LaTeX source. Use Python 3.11 or newer with assertions enabled, a little-endian host, and a C++20 compiler supporting signed 128-bit integers. The default command is `c++`. Set `CXX` to the compiler path to override it. Temporary files are created in the system temporary directory. No packages, network, upstream search trees or floating-point libraries are needed.

The common input `profiles.json` gives nine pairs of sector heights. The checker pins the input SHA-256 and checks its dimensions. The weights are positive integers divided by their sum. Each side of each pair has 1,024 sectors on the half-circle, with odd extension to the other half. See Sections 3–4 for the sector numbering and equations in `weight.tex` in the source bundle. `H` is the denominator for the threshold grid. Heights use 4,096 interpolation steps between neighboring thresholds. `K` is the degree before squaring the taper, and `slope` is scaled by $10^{14}$.

1. `forward.py` and `moments.cpp` integrate the spherical harmonics by increasing degree for each order. The filter multipliers are exact. `cosine.py` expands the error in cosines. It encloses the grid values by directed half angles with `angles.py`.
2. `reverse.py` and `orders.cpp` descend in order for each degree using endpoint integration. `square.py` brackets the multipliers. `polynomial.py` generates the grid by two arctangent series and a Taylor polynomial, then evaluates a rounded Legendre recurrence.
3. Each calculation adds a uniform interpolation allowance and the component errors proved in [Spherical sign tests, Appendices A and B](https://github.com/nazeeh111/open-physics/blob/6d49b4f38b2cfb17320d77af5b2d70b618c3fc10/problems/werner-projective/paper/werner.pdf). Orthogonality removes all degrees above 1,024. The odd responses remove even degrees. `verify.py` compares all 4,608 cross coefficients and checks the majority and parity identities and scalar implications with exact fractions.

On the reference input the two totals in units of $10^{-15}$, rounded up, are `1048439712796` and `1048439712785`. Both are below `1048500000000`. Their difference is a consistency check. Each path pays for its own error. A failure raises an exception or exits with nonzero status.

The visibility $0.6920135$ applies on menus with at most seven axes on either side and to the specified sparse subsets of input pairs. Rank and parity statements constrain possible violations. These checks leave unrestricted locality at $173/250$ open.

The nine modified pairs derive from [Marseille Team Maths, version 1.0](https://doi.org/10.5281/zenodo.25087810), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), via the spherical profiles in the earlier paper. The boundary shapes, mesh, weights and approximation objective were changed.
