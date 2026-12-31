# Sharp two-factor powers for polynomials with nonreal root clusters

The [article](cones.pdf) asks how to split the roots of a complex polynomial between two factors whose degrees differ by at most one. Write K₂ for the least product of their maximum moduli on [−1,1], divided by the original maximum modulus. A value above one measures the cost of taking the two maxima separately.

## Results

Let n ≥ 2 be the degree. Choose s ≥ 1 centers in the interval at mutual distances at least 4D, with 0 < D ≤ 1/8 and 0 < κ ≤ 1. Every root z must satisfy

    dist(z,[−1,1]) ≥ κ min(D, dist(z,centers)).

One disk may contain a linear number of distinct roots on as many scales as desired, including many heights above one real coordinate. The centers and roots may all move with n. Far roots are unrestricted.

* **Many centers.** Set T = log n and U₀ = log(100 + T + s + 1/(κD)). When log(1/(κD)) = o(T), Theorem 1.1 gives log K₂ ≤ T/2 + O((U₀ T³)^(1/4)). The error is o(T).
* **Few odd populations.** Choose 0 < η ≤ κD. Count the open disks of radius D with odd population in which every root lies closer than η to the interval. If that count is h, Theorem 1.2 gives log K₂ ≤ T/2 + O(log log(3n) + log(2/η) + h log(2/(κD))). For fixed geometry the upper bound is √n times a power of log(3n).
* **Sharp power.** Section 5 constructs all-nonreal inputs with K₂/√n tending to one. One family has n−1 different heights above one projection. The other needs only one center. These examples settle the power of n for the classes above. The optimal leading constant and unrestricted complex inputs remain outside the conclusions.

Both estimates allow a weaker test for proximity that takes the original polynomial into account. Section 1.2 gives the precise circular mean and downward distance conditions. Sections 2–4 use a walk in log radius and comparisons across empty annuli. Sections 6–10 use interpolation and Green's identity to coordinate many odd disks. Section 11 explains the finite checks and examples where projection loses information or continuation needs a reflected average.

In a direct two-factor normalization of a squared amplitude, the loss for the squared response is K₂². The paper makes no assertion about the cost of general quantum algorithms.

## Reproduce the checks

Run these commands in the directory containing this README. They use Python 3.10 or later and its standard library.

    python3 -BSOu software/radial.py
    python3 -BSOu software/interpolation.py
    python3 -BSOu software/probes.py

The default runs verify data without overwriting files. The first checks 46,656 finite walks, a long walk and 27,612 evaluations of the signed log formula on clipped lists. It certifies 14 whole-interval optima through degree 1,025 by integer comparisons and the attenuation inequality in Section 5. The second tests complex Cauchy interpolation, fully occupied buffers and 480 identities for moments of zeros and poles. The last checks the two geometric examples and the downward distance inequalities. These are finite tests. The asymptotic conclusions rely on the mathematical proofs.

[calibration.csv](cases/calibration.csv) records the degree, an integer k specifying a = k/2⁴⁰, and a half-open interval enclosing K₂/√n. In the definition of the rational heights, the binary length of n is 1 + floor(log₂ n). To regenerate that table and both curves in profile.tex, use

    python3 -BSOu software/radial.py --write

The plot uses 257 samples per curve at degree 32. The certificate uses comparisons on the whole interval.

## Build the article

The PDF and [source archive](arxiv/cones.tar.gz) links refer to the project checkout. The archive contains the TeX files at its root. The checks, data and this README are in anc/ there. From the TeX directory, run the following three times with a recent TeX distribution including the AMS packages, Latin Modern, TikZ, microtype, geometry, booktabs, mathtools and hyperref.

    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error cones.tex

The precomputed plots are TeX sources. No external graphics or script execution are needed to compile. From the project checkout, build.py also supports

    python3 -BSOu build.py
    python3 -BSOu build.py --match
    python3 -BSOu build.py --write

The first command checks archive members against members.txt and rebuilds in a clean directory. The second additionally compares PDF bytes, which depend on TeX and font versions. The last replaces the PDF and archive after the bundled and TeX-only builds agree. The build script and the PDF themselves are outside the TeX archive.
