# Balanced polynomial factors at finitely many complex sites

The [paper](finite.pdf) studies how to split the roots of a polynomial among factors of nearly equal degree, minimizing the product of the separate uniform norms on a real interval. The [arXiv source archive](arxiv/finite.tar.gz) contains the full proof, native TikZ figures, checks and expected outputs.

## Results

Let k be the number of factors, q the floor of the degree divided by k, and r a fixed bound on the number of distinct root locations. The locations may move, coalesce or escape to infinity. Multiplicities are arbitrary. A root and its conjugate have the same modulus contribution on a real interval. The estimates also permit prescribed loads within any fixed distance of the mean.

* At every fixed r ≥ 3 the leading upper coefficient of the log cost per factor, measured in units of log q, is (r−2)/(3r−5) as k and q grow. The bound is 3/10 at five sites and 4/13 at six. It is strictly below 1/3, with a gap that decreases to zero. The unrestricted sharp coefficient remains open.
* At three sites, let d be the minimum permitted distance from any root to either endpoint on [−1,1]. Theorem 1.2 determines the worst log cost within O(k) by an explicit finite maximum. At d = q⁻¹ᐟ² the power of q is ⌊4k²/7⌋/(4k). The joint coefficient is 1/7 there, 1/8 at fixed positive clearance and 1/4 without a clearance restriction.
* The effective estimates replace the degree scale by 1 + Z/k, where Z sums (1 + |z|)⁻² over root occurrences after mapping the interval to [−1,1]. Theorem 2.1 also uses the loss from taking all linear factors separately.
* At three sites, Section 7 supplies at most three assignments based only on the multiplicities and prescribed degrees. The best of them satisfies the uniform upper bound. They can miss the optimum of an individual input. Section 10 gives an exact example at clearance one with optimal cost 1 and best listed cost 7/6.

The [earlier four-site theorem](https://github.com/nazeeh111/open-physics/blob/652453e41c8185db5d124d30a5ad2fca00b7b221/problems/parallel-qsp/tradeoffs/clusters/clusters.pdf) already gives the sharp degree power through four moving locations. At three sites this paper determines how the power depends on clearance. The [exterior-sector construction](https://github.com/nazeeh111/open-physics/blob/652453e41c8185db5d124d30a5ad2fca00b7b221/problems/parallel-qsp/tradeoffs/exterior/sharp.tex) gives an earlier two-site lower example for all balanced degree residues. The [six-norm certificate](https://github.com/nazeeh111/open-physics/blob/652453e41c8185db5d124d30a5ad2fca00b7b221/problems/parallel-qsp/tradeoffs/triangles/triangles.pdf) addresses exact optimization at three sites and equal loads.

The appendices give the interpolation and scale estimates used for larger supports, following the [finite-support argument](https://github.com/nazeeh111/open-physics/blob/652453e41c8185db5d124d30a5ad2fca00b7b221/problems/parallel-qsp/tradeoffs/paper/sparse.tex). The [unrestricted one-third bound](https://github.com/nazeeh111/open-physics/blob/652453e41c8185db5d124d30a5ad2fca00b7b221/problems/parallel-qsp/tradeoffs/frontier/frontier.pdf) uses a separate method for lists with arbitrarily many sites.

The application to direct parallel quantum signal processing gives a sufficient range-based trial count. The lower examples concern the norms of polynomial factors. They imply no general query or measurement lower bound.

## Run the checks

Use Python 3.11 or later with its standard library. Run the following from this directory, or from anc in the unpacked source archive.

```sh
for test in assign certificate checks clearance
do
    python3 -BSO "software/$test.py" | diff -u "software/$test.txt" - || exit 1
done
```

| Program | Purpose |
| --- | --- |
| assign.py | Gives the short assignment list from the site multiplicities and prescribed loads. Checks exact margins on large multiplicities, locates the two certified assignments and verifies the clearance-one example. |
| certificate.py | Encloses the log costs for two three-factor examples of degrees 30,000 and 300 million with exact rational roots. Uses 12 column norms for each example, including all the values in Figure 3. |
| checks.py | Checks cyclic prefix bounds, continuous and integer adjustments, degree residues, and 1,679 count matrices on four inputs with sites 0, 1 and 2i on [0,1]. The ordered loads are fixed for each input and copies at a site are interchangeable. |
| clearance.py | Checks the closed finite formula against every subset through width 14, the nearest-even and nearest-odd formula, the exact half-clearance power, the endpoint transfer inequalities and the first two figures. |

To use the short list, import `candidates` from `software.assign`. Its first argument is a sequence of positive multiplicities at one to three sites. Its second argument gives the loads of all factors. The optional integer b0 defaults to one. The most frequent site completes the loads. Ties use the input order. At mean load at most 3(b0+4), the function returns just one feasible allocation as allowed in Section 7. The small-load fallback need not satisfy the discrepancy bounds used at larger loads. The return value contains at most three distinct matrices. Rows are sites in the input order and columns are factors. The routine expands neither the list of root copies nor the polynomial coefficients. These are count matrices, and comparing their actual norms still requires the site positions.

The proofs apply to all inputs in their stated classes. Finite checks supplement the proofs. No machine formalization or efficient general optimizer is claimed.

## Rebuild the release

The release uses pdfTeX 1.40.29 with TeX Live 2026, the AMS class, Latin Modern, mathtools, microtype, geometry, booktabs, TikZ and hyperref. The figures require no external files, network access or shell escape.

```sh
python3 -BSO build.py --match
```

This validates the member list, reads back the archive, checks every source byte, compiles three times in a clean temporary directory and compares the PDF with the released bytes. Exact agreement can depend on TeX, fonts and compression versions. The script rejects missing or unused TeX sources, warning diagnostics and bad boxes. To regenerate the release, run python3 -BSO build.py --write. This also requires an independent build from just the TeX files to produce the same PDF before writing either output.

For a standalone build unpack the archive and run pdflatex -no-shell-escape -halt-on-error finite.tex three times at its root. The source-archive helper and the completed release files stay outside the archive.
