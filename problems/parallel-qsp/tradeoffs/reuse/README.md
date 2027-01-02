# Regrouping polynomial factors when many roots are distant

[Paper](reuse.pdf) · [LaTeX](reuse.tex) · [arXiv source archive](arxiv/reuse.tar.gz)

Split a polynomial's root occurrences into d packets of q roots. Later, the user may combine any p packets into one factor and use the remaining packets for the other. Each of the two factors can be normalized afresh. The cost K is their product of uniform norms divided by the norm of the original polynomial. Norms use the whole interval [−1, 1].

The effective count Z is the sum of (1 + |z|)⁻² over the roots with multiplicity. For a budget u on Z the paper gives three results.

* For u ≤ p, a two-variable optimization determines the worst log K within an additive O(u). The error is relatively small when u/p tends to zero.
* From p to d the answer is within O(p) of p times the sum of 2 log(u/p) and the log of the smaller of d/u and √(dq/u).
* Above d we prove a leading equivalent as u/p grows and a second term within O(p) on a restricted endpoint class. The unrestricted second term is open. The general large-budget upper bound uses compactness.

Sections 2–4 give a common allocation for the first two ranges. The fast sorting rule works whenever Z ≤ d/169. Sections 5–6 treat the higher budgets. Sections 7–8 solve a three-site family exactly for every p at once and compare three assignments on a degree-384 example.

## Try the factorizer

Use Python 3.10 or newer. The programs use only the standard library. All commands below run from this directory. In an extracted arXiv archive, run the Python commands from `anc`.

```sh
printf '%s\n' '{"d":2,"roots":[[-20,0],[0,21],[-22,0],[0,"23/1"]]}' | python3 -B software/packets.py
python3 -B software/packets.py --example
python3 -B software/benchmark.py
```

The first result is `{"method":"repair","q":2,"packets":[[0,3],[2,1]]}` up to whitespace. Each pair in the input gives the real and imaginary coordinates. Use exact integers or rational strings, including repetitions. Each output integer is a zero-based occurrence index. Thus the first packet represents (x + 20)(x − 23i). Multiplying all packets reproduces the monic input because the indices partition the entire list. Carry a nonunit leading coefficient separately. Numerical root extraction and phase synthesis are outside this implementation.

You can also import `allocate(roots, d, method="auto")` from `software/packets.py`. The rule is selected as follows.

* `sites` recognizes exactly two roots at 1, d(q−2) at −B and 2d−2 at iC, allowing independent conjugations. It checks d ≥ 5, q ≥ 3, B ≥ 2q−1 and C² ≥ B. Theorem 7.1 gives an optimal assignment without numerical search.
* `repair` sorts the rational scores in Section 2 and separates overloaded packets in one more pass. It accepts when H ≤ d/16, giving weight one to |z| ≤ 2 and |z|⁻² to every other occurrence. Since H ≤ 9Z, Z ≤ d/169 is sufficient. The operation count excludes the bit cost of exact rational arithmetic.
* `auto` tries the exact family and then the load test. If neither applies, the program reports that fact. The theoretical fallback in Section 5 is not implemented.
* `ld` explicitly requests the initial sorted rows without exchanges. It is a comparison heuristic for arbitrary input.

Pass `--method sites`, `--method repair` or `--method ld` to force the corresponding rule. The degree-384 example deliberately places both endpoint roots in the same column among zero-slope ties. For p = 1 this makes raw LD much worse than the other rules. With a uniform random ordering of the tied entries the collision probability would be 1/255. The paper reports this dependence and the different behavior for larger p.

## Certified log bounds for a supplied partition

For roots all of modulus greater than two, add the returned packet indices to the root list as follows. The bounds cover the worst selection for each p in the supplied partition.

```sh
printf '%s\n' '{"roots":[[-20,0],[0,21],[-22,0],[0,"23/1"]],"packets":[[0,3],[2,1]]}' | python3 -B software/distant.py --stdin
```

Each output entry gives two rational endpoints for log K, indexed by p. This uses the two subset-sum extremes in Section 2, with a rigorous error at most four times the sum of inverse squared moduli. It does not rely on finding the exact optimal assignment. Run `python3 -B software/distant.py` to check these enclosures against an exactly solvable, degree-128 control.

## Scalar estimates and verification

```sh
python3 -B software/program.py --case 10000 80 12 9/10 --resolution 8
python3 -B software/replay.py
```

The four case arguments are d, q, p and u. The grid ratio is 1 + 1/resolution. The program encloses Φ by rational arithmetic. Its output bounds the optimization in Section 3. The theorem's additional O(u) uncertainty in the underlying extremal log loss has no numerical constant here. Computation can grow quadratically in the number of grid points per marker count.

`replay.py` reruns all computations, matches the recorded outputs and verifies the command-line examples. Use Python without `-O` so the certificate assertions run.

* `benchmark.py` proves interval enclosures for the continuous squared norms by rational bisection and evaluates the actual packets by counting all possible aggregate types. It also enumerates 1,011 packet multisets in five small cases. The log-derivative shortcut uses C² > 4dq, a stronger condition specific to the checks.
* `threshold.py` checks the exact maximum, cost and weight budget for inputs up to degree 2¹⁴⁴ given by multiplicities. It encloses logarithms by a rational power series with a remainder bound.
* `check_grid.py` compares the scalar solver to exhaustive grid enumeration for 100 small parameter combinations.
* `test_repair.py` checks the index partition, loads and all selected subset sizes through their two extreme slope sums. `algebra.py` tests the scalar bound and local estimates with rational inputs.
* `profile.py` recreates `figure-price.tex`. Floating point is used for plotting coordinates only.

The trial counts are sufficient ideal bounded-outcome guarantees for the specified two-thread trace estimator at errors 1/100 and failure probability 1/20. No state was prepared. The numbers are neither empirical sample counts nor lower bounds on an arbitrary quantum algorithm.

## Dependencies and source

The proof uses the sparse-disk and sampled cycle arguments in N. Abdul-Hadi, *The cost of regrouping polynomial factors*, preprint, 2027. The large-budget proof adapts the [effective estimates of the two-factor paper](https://github.com/nazeeh111/open-physics/blob/71a484ad12f164005688b11e9f3ca9b0c0d71405/problems/parallel-qsp/paper/circles.tex). The root weights and rational slope come from [Distant zeros and endpoint clearance](https://github.com/nazeeh111/open-physics/blob/b53ab2c03c421d3f387a01065983f393c4e80ebb/problems/parallel-qsp/tradeoffs/compression/thin.tex). The allocation step starts from the [LD scheduling rule](https://doi.org/10.1007/BF00263740). For the direct quantum protocol see [Martyn et al., Theorem 3.1](https://arxiv.org/abs/2409.19043v2).

Build the manuscript in an extracted archive with three passes of `pdflatex -no-shell-escape -halt-on-error reuse.tex`. The TeX files and native vector figures need no external generation step. In the project directory run `python3 -B build.py --match` to check the deterministic archive, compile it and compare the PDF bytes. Use `--write` only to regenerate the release after changing listed files. The matched build used Python 3.12 and TeX Live 2026. Different distributions and fonts can change the PDF bytes.
