# Certifying polynomial factorization costs with one count inequality

Nazeeh Abdul-Hadi · January 2027

**How much can you prove by asking just one question about a split?** Put a chosen set of roots in a group. Ask whether the first factor has at most a specified number of roots from that group. Each possible answer fixes two points where we test the factors. A lower bound from these tests must hold for every allocation.

Write $K_*$ for the smallest product of the factor norms divided by the norm of the original polynomial on $[-1,1]$. Write $\Lambda$ for the best lower bound from one question. Both are amplitude ratios. Always $1\le\Lambda\le K_*$.

![Two certified covers, one ruling out any strict bound and the other proving a strict improvement](software/fast/squares.svg)

On the left, no choice of the group, threshold and probes improves on 1, even though every allocation costs more than 1.015. On the right the best proof gives about 1.411 and the best allocation costs about 1.506. Each rectangle represents a range of probe pairs, including points between sampled values. [Read how the check works](software/fast/bounds.md).

## Main results

- **Balanced degrees.** When the factor degrees are equal or consecutive, one sort suffices at fixed probes. A pair and its reverse suffice even at odd degree. Testing a polynomial number of algebraic candidates gives an exact algorithm on rational labelled input.
- **Three real sites.** A single quota can lose a factor of order the square root of the degree. On this family the paper determines exactly how many leaves and how many successive questions a strict proof needs. These limits apply to the specified questions and probes.
- **Any prescribed degrees.** Let the smaller degree be $m$ and total degree $n$. The exact search costs $2^{\min(m-1,\lceil n/m\rceil-1)}$ times a polynomial. The problem is polynomial for real roots and, more generally, when all lifted sites $(a,a^2+h)$ lie on the boundary of their convex hull. Here $a$ is the real part and $h$ the squared imaginary part.
- **Two fixed heights.** A common height gives polynomial time. Allowing just the imaginary parts $1/10$ and $3/10$ already makes deciding $\Lambda>1$ NP-complete, even for distinct real parts. Under the exponential time hypothesis the worst exponent has order $\sqrt n$. The raw squared price has a fully polynomial approximation scheme.
- **Near the endpoint strip.** If $|a|\le1/\sqrt2+\delta$ throughout, the exponent can also be bounded by $O(1+n\delta)$. Polynomial time extends through $\delta=O(\log(2n)/n)$. Subject to the exponential time hypothesis, every polynomial-time computable rational enlargement with $n\delta/\log(2n)$ tending to infinity permits hard cases.

The complexity results refer to optimizing one classical lower certificate. They give no lower bound on the time to find a factorization, the number of measurements, or general quantum computation. The input length in the complexity results counts all occurrences. Small files can describe very large labelled instances.

## Try a five-site problem

In the source archive, work in the `anc` directory. In the repository, start next to this README. The programs use Python 3.12 and its standard library.

```sh
cd software/algebra
python3 -BSO quota_exact.py switch-case.json --check records/switch-case.json
python3 -BSO ../fast/rect_check.py switch-case.json switch-case.proof.json --complete
```

The ordered pair giving the strongest first-class guarantee lies on a curve where the two cheapest rows switch. The answer is between 1.0576854432787563 and 1.0576854432787565. Independent bounds on $K_*$ place it between 1.3118125867581102 and 1.3118125867581103.

## Recheck the tables and figures

From the directory containing this README, run the following commands. They perform exact comparisons and require damaged records to fail.

```sh
cd software
python3 -BSO equilibrium.py
python3 -BSO prefix.py
python3 -BSO picture.py
python3 -BSO section.py
cd fast
python3 -BSO rect_study.py
python3 -BSO rect_audit.py
python3 -BSO rect_tests.py
python3 -BSO rect_geometry.py
cd ../algebra
python3 -BSO tests.py
python3 -BSO study.py
cd ../coding
python3 -BSO part_tests.py --generate
python3 -BSO part_check.py cases/yes.json cases/yes.record.json --subset cases/subset.json
python3 -BSO part_check.py cases/no.json cases/no.record.json
```

| Component | Evidence and scope |
|---|---|
| [Rectangle search](software/fast/README.md) | Resumable continuous covers, independent labelled tests and allocation minima |
| [Algebraic search](software/algebra/README.md) | Rational enclosures of values and candidate locations, comparison on eleven balanced inputs |
| [Finite controls](software/prefix.py) | Fixed classes with zeros, the grid, threshold enumeration and rounded sums. These test components of the arbitrary-degree algorithm |
| [Two-height check](software/equilibrium.py) | Rational enclosures for the three equal peaks, their slopes and the calibration direction |
| [Partition instances](software/coding/README.md) | Two examples with 20,480,064 occurrences and 66 sites, including the probe prices in the positive case |
| [Quota proofs](lean/README.md) | Lean 4 comparison, odd-degree power bound and optimal prefix row given the order, including vanishing evaluations |
| [Tree proofs](treelean/README.md) | Lean 4 lower and upper bounds on adaptive questions, including all multiplicities |

An enclosure touching 1 can leave strict improvement undecided. The finite tests of the unequal-degree algorithms do not implement the full exact optimization or decide hardness. The Lean coverage is also partial. The two Lean directories have separate build and replay instructions.

## Typeset the paper

Use pdfLaTeX with AMS packages, Latin Modern, geometry, microtype, booktabs, TikZ and hyperref. Run `pdflatex -no-shell-escape -halt-on-error quota.tex` three times in the top directory of the extracted source. No program or external artwork is needed for the PDF. In the repository `python3 -BSO build.py` checks the archive against the manifest and typesets a fresh copy. Add `--match` to require identical PDF bytes with the same toolchain. Use `--write` to build the release twice before writing the PDF and archive.
