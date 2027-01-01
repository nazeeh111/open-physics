# Reproduce the results

Run from the directory containing this file. With the repository checked out, that directory is `problems/yang-mills-existence-mass-gap/transfer`. The papers, source archives, calculations, evidence and Lean sources are included. The three upstream repositories can be downloaded separately to repeat the external checks.

## Test the boundary comparison

```sh
python3 -IB checks/exchange.py
python3 -IB checks/records.py
```

The [boundary calculation](evidence/tests/exchange.log) recovers the two ways of joining the sheets in flat SU(2) fields, corrects each single error and exhibits a tie. A separate two-element Wilson model gives a shifted spin sum of 8463595021023232 in both period bases. The [spectrum calculation](evidence/tests/records.log) uses 49 conjugation orbits of an $S_3$ field. Discarding two links increases the apparent purity from 0.51520 to 0.78296. A product example checks how weak correlations can conceal a large amount of thermal weight. These are finite controls.

## Check the change of sign

~~~sh
python3 -IB checks/crossed.py
python3 -IB checks/tilt.py
~~~

The [free-box calculation](evidence/tests/crossed.log) assembles the positive link Laplacian from 4,320 edges and 5,400 squares, verifies the integer residual of every solve and repeats the sign calculation after changing the gauge. The [angular check](evidence/tests/tilt.log) computes a first derivative from the signed lattice triples on 48 rays at both centers in seven geometries. It integrates the required polynomials by an exact rule checked on every monomial through degree six. The estimates on the full Wilson measure are in the paper.

## Check the conditional updates and lifts

~~~sh
python3 -IB checks/boxes.py
python3 -IB checks/planes.py
~~~

The [box update](evidence/tests/boxes.log) includes a finite Wilson law, a variational solve, rare components and a Gaussian threshold check. The [finite lift](evidence/tests/planes.log) includes a nonabelian normal subgroup, a projected line kernel, open and wrapped patches and the odd-period seam.

## Additional controls

```sh
python3 -IB checks/angles.py
python3 -IB checks/collars.py
python3 -IB checks/cuts.py
python3 -IB checks/complex.py
python3 -IB checks/cooling.py
python3 -IB checks/pinning.py
python3 -IB checks/lifts.py
python3 -IB checks/words.py
python3 -IB checks/components.py
```

Use Python 3.11 or later. The first script checks the Gaussian extremizers by exact rational Gram–Schmidt calculations, exercises a set of finite laws, and compares both spatial orders numerically. The second uses integer weights to bound a noisy prediction on a time circle. It should report a **negative** determinant near −0.058594 for the coarse two-by-two reflection matrix. This deliberate failure illustrates the need for two different cuts. The third script reuses the integrated four-dimensional order-two transfer and tests a non-symmetric mark in both directions. It also includes a separate SU(2) quadrature example. The [original Wilson check](checks/probes.py) is separate.

The fourth and fifth scripts check the complex-time obstruction and the volume exponent calculation. The [binomial example](evidence/tests/complex.log) has a gap of one but strong growth with the imaginary time range. The [thermal example](evidence/tests/cooling.log) verifies the sign on an order-two Wilson transfer by integer powers, and separately compares free oscillators with the analytic asymptotic.

The [observation check](evidence/tests/pinning.log) tests rooted transports on a four-dimensional grid using a quaternion subgroup of SU(2), compares two normalizations on a finite Wilson model and tests cancellation by exchanging parts of two samples. A rare-event test has total variation less than four billionths before reweighting and greater than 0.9998 afterward.

The last three scripts check [central lifts and time differences](evidence/tests/lifts.log), [predictions and update paths](evidence/tests/words.log) and [component transport and spectral conventions](evidence/tests/components.log). Expect 7,776 face comparisons for lifts from SO(3), a failure for the product of unconditioned path costs and 3,025 failures if the component action is omitted. These are controls for individual steps. The last line of the component log uses the external source files in the extended run.

## Run the calculation suite

```sh
python3 -IB checks/run.py
```

The local suite uses only the standard library. Individual tests distinguish exact arithmetic, enclosures, floating-point examples and source checks in the code and [logs](evidence/tests/). The default command skips the external source audit and the options that read additional repositories. To reproduce the extended checks, first follow the [source preparation instructions](sources/README.md), then run

```sh
python3 -IB checks/run.py --sources tmp --prior ../paper --out tmp/replayed
```

The `--prior` argument locates the earlier Yang–Mills papers in the parent Open Physics folder. If using the standalone archive, obtain those files from [the recorded earlier edition](https://github.com/nazeeh111/open-physics/tree/bf9f7bda9ffec41cc05c11bff28391167005a7ab/problems/yang-mills-existence-mass-gap/paper). The [test records](evidence/tests/results.json) include the extended run and the two boundary and spectrum scripts, verified separately with the same interpreter. This file records the Python version and SHA-256 digests. Some diagnostic formatting and floating-point output can vary by platform. A successful run tests the listed cases. It cannot rule out an unobserved low-energy sector.

## Check the Lean development

Read [the proof boundaries](formal/README.md) first. In `formal/`, use the pinned Lean 4.19.0 toolchain and the supplied Lake manifest. With Git, elan and Python installed, prepare the dependency cache and run

```sh
cd formal
lake exe cache get
lake env python3 -IB verify.py > replay.json
```

The [replay script](formal/verify.py) checks the complete module list. The [combined record](evidence/lean.json) covers **28 modules and 161 theorem reports**. A fresh joint replay covered 26 modules and 146 reports, including the fixed-level and ordered-strip conclusions. It rejected the deliberate sign change in the first coefficient. The [two further module runs](evidence/observations.log) checked Records and Exchange separately. They import only Mathlib. All source digests, pins, theorem names and reported axioms were checked together. A repeat of the entire set was stopped under heavy machine load during the first module. The command above reruns all 28.

The [earlier separate records](evidence/ordered.json) for the three ordered-strip modules agree with the combined record.

The verifier rebuilds the local modules into a fresh directory and checks the proof dependency reports. The false sign replacement in the raw matrix must fail. The [record](evidence/lean.json) gives the versions, source hashes and theorem reports. No upstream Yang–Mills development is imported into these modules. For proof checking the much larger external packages see [their separate instructions](sources/README.md).

## Rebuild and inspect the preprints

All manuscripts use the AMS article class, Latin Modern fonts and standard LaTeX packages. The [archives](output/arxiv/) each contain one TeX file with its own bibliography. Extract one archive in an empty directory and run pdfLaTeX until the references settle. The following commands rebuild all papers and run the visual checks from this directory. The checker additionally needs Python packages `pypdf`, `pypdfium2` and `Pillow`.

```sh
mkdir -p tmp
sh paper/build.sh
python3 -IB paper/check.py --proofs tmp/contact
python3 -IB paper/collect.py
```

Use `sh paper/build.sh angles` for a single manuscript. The builder creates a source archive and recompiles its contents with shell escape disabled. It checks for a stable PDF and references in consecutive passes. The checker verifies source bytes, ZIP membership, PDF metadata, links, monochrome rasterization, page boundaries and unresolved references. Inspect the contact sheets for typography. [Build records](evidence/papers/) specify the engine used. Other TeX distributions may produce different bytes. Compatibility with an arXiv server is untested.

## Check the distribution

Run `python3 -IB verify_release.py` in an unchanged release tree to verify the manifest and cross-check the records. Regenerating artifacts under a different toolchain can change their hashes. Keep the original edition for comparison.
