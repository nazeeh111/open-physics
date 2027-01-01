# Reproduce the results

Run from the directory containing this file. With the repository checked out, that directory is `problems/yang-mills-existence-mass-gap/transfer`. The papers, source archives, calculations, evidence and Lean sources are included. The three upstream repositories can be downloaded separately to repeat the external checks.

## Start with the counterexample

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

The `--prior` argument locates the earlier Yang–Mills papers in the parent Open Physics folder. If using the standalone archive, obtain those files from [the recorded earlier edition](https://github.com/nazeeh111/open-physics/tree/bf9f7bda9ffec41cc05c11bff28391167005a7ab/problems/yang-mills-existence-mass-gap/paper). The [extended run](evidence/tests/results.json) records the Python version and SHA-256 digests. Some diagnostic formatting and floating-point output can vary by platform. A successful run tests the listed cases. It cannot rule out an unobserved low-energy sector.

## Check the Lean development

Read [the proof boundaries](formal/README.md) first. In `formal/`, use the pinned Lean 4.19.0 toolchain and the supplied Lake manifest. With Git, elan and Python installed, prepare the dependency cache and run

```sh
cd formal
lake exe cache get
lake env python3 -IB verify.py > replay.json
```

The joint replay covered all **23 modules and 127 theorem reports**, including the fixed-level and ordered-strip conclusions. The verifier rejected a deliberate change of sign in the first coefficient of the matrix test. The [earlier separate records](evidence/ordered.json) for the three ordered-strip modules agree with the joint run.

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
