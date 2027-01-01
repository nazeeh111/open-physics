# Reproduce the calculations

Use a **fresh checkout** and work in `problems/kochen-specker`. The command-line entry point is [reproduce.py](reproduce.py). It accepts one or more named checks and stops on the first failure. Keep Python and C++ assertions enabled. An interrupted run, a surviving candidate, a zero-byte file or a saved log never counts as an exclusion.

## A short offline check

~~~sh
python3 -B reproduce.py
python3 -B reproduce.py freedom starts quartic octic quadratic tenth
python3 -B reproduce.py --help
~~~

These use the Python standard library only. The default verifies the 31-ray proof and all deletions, recomputes the choices in the illustrated guide, and checks examples and some numerical bounds. It also runs [negative tests](tools/regression.py). A separate exact-cover search ignores every supplied branch and deletion choice. The negative tests change coordinates, remove a branch, omit or duplicate a partition, alter a path proof and damage proof steps in memory. See [the results](CHECKS.md#check-regression). The default is a sampler. It does not run the long lower-bound proof.

## Requirements for longer runs

* Use Python 3.10 or later in ordinary mode, without `-O` or `PYTHONOPTIMIZE`. The driver invokes the same interpreter for its children. It expects standard modules including `lzma`.
* Use a 64-bit little-endian machine, a C++17 compiler with 128-bit integer support, and zlib development files. Set `CXX` to the compiler executable if needed. Some checks use the undefined-behaviour sanitizer. The inventory-bound readers use CommonCrypto on macOS and the OpenSSL development library on Linux. The script adds the appropriate link flags. Do not compile with `-DNDEBUG`.
* Only the `lower` stage needs a SAT solver to **generate** missing SAT proofs. The [Python checker](tools/sparse.py) verifies them without one. The development run used [CaDiCaL 2.1.3](https://github.com/arminbiere/cadical/releases/tag/rel-2.1.3). Build that release with its own `./configure` and `make` commands, then set `CADICAL` to the absolute path of its source directory, containing `src/cadical.hpp` and `build/libcadical.a`. No solver is needed for the supplied compressed SAT proofs at the finite coordinate bounds.
* The full searches are substantial. The connected binary lists alone take about 2.3 GB. Several more gigabytes are needed for traces, temporary files and trial proofs. Use a separate working copy with ample free space for each concurrent run. The long graph stages can take hours or days. The full order-28 counts require billions of records. The short checks can run separately.

The repository includes the small certificates, the finite SAT proofs and the geometric leaves of the large searches. It omits the large reproducible intermediate streams, local execution records, compiled programs and external input archives. The `scratch` directory holds local build products. The driver also creates missing generated trees under `cert` and writes local execution records under `results/checked`. Use one driver per working copy. An existing trace can save generation time, but the verifier still reads it. When a local file is incompatible with its expected identity, use a fresh working copy or inspect the discrepancy before retrying.

## Which stages go together?

The short names below are arguments to `python3 -B reproduce.py`. A stage may use earlier *mathematical results* without automatically rerunning their proofs. For example the completion reader uses the ten-basis argument. Use this table to select the dependencies.

| Stage | What is tested | External input group |
|---|---|---|
|`quick`|The default offline check|None|
|`area`|Two calculations for the three spherical estimates in [TEN](TEN.md)|None|
|`angles`|Four remaining bases, the forced-step and split bounds|None|
|`planes`|The [four-base plane case](POLE.md) and sharp 31-ray witness|None|
|`hosts`|The 133 labels, classification at equality and integer coordinates through height three|None|
|`height4`|[Height four](HEIGHT4.md), including all six equality cases|None|
|`rectangular`|[Independent axis lengths](RECTANGULAR.md), all 533 diagonal metrics|None|
|`tilted`|[Arbitrary invertible images](TILTED.md), two enumerations and all 116 terminal checks|None|
|`outside`|The [height-two box](OUTSIDE.md) with up to [seven arbitrary real exceptions](OUTSIDE7.md)|None|
|`mirrors`|[Nine planes](MIRRORS.md), including the two projection-path computations|None|
|`zero`|All cases through 19 for forbidding a mark and classification at 20|None|
|`seven`|The seven-required-bases obstruction search, used in the older proofs|None|
|`nine`|The [eight-context angular tables and sign search](NINE.md)|`arcs`|
|`fixed`|Lower bound 23 for forcing a mark|None|
|`ties`|The two linked pairs through 20 rays|`ties`|
|`private`|Exclusion of exactly five bases outside a private ray's plane|None|
|`profiles`|[Angular inequalities](FAN.md) and the two eleven-basis counts|None|
|`freedom starts`|Bounds on numbers of scalar choices|None|
|`quadratic`|Quadratic coordinates on 102 charts, plus the degree and angle estimates|None|
|`quartic octic tenth`|Exact fixtures and arithmetic in the quartic, octic and ten-percent arguments|None|
|`census`|Connected lists through 26 and the labelled mass identities|None|
|`core`|No family without a private ray through 26, plus an example at 27|None|
|`lower`|Generation and fresh replay of [the exclusion through 25](LOWER.md)|None, requires CaDiCaL for generation|
|`budget26`|All 21 surviving eleven-basis starts at order 26|None|
|`isolated`|Order 26 with twelve bases and at least three isolated bases|None|
|`pentagons`|Two five-cycles and two isolated bases, all 17 cases|None|
|`stars`|[At most one threefold ray](STARS.md) with twelve bases on 26 rays|None in this stage, `arcs` for its `nine` prerequisite|
|`dense`|Order 26 with at least thirteen bases|None|
|`audit_small`|Public forced-mark and cap examples|`small caps`|
|`audit_angles`|The 26-ray forced zero, five-cycle proofs and angle examples|`angles rings geometry`|
|`audit`|Public archives, catalogue, ledger and the first full order-28 refutation|`catalogue history geometry order28 symmetry ledger`|
|`audit_products`|Regenerate and check the second order-28 refutation|`order28`|
|`full_counts`|Unfiltered counts through 28 and both preliminary filters|`catalogue`|

### Unrestricted exclusion through 25

~~~sh
python3 -B reproduce.py area planes
python3 -B reproduce.py census
python3 -B reproduce.py lower
~~~

Read [the coverage proof](LOWER.md), [the plane extension](EQUATOR.md), [the completion rules](COVER.md) and [the SAT argument](CUBES.md) alongside the runs. The program checks the binary lists against [their SHA-256 values](cert/basis26.sha256). The mass equalities establish that the connected lists cover the possible extensions. The trace checker reconstructs the roots from these lists. At order 25 with eleven bases, a bounded first pass hands 147 roots to the SAT proof generator. If a trial returns an unresolved geometric obligation the run must stop unless it has an independently verified exclusion.

The combined check calls `tools/lower.py` in fresh mode. The occasional `--receipts` commands in detailed notes describe a review of an earlier execution on the original machine. Receipts bind a prior run to inputs and reader identities. They cannot replace a first run in a new checkout. Do not use `tools/replay.py` alone as the full lower-bound check.

### Further order-26 exclusions

After the preceding result, use

~~~sh
python3 -B reproduce.py angles zero seven private profiles
python3 -B reproduce.py budget26
python3 -B reproduce.py isolated pentagons
python3 -B reproduce.py dense
~~~

The [eleven-basis calculation](BUDGET26.md) deliberately uses the older seven-base proof so that it can be run without external data. The stronger nine-base result is checked separately. The [isolated-basis calculation](ISOLATED.md) checks all deferrals and only expands those with at least three isolated bases. The [larger basis counts](DENSE.md) use the ordinary proof language and separate geometric certificates.

The dense stage checks 262 parts. By default it frees each newly generated trace after successful verification. It keeps any pre-existing traces. To retain new traces too, use `KS_KEEP_DENSE=1 python3 -B reproduce.py dense`. The compressed dense traces together take about 6.68 GB. Replaying a part replaces its local logs and receipts, so keep prior run records separately if needed. For the partition counts alone use `python3 -B tools/dense.py --counts-only`. That quick check does not replay any exclusions.

The [pentagon proof](PENTAGONS.md) constructs its cases directly. For the [threefold-ray result](STARS.md), complete the isolated stage, obtain the `arcs` inputs as described below, then run `python3 -B reproduce.py nine stars`. The stars stage checks the original directory and generates the 251 selected trees. It checks each stream against its uncompressed digest and independently replays every step.

### Coordinate and local bounds

~~~sh
python3 -B reproduce.py area height4 rectangular tilted
python3 -B tools/metric.py
python3 -B reproduce.py hosts tenth
python3 -B reproduce.py mirrors
python3 -B reproduce.py outside
python3 -B reproduce.py angles zero seven fixed
python3 -B reproduce.py core
~~~

The first line covers the entire [tilted-grid theorem](TILTED.md). It streams five compressed proof files directly into the two readers, keeping the 2,071,605 candidate matrices out of the working directory. The [metric test](METRIC.md) separately reconstructs the matrices from five pairs at a time. See the [reference counts](CHECKS.md#check-grids).

The [ten-percent theorem](TENTH.md) uses the [finite graph](FIVE.md) and [its equality case](EQUALITY.md). The quartic proof is analytic. Its program checks the polynomial identities and local examples. The coordinate-count proof uses the angular result, so include `area profiles` if starting there.

For the [modulo-three theorem](MOD3.md), check the `core` prerequisite, read the argument and run `python3 -B tools/mod3.py` for the examples.

For the separate [tetrahedral classification](TETRAHEDRAL.md) use the two standalone commands and compile line in [its replay section](TETRAHEDRAL.md#replay). They have no data prerequisites.

## Obtain only the public inputs needed

The [manifest](tools/inputs.json) records a group, public repository, full revision, path, SHA-256 digest and byte size for each file. The [loader](tools/inputs.py) does not execute fetched source files. It checks the length and digest before installing a missing file and verifies existing files without overwriting them. Run without `--fetch` to check local copies only. None of the preceding offline stages needs this step.

~~~sh
python3 -B tools/inputs.py --fetch arcs
python3 -B reproduce.py nine
python3 -B tools/inputs.py --fetch ties small caps angles rings geometry
python3 -B reproduce.py ties audit_small audit_angles
python3 -B tools/inputs.py --fetch catalogue history order28 symmetry ledger geometry
python3 -B reproduce.py audit
~~~

For all groups at once use `python3 -B tools/inputs.py --fetch all`. The archives remain local. A report of *missing inputs* indicates that the program has not run the corresponding test. It is unrelated to the mathematical truth of the exclusion.

## Long comparisons

~~~sh
python3 -B reproduce.py audit_products
KS_WORKERS=2 python3 -B reproduce.py full_counts
~~~

These routes assume the indicated public input groups above. The product route builds the second compressed order-28 file locally. The count route partitions the computations and checks every part before combining. Each folder binds the executable used to create the partial logs. Restart with the same build, or use a new copy if the executable changes. The [complete comparison](ORDER28.md) concerns the counts entering the public search. A matching count cannot certify the intermediate decisions of that search.
