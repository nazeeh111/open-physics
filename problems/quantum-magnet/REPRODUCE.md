# Reproduce the quantum magnet study

All paths are relative to this folder. Use the [single download](https://raw.githubusercontent.com/nazeeh111/open-physics/main/problems/quantum-magnet/quantum-magnet.zip) or the `problems/quantum-magnet` directory of Open Physics. Extract the archive before running anything. The PDF manuscripts and the ten [offline figures](demo/index.html) need no installation.

## One independent calculation

With Python 3.10 or later, run

```sh
python3 -B tests/verify.py
```

This takes no network access or third-party Python packages. The [checker](tests/verify.py) computes the 16 Bell overlaps from scratch by summing a Poisson mixture of stochastic steps. It uses 16 classical configurations for the ring and 32 Pauli error classes for the tetrahedron. It tests 32 dephasing distributions by exact rational arithmetic. It then checks stored diagnostics, numerical output hashes, PDF and ZIP identities, source cross-references, the embedded figure data and local links. The full download contains its own inventory. In the repository the checker also compares the contents of the one-click download to the files beside it.

The shaded point of the first graph should give

```text
beta J = 16, t = 40. Ring 0.499995527, tetrahedron 0.992585939.
```

For the numerical cross-check alone, append `--science-only`. Neither command rebuilds all experiments. The checker does not establish any infinite-size claim.

## Recompute the first 26 studies

The reference run used CPython 3.12.16, NumPy 2.5.5 and SciPy 1.18.1 on Apple silicon. See [the machine record](runs/replay.json). On a fresh machine use a recent Python with wheels for those libraries, a POSIX shell and a C++17 compiler. The dependency ranges allow other builds. Versions can affect floating-point rounding, library random distributions and trajectories.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
./run -c 'from tetra import Fe; print(Fe(16, 40))'
./run tests/replay.py
```

The launcher selects `QM_PYTHON` if set, then the local environment, then `python3`. It sets a single thread for numerical libraries. Set `CXX` to a compiler path if necessary. The scripts compile the two kernels locally. If a ZIP utility drops file permissions, use `chmod +x run formal/check`.

[The replay driver](tests/replay.py) creates a fresh trial directory under `work/replay/` and copies the models and launcher there. It calculates fresh outputs in the trial directory, matches every key, all discrete values and list lengths, and uses absolute and relative tolerances of $2\times 10^{-9}$ for floating-point values. A complete run writes a fresh `runs/replay.json` receipt. To preserve the distributed hashes while experimenting, work in a second extraction. Running a model directly writes its corresponding file in `runs/`. The numerical replay uses local inputs and does not install dependencies or download data.

| Command | Effect |
| --- | --- |
| `./run tests/replay.py --stage thermal` | Run the initial thermal calculation alone. |
| `./run tests/replay.py --resume --stage design` | Check the prior output and dependencies, then run the finite search. A later named stage includes earlier stages. |
| `./run tests/replay.py --resume` | Continue from the last verified inputs. The cache includes all model sources, the driver, the launcher and prior-output digests. |
| `./run tests/replay.py --bitwise` | Recompute all stages and require byte equality. Intended for the same toolchain. |

The [replay regression](tests/replay_guard.py) uses the real driver with a tiny substitute stage. Run `./run tests/replay_guard.py` to test empty successes, changed inputs, late failures and cache corruption.

The two longest stochastic studies process hundreds of millions of events. The [trajectory kernel](src/trajectories.cpp) checks its cached syndromes and rates against direct recomputation on selected paths. The [field kernel](src/reversal.cpp) can discard disconnected sets of clock events. This lets it calculate a marginal of the interacting three-dimensional model without allocating the full spin array. The small unpruned comparisons are included. A different compiler or platform can change the stochastic stream. A failed comparison needs investigation even when that is the likely reason.

## Which program produced which evidence?

A stage called `name` has source `src/name.py` and output `runs/name.json`, except `proof_checks` writes [identities.json](runs/identities.json). The order below groups by question. The driver defines the execution order.

| Study | Programs | Purpose |
| --- | --- | --- |
| Screening | `proof_checks`, `haah`, `relocation` | Finite module and path identities, cubic code and irregular checks |
| Thermal generators | `unresolved`, `bulk`, `reference`, `windows` | Combined frequencies, weak perturbations, arbitrary reference normalization and frequency windows |
| Thermal domains | `tapes`, `selector`, `pins`, `reversal` | Ordered planes, dyadic rules, integer count and the response to an applied field |
| Thermal qubit | `polymer` | History decomposition, positive expansion, sampler, coherent initialization and filtered baths |
| Two-copy criterion | `criterion`, `powers`, `transfer` | Erasure, time and accuracy, coherent rotation and transfer between bath models |
| Equilibrium | `basis` | Free energy and the reduction to a lower-dimensional set |
| Finite search | `thermal`, `design`, `trajectories` | Fixed pilot, exhaustive small CSS flags and held-out trajectories |
| Four-spin study | `compact`, `quantum`, `tetra`, `exchange`, `imperfections`, `exact`, `four_signs` | Full Pauli bath, physical readouts, closed formulas, perturbations and rank-four checks |

Read the [finite design protocol](notes/protocol.md) and the [paired field protocol](notes/reversal-protocol.md) before comparing models. These are project protocols, without external preregistration. The [verification record](VERIFICATION.md) explains what the experiments can test.

## Additional experiments

The five programs below are independent of the 26-stage replay. Their default mode computes new values and checks the files in `runs/`. Only use the optional `--record` flag when intentionally replacing a reference result. The full slab calculation compiles a third C++ kernel. It runs 68 paired trajectories and a separate pilot.

```sh
./run experiments/entropy.py
./run experiments/stability.py
./run experiments/sideinfo.py
python3 -B experiments/address.py
./run experiments/layers.py
```

| Program | Recorded data | Main test |
| --- | --- | --- |
| [Entropy](experiments/entropy.py) | [Output](runs/entropy.json) | Two thermal noise models, Fourier phase, exchange with a reference and soft measurements |
| [Stability](experiments/stability.py) | [Output](runs/stability.json) | A changing noncommuting interaction, final effects and repeated visits |
| [Local information](experiments/sideinfo.py) | [Output](runs/sideinfo.json) | Two reference probes, overlapping observables and an Ising cut |
| [Address](experiments/address.py) | [Output](runs/address.json) | Exact rational enumeration of 279,620 pairs, a certified interval and numerical threshold crossings |
| [Slabs](experiments/layers.py) | [Output](runs/layers.json) | [Protocol](notes/layers-protocol.md) and [heat-bath kernel](experiments/layers.cpp) with matched site and clock proposals |

The standard-library checker also recomputes the majority probabilities by conditioning on the number of plus signs, up through 103 controls. The experiment program instead uses a Fourier recurrence. These checks distinguish finite identities from the separate limiting argument.

## Direct checks and thermal paths

To reproduce the six-check argument and the controller calculations, start in the project root. Each command below recomputes results and checks them against the saved output. The first group has no Monte Carlo lifetime experiment. The second calls the C++17 kernel and the last command is the long run.

```sh
./run experiments/switches.py
./run experiments/packing.py
./run experiments/rectangles.py
./run experiments/incidence.py
./run experiments/contacts.py
./run experiments/bends.py

./run experiments/bare.py
./run experiments/decoding.py
```

The [same-machine replay transcript](runs/decoding-replay.txt) was recorded on 1 January 2027 UTC. It lists model, active qubits, temperature setting, pairs of direct and corrected identity counts, and total accepted jumps. The final line is printed only after comparing all records, including each paired endpoint decision, with the saved JSON. To repeat the check, run `./run -W error experiments/decoding.py`. After a deliberate change to the reference data, capture a successful new replay as `runs/decoding-replay.txt`.

The [thermal protocol](notes/contacts-protocol.md) specifies the models, resource matching, endpoint times and two readouts. The [control](runs/bare.json) records 20,000 paths for a single spin. [The device file](runs/decoding.json) contains 512 trajectories for each of 14 device and temperature settings. Each point uses the same path order. For one hexadecimal digit of value $v$, the quotient and remainder upon division by four are the direct and descent outcomes, respectively. Outcome codes 0, 1, 2 and 3 represent identity, X, Z and Y. The raw data preserve endpoint decisions, cumulative jump totals and the summed number of violated checks. They do not store every intermediate jump.

Read [the table](runs/thermal.tsv) directly or run `python3 -B tests/scores.py` to recompute it with the standard library. Each row reports the four disjoint outcomes, two marginal failure counts, Bell overlap and a pointwise 95% Wilson interval. The variable $s=\beta\Delta/\log 2$ uses a common penalty $\Delta$ within each device. The column `degree_s` is the largest incident penalty sum times $\beta/\log 2$. For the toric control compare at either the same $s$ or the same `degree_s`. The same trajectory contributes to several rows. Treating those rows as independent would understate uncertainty in some comparisons.

[The kernel](experiments/decoding.cpp) has one unit-rate attempt clock per qubit per Pauli axis. It groups accepted jumps by signed change in the number of violated checks. The trajectory is never updated by a readout. Floating-point math and compilation can affect exact agreement. Both the device and bare-spin scripts use `--record` only for intentional replacement of the raw JSON. To regenerate the summary table after a change, run `python3 -B tests/scores.py --write`.

| Calculation | Evidence | Check |
| --- | --- | --- |
| [Classical switches](experiments/switches.py) | [Counts](runs/switches.json) | Exhaust all two-qubit lists up to span and all ordered triples of these spans |
| [Sheet placement](experiments/packing.py) | [Counts](runs/packing.json) | Residues, multiplicities, inverse counts and broken placements |
| [Nested codes](experiments/rectangles.py) | [Ranks](runs/rectangles.json) | Binary ranks, local patches, a broken construction and algebraic transfers |
| [Participation](experiments/incidence.py) | [Counts](runs/incidence.json) | Clifford maps, degree and weight accounting, complete commuting basis and path order |
| [Direct example](experiments/contacts.py) | [Check lists summarized](runs/contacts.json) | Reconstruct the checks, test cross parity, rank, placement and parallel representatives |
| [Trapped votes](experiments/bends.py) | [Words and counts](runs/bends.json) | Turn single errors into isolated violations, verify the vote change and rule out every single-qubit descent move |
| [Calibration](experiments/compass.py) | [Data](runs/compass.json) | Pair models and parameter uncertainty |
| [Three-body checks](experiments/triples.py) | [Data](runs/triples.json) | Four-spin interaction families and a frequency-resolved generator |
| [Thermal witnesses](experiments/witness.py) | [Data](runs/witness.json) | Positive expansion, thermal filters and transported witnesses |
| [Timed faults](experiments/arrival.py) | [Data](runs/arrival.json) | Noncommuting jumps and short time windows |
| [Four-dimensional control](experiments/sector.py) | [Data](runs/sector.json) | Exact membrane geometry, hidden regions and jump rates |

```sh
./run experiments/compass.py
./run experiments/triples.py
./run experiments/witness.py
./run experiments/arrival.py
./run experiments/sector.py
./run tests/supplement.py
```

The [supplementary checker](tests/supplement.py) runs 14 sets of assertions, including the reader arithmetic, gauge tests and pressure counterexamples. The [transcript](runs/supplement.json) records each script's output. Add `--exact` for identical text on the original toolchain. Floating-point output can vary across systems. The checker reports transcript differences separately from assertion failures. Only `--record` replaces that transcript.

## Figures

The HTML file includes its data and code. Open the saved `demo/index.html` from the extracted directory. The paper links require the neighbouring `paper/` directory. To rebuild or test, use Python and Node.js. The recorded run used Node 24.

```sh
python3 -B demo/build.py
node tests/demo.mjs
```

The [Node test](tests/demo.mjs) runs the actual inline script with simulated controls, saves SVGs under `work/demo-checks/`, verifies four figures and writes [a result file](runs/demo.json). Use `node tests/demo.mjs --write-figure` to regenerate the [contact](demo/contact.svg), [comparison](demo/comparison.svg), [slabs](demo/slabs.svg) and [address](demo/address.svg) plots after a deliberate change. The test does not emulate a browser’s page layout.

For the [online version](https://nazeeh111.github.io/open-physics/quantum-magnet/), `python3 -B tests/site.py` creates `work/site/quantum-magnet/index.html`. It updates the links while preserving the embedded data and computation byte for byte. Use `node tests/demo.mjs --site` to test that copy. Both commands stay local.

## Papers, Lean and distribution

The [paper builder](paper/build.py) uses pdfLaTeX, Latin Modern, the AMS packages, mathtools, booktabs, geometry, TikZ, microtype and hyperref. Use a full TeX Live distribution, or set `PDFLATEX` to an installed executable with the required packages.

```sh
python3 -B paper/build.py
.venv/bin/python -m pip install -r tests/requirements-pdf.txt
./run tests/pages.py
```

Each paper compiles from its own folder in three passes with shell escape disabled. The builder creates a ZIP with fixed timestamps, unpacks it into a second folder and requires identical PDF bytes from both builds. [The build record](runs/preprints.json) includes the engine and hashes. The [page audit](tests/pages.py) renders every page, checks margins, fonts, internal destinations, text and grayscale, and saves contact sheets plus `work/pages/audit.json`. Compare that file against [the distributed audit](runs/pdf-audit.json). Byte equality between different TeX installations is not assumed. The figure `comparison.png` is the image included in the domains archive. The separate `demo/comparison.svg` is the four-spin chart.

The [Lean guide](formal/README.md) names all modules and their scope. For a fresh distribution after intentionally updating reference results, copy the accepted PDF audit to `runs/pdf-audit.json`, run `python3 -B tests/archive.py`, then rerun `python3 -B tests/verify.py`. The archive script uses a fixed inventory and rebuilds `SHA256SUMS` and `quantum-magnet.zip`. A hash match establishes file identity. It does not assess the mathematics.
