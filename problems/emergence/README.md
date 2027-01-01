# Predicting feature acquisition

Can one tell which training source will work before a model can do the task? Can two learners with identical initial predictions respond differently to the same examples? These five papers address restricted versions of those questions. Start with the [assessment and remaining obstacles](HANDOFF.md).

The central conjecture is about independent examples and ordinary online updates. The papers explicitly separate that setting from ordering a buffer, normalizing a hidden row or probing additional source tasks. The arguments are proposed for scrutiny. They have not been externally peer-reviewed.

| Paper | Main result | Experiments |
| --- | --- | --- |
| [Selecting a source before a feature can be learned](output/pdf/choice.pdf) · [TeX](paper/choice.tex) | A sharp decision probability with adaptive allocation of source and target probes. No sublinear pilot can itself solve the prediction task in the limit. | 51 |
| [Variance-driven feature discovery](output/pdf/variance.pdf) · [TeX](paper/variance.tex) | Proposed fixed-tolerance counterexample to the necessity direction of the leap conjecture. An exact support bound explains the limitation of one fixed activation. | 40–41 |
| [When can one instability feed another?](output/pdf/relay.pdf) · [TeX](paper/relay.tex) | A common first-passage law for a normalized neuron and an interacting magnet with prescribed times on several axes. | 49–50 |
| [One label partition](output/pdf/label.pdf) · [TeX](paper/label.tex) | Order, symmetry and the time cost of acquiring a feature. Includes the ABBA versus BAAB test and higher orders. | 46–48 |
| [Can a network discover a direction its output cannot use?](output/pdf/affine.pdf) · [TeX](paper/affine.tex) | Closed dynamics of a learned representation invisible in the affine source output. | 42–45 |

The [offline instrument](instrument.html) presents eight interactive views of the observations. Download this directory and open the file with JavaScript enabled. The data are embedded. The initial source-selection panel lets you inspect the pilot forecasts before revealing their outcomes.

## Reproduction

Run commands here on a copy. The reference environment uses Python 3.12, NumPy, SciPy and Matplotlib as pinned in [requirements.txt](requirements.txt), and a C++17 compiler. No external data or pretrained weights are needed. The first command uses only the Python standard library.

```sh
python3 -B reproduce.py verify
python3 -B reproduce.py test
python3 -B reproduce.py metrics 49 50 51
python3 -B src/quota.py
python3 -B reproduce.py audit
```

The audit uses the stored states, checks the interruption records and regenerates numerical forecasts. It can take many minutes. The metrics command writes a fresh report under `work/`. [Reported measurements](results/focused.json) are indexed by trial. The graph solver displays the optimal walks in the two examples. It also accepts another finite problem as JSON as described in its source.

```sh
python3 -B reproduce.py replay 47
python3 -B reproduce.py replay 51
python3 -B reproduce.py figures
python3 -B reproduce.py paper
```

A replay creates a new directory under `work/`. It repeats the original design and cannot serve as an independent new forecast. Trial 51 generates source summaries, locks all decisions and then trains four fresh source networks in every full-vector set. The measured trajectories in the large pilot cells are simulations of sufficient statistics for the compressed observations. No large networks were trained in those cells. Pseudorandom normal draws may differ between standard libraries. Redrawing figures replaces the figure PDFs. The paper build uses pdfLaTeX three times per standalone source and reports whether each new PDF matches the archived copy. A different TeX installation can change PDF bytes.

## Reading the evidence

Each subdirectory under [runs](runs/) has a forecast, a start record, the measurements and a receipt. The local clock and hashes detect drift relative to the recorded files. They do not certify public preregistration. Independent units are matched sets or streams. Clones and time points within one set are dependent. Complete model weights are included for full-vector cells as specified in each paper. Trial 47 keeps 448 complete terminal vectors and scalar measurements for all 19,712 clones. Use `numpy.load(path, allow_pickle=False)` on the NumPy archives.

- In 40–41, `models.npz` holds width-two networks in the original coordinates. The seeded experiment measures partial dynamics and does not establish a finite crossover for the asymptotic theorem.
- In 42, 44 and 45, terminal weights include the hidden difference row. The 43 trajectories use the exact Gram process. Interruptions affected 42, 44 and 49. Verified joins are in [notes](notes/). A duplicated batch of 16,896,000 gradients in 44 was discarded by file creation order. Partial costs between saved states can be unknown.
- In 46, columns zero and one of `models` contain the linear and effective nonlinear coefficients followed by the unit row. Trial 48 uses full vectors in its first two cells. The original switch and scaled second moment were mislabeled. The reporting wrapper preserves the original inputs and computes the correct switch and root mean square.
- In 49, only the first two dimensions share the full Gaussian matrix across orders at fixed geometry. The time-dependent comparator with projection costs removed was reconstructed after scoring because the frozen comparator stored only its last value. Both versions are preserved. In 50, every update replaces an actual site. The saved records are magnetization paths, first hits, maxima, boundary values and numerical checks.
- In 51, `forecast_sets.npz` stores the probabilities and choices before training. A `cell` file has initial rows, final weights, directions for evaluation, onset times, curves and independent validation and test scores. The known binary decoder is supplied. Counts of gradient updates exclude the pilot, so total vector access is also reported.

The numbering is retained to keep the source hashes and experiment identifiers stable. Earlier exploratory studies are outside this focused snapshot.
