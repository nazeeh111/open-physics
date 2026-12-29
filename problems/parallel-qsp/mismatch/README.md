# Unequal degrees in parallel QSP

Two factors of one polynomial may reach their maxima at different inputs. Our cost is the product of those two maxima on the whole interval $[-1,1]$, divided by the maximum of the product. Here every input is $R=T_m^{2p}$, with $T_m(\cos\theta)=\cos(m\theta)$. Its amplitude $T_m^p$ has norm one. There are $m$ distinct real roots and $p$ copies of each to share.

[Read the paper](../paper/mismatch.pdf) · [LaTeX](../paper/mismatch.tex) · [Source package](../paper/arxiv/mismatch.tar.gz) · [Nine-root check](../checks/nine/) · [Lean coverage](../lean/README.md)

## One extra degree can change the answer

At nine roots and power 101 the two factors have total degree 909. Each row fixes **both** degrees. The second uses a higher cap.

| Degrees | Minimum cost $K$ | Sufficient direct trials |
| --- | ---: | ---: |
| [455 and 454](direct/9-101-1.proof.json) | 3.540511 | 11,593,180 |
| [456 and 453](direct/9-101-3.proof.json) | 2.006604 | 1,196,151 |

For odd powers at the closest possible degrees, the best nine-root assignment stays the same until power 2985. The change from [2983](direct/9-2983-1.proof.json) to [2985](direct/9-2985-1.proof.json) is easy to miss. At 2985 the costs differ by only $0.000000206$ to the displayed accuracy. The new list saves three trials against the old one at that power. The independent [interval argument](../checks/nine/) covers every odd power.

## Three kinds of evidence

| Data | What each certificate establishes |
| --- | --- |
| [113 direct splits](direct/certified.csv) | A minimizing assignment at the prescribed degrees. The program reconstructs every bound used to exclude the other assignments. |
| [19 examples with specified loads](loads/certified.csv) | An assignment for each requested number of factors, including very unequal degrees. Every cost is enclosed. The rows marked “composition optimum” also use the exact theorem for an odd quotient. Other rows claim feasibility only. |
| [32 signed linear programs](pricing/certified.csv) | The minimum absolute sum of real coefficients of products of squared Chebyshev polynomials packable into two lists at the stated degree cap. A rational dual checks every fitting word. The target frequency can be one below the largest allowed frequency. |

Each direct input is `[m,p,d]`, with $d$ the larger degree minus the smaller. The special cap in the two-thread question has $d=0$ for even $mp$ and $d=1$ for odd $mp$. The proof lists the differences `best` in root counts, sorted by decreasing root. Each root $t_i=\cos((i+1/2)\pi/m)$ goes to the first factor $(p+s_i)/2$ times and to the second $(p-s_i)/2$ times. To recover the amplitude, scale the monic factors by constants whose product is $2^{(m-1)p}$. For more than two factors `counts` has one row per thread. Its columns sum to $p$. The same scaling rule applies. No power-basis expansion of a degree near $10^{23}$ is needed.

## Reproduce a result

Use Python 3.11 or later and its standard library. Run these commands from [software](../software/).

~~~sh
python3 -BO degree_check.py ../mismatch/direct/9-2985-1.json ../mismatch/direct/9-2985-1.proof.json
python3 -BO load_check.py ../mismatch/loads/9-3-3-24.json ../mismatch/loads/9-3-3-24.proof.json
python3 -BO ../checks/nine/replay.py
python3 -BO ../checks/nine/weights.py
python3 -BO -m unittest -v test_degree test_angular_loads
~~~

To perform and resume a search in a separate directory, use a fresh name.

~~~sh
work=$(mktemp -d)
python3 -BO degree.py ../mismatch/direct/9-2985-1.json "$work/answer.json" --nodes 11
python3 -BO degree.py ../mismatch/direct/9-2985-1.json "$work/answer.json" --resume
python3 -BO degree_check.py ../mismatch/direct/9-2985-1.json "$work/answer.json"
~~~

A bounded invocation saves a checked candidate and the next prefix. Use `--resume` with the same input to continue. The checkpoint is replaced atomically after each invocation. A hard interruption can lose the work since the last save. The final reader starts at the empty prefix, so the cursor cannot serve as evidence of completion. The default demands a proved optimum, with ties allowed. Pass `--interval` to accept just an enclosing interval. Increase `--accuracy` on a fresh path for tighter arithmetic. The search can be exponential. The present two-factor CLI supports $2\le m\le192$, positive loads, and has a default five-million-branch reader budget adjustable via `--limit`.

The code computes integer test directions using a rounded reverse Gram–Schmidt calculation. The independent reader needs only their exact zero sums and the residuals on omitted columns. It also checks the degree constraint, the root brackets by recurrence, and all gaps of both factors by concavity of the log magnitude. The continuous bounds on $K$ round outward. `branches` counts next entries tested during replay. `leaves` counts full lists after the symmetry reduction. `extra` counts comparisons that needed witnesses beyond the initial grid. These are operation counts, not running times.

## Full replay

~~~sh
python3 -BOu odd_words.py ../mismatch/pricing
python3 -BOu degree_batch.py ../mismatch
python3 -BO ../checks/nine/figures.py --check ../paper/mismatch.tex
~~~

For regeneration, point the first command to `"$work/pricing"` and the second to `"$work"` and add `--build` to each. The signed programs come first because the direct study reads certificates at power three. Existing completed inputs are checked. The batch saves direct progress in groups of 100,000 branches. Each signed linear program restarts from scratch if unfinished. For a shorter demonstration use `odd_words.py ../mismatch/pricing --show 9 15` or `degree_batch.py ../mismatch --kind loads`. The large searches and complete signed dictionary checks may take considerable time.

The [angular constructor](../software/angular_loads.py) also accepts rational angular coordinates in units of $\pi$ through its `allocate` function. It preserves the requested counts for repeated locations and need not be given heights to choose a split. The norm and exact-winner readers here are specific to Chebyshev powers. The angular theorem for more general input roots requires the stated coverage and height bounds.

## How to use the trial counts

For the ideal two-copy trace estimate, an exact direct product uses measurement amplitude $K^2$ and a signed mixture uses the absolute coefficient sum $A$. The rule is $\lceil73780 M^2\rceil$ for amplitude $M$, sampling error 0.01 and confidence at least 95%. Failed attempts count. Every direct entry uses two copies per trial. A filter of definite parity is charged one walk query per degree, a general filter two. `depth` is the larger thread charge. `walk_queries` counts both threads over all direct trials. The signed table reports peak depth and a per-trial upper bound `max_queries` for the exhibited decomposition. In the direct table `signed_nominal_runs` is blank outside the nominal cap.

At three roots and power one, direct wins with 5,976,180 trials against 6,658,645. For all other odd powers and orders at least two, the signed dictionary wins. At even powers or order one both have unit cost. This classification concerns the stated estimators. The Gaussian spectral-window example in the paper includes a separate approximation allowance and the exact trial ceiling in [weights.py](../checks/nine/weights.py). These are ideal guarantees. There is no hardware or gate-timing claim.
