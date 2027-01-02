# What two measured frequencies can certify

Suppose the more frequent qubit outcome occurs 71% of the time in both settings. Scoring the two outcomes $+1$ and $-1$ gives two absolute means of $0.42$. The [purity test](Current.md) by itself cannot explain why these measurements work. A qubit with these projections must have purity at least $(1+2(0.42)^2)/2=0.6764$, above the cutoff $0.6721$. **The last row below certifies this pair and every smaller pair.**

[Illustrated proof on pages 10–12](../paper/selection.pdf#page=10) · [LaTeX and exact checks](../paper/arxiv/selection.tar.gz) · [Purity theorem](../paper/coverage.pdf) · [Exact statement in Lean](certificates/CQC/AnchorHorizon.lean) · [The earlier thirteen bounds](Lower.md) · [Full proof status](Cover.md)

## Fourteen tests for the measured biases

For first-outcome probabilities $p,q$, put $x=\min(|2p-1|,|2q-1|)$ and $z=\max(|2p-1|,|2q-1|)$. In the table take any row with $x\le A$ and $z\le B$. For any qubit–qutrit density matrix, including singular ones, that row gives

$$
I(Q_A:Q_B)+I(R_A:R_B)+10^{-10} I(Q_A:Q_B) I(R_A:R_B)
\le S(\rho_A)+S(\rho_B)-S(\rho_{AB}).
$$

The measurements are rank-one projective. Within each party the two bases are mutually unbiased, giving squared overlaps $1/2$ on the qubit and $1/3$ on the qutrit. The measured mutual informations are classical. All entropies are in bits, with $0\log 0=0$ by continuity.

| Test | $A$ | $B$ | Rectangles needed |
| ---: | ---: | ---: | ---: |
| 1 | 0.02 | 0.894 | 68 |
| 2 | 0.09 | 0.88 | 202 |
| 3 | 0.12 | 0.83 | 209 |
| 4 | 0.15 | 0.78 | 289 |
| 5 | 0.16 | 0.68 | 192 |
| 6 | 0.195 | 0.6 | 213 |
| 7 | 0.22641509 | 0.564 | 285 |
| 8 | 0.25666666 | 0.546 | 357 |
| 9 | 0.29 | 0.528 | 425 |
| 10 | 0.35333333 | 0.51 | 538 |
| 11 | 0.37444444 | 0.495 | 587 |
| 12 | 0.39555555 | 0.46 | 585 |
| 13 | 0.41666666 | 0.44 | 576 |
| 14 | 0.42 | 0.42 | 555 |

Each entry is a minimum using the original rectangles and the central triangle $z\le1/5$. There are 5,081 uses of rectangles in the last column. **Exactly 959 distinct rectangles suffice for the fourteen tests together.** The [shared-cost proof](certificates/CQC/HorizonPrice.lean) shows that every smaller budget fails. The comparison concerns this cover. Other analytic arguments apply outside these tests.

## Why the last step is different

A positive-width test $x\le A$, $z\le B$ with $A\le B$ needs a rectangle precisely when its ordered lower corner $(a,t)$ has $a<A$ and $t<B$, provided the complete catalogue covers the requested region. The [least-subfamily proof](certificates/CQC/LowerFamilies.lean) treats shared edges and the axis. Taking the union of the necessary indices avoids counting any rectangle twice.

The minimal omitted corners in increasing order of their first coordinates are the lower corners at addresses

```
994  998  856  879  587  601  417  437  456  475  504  512  521  530
```

Pair the height of one corner with the width of the next. This gives the first thirteen tests. The last omitted corner is $(0.41666666,0.42)$ at address 530. Once $A>0.41666666$, its height forces $B\le0.42$. Since $A\le B$, the final possible pair is $(0.42,0.42)$. The [proof of the terminal step](certificates/CQC/AnchorTerminal.lean) also applies to a single omitted corner.

Pointwise coverage can return after a gap. Along $x=z$, row 407 covers $0.42$, no selected rectangle covers $0.4205$, and row 541 covers $0.453$. The [1,049 selected addresses](certificates/current/radial.json) can therefore be useful beyond the fourteen tests. The tests describe the guarantee for *all smaller ordered pairs*.

## Scope of the verification

The [1,049-row theorem](certificates/current/CQC/CurrentRelease.lean) includes all bases through qubit purity $6721/10000$, the original inequality and its equality cases on the selected region. The new geometric proof establishes an equivalence for intervals of positive width. The application `CQC.Cover.Support.horizon_limits` uses the paired decisions as a premise. [CurrentRows.checked](certificates/current/CQC/CurrentRows.lean) proves those decisions in the separate numerical build. The source checker compares the two address lists, all 2,098 imports and all 1,049 applications. The two builds are reported separately.

* The [Linux assembly](https://github.com/nazeeh111/open-physics/actions/runs/53228619986/job/164836116808) used 36,249 compiled inputs from 186 jobs. The [selected log](certificates/current/assembly.txt) records 184 named reports and 810 replayed declarations in 34 modules across 30 groups. The [fresh source build](https://github.com/nazeeh111/open-physics/actions/runs/53228620039/job/164836116488) restored the 39,096-module graph.
* The three new geometry modules have [12 named dependency reports](certificates/current/horizon-axioms.txt) and [25 replayed declarations](certificates/current/horizon-replay.txt). Both audits have zero repeats and zero exclusions. The only axioms in the reports are Lean’s standard `propext`, `Classical.choice` and `Quot.sound`.
* Of the 1,753 rows, 704 are outside this assembly, with 493 in the bounded family and 211 in the tail family. The [shorter sufficient condition](Budget.md) leaves 702 after removing addresses 927 and 1263. These counts are relative to this joint theorem. The [all-state preprint](../paper/cover.pdf) uses independent integer checks.

## Reproduce the checks

From this directory, use Python 3.11 or later. The first command compares the source and reports, including a second calculation by horizontal slices. The second checks the data used for the purity figure.

~~~sh
python3 -IB certificates/horizon_project.py --check
python3 -IB certificates/coverage/match.py
~~~

For the combined source tree, use Lean 4.19.0. The numerical build is substantially larger than the source check.

~~~sh
out="$(mktemp -d)/proof"
python3 -IBu certificates/expanded_project.py --current --prepare "$out"
python3 -IBu certificates/horizon_project.py --extend "$out"
cd "$out"
shasum -a 256 -c horizon-source.sha256
lake exe cache get
LEAN_NUM_THREADS=1 lake build CQC.HorizonPrice CQC.CurrentRelease
~~~

Nazeeh Abdul-Hadi directed the research. One OpenAI Codex session assembled the numerical proof and produced the [purity paper](Current.md). The other developed the geometric tests, their least joint cost and Lean proofs, and independently reconstructed the numerical source graph.
