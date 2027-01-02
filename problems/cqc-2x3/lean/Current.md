# A purity test for complementary correlations

**Lean proves the bound for every state with qubit purity at most 0.6721 and every allowed choice of bases.** This includes equality at the purity cutoff, mixtures and states with zero eigenvalues. Read the [eight-page paper](../paper/coverage.pdf), its [LaTeX source](../paper/coverage.tex) or the [complete source archive](../paper/arxiv/coverage.tar.gz).

For a qubit and a qutrit let $I_Q,I_R$ be the Shannon mutual informations in bits of the two local projective measurement tables. The bases have squared overlaps $1/2$ on the qubit and $1/3$ on the qutrit. Write $I_{AB}=S(\rho_A)+S(\rho_B)-S(\rho)$ with von Neumann entropy in bits. The theorem gives

$$
\operatorname{tr}(\rho_A^2) \le \frac{6721}{10000}
\quad\Longrightarrow\quad
I_{AB}\ge I_Q+I_R+10^{-10} I_Q I_R.
$$

Alice only needs her reduced state to apply this test. If its purity is larger, the bound still holds for the measurement biases covered in Figure 1. The example in Figure 2 has spectrum $(3/4,1/4,0,0,0,0)$ and qubit purity $21/32$. Direct rational bounds put its gap $I_{AB}-I_Q-I_R$ strictly between 0.550629459997 and 0.550629459998 bits.

## What the proof checks

| Comparison used | [Earlier theorem](Reach.md) | This theorem | Full table |
| --- | ---: | ---: | ---: |
| Bounded | 246 | 499 | 992 |
| Tail | 7 | 69 | 280 |
| Unrestricted | 481 | 481 | 481 |
| **Total** | **734** | **1,049** | **1,753** |

An address is the index of a rectangle in the ordered plane of absolute qubit biases. A row counts once both its matrix and disk tests have proofs. The comparison called “unrestricted” covers only a subset of this plane. The [unrestricted argument for all states](../paper/cover.pdf) checks the whole table with integer programs. The [Lean implication for the full table](certificates/CQC/GlobalRelease.lean) still needs the passing decisions outside this selection. **704 addresses lie outside this joint Lean theorem.** Later individual calculations leave its scope unchanged.

* [CurrentRows.checked](certificates/current/CQC/CurrentRows.lean) uses both proofs at each of 1,049 addresses, in 33 blocks. A verified scan for strict increase rules out repeated indices. The proof of `remaining` states exactly which decisions suffice to complete the table.
* [CurrentRows.sharp](certificates/current/CQC/CurrentRelease.lean) identifies the largest disk sector covered by these rectangles together with the analytic triangle. There are 697 rectangles meeting its strict interior. The first omitted corner in order of squared distance is $(0.29,0.51)$, at address 475. Its squared radius is $0.3442$. Closure includes the boundary. This is sharpness of the chosen cover only.
* [CQC.Cover.Support.current_product](certificates/current/CQC/CurrentRelease.lean) takes a positive semidefinite matrix of trace one and four unitary frames. Its hypotheses contain no unevaluated table check. Its reported dependencies are `propext`, `Classical.choice` and `Quot.sound`.

The [joint Linux replay](https://github.com/nazeeh111/open-physics/actions/runs/53228619986/job/164836116808) at [6503012b09](https://github.com/nazeeh111/open-physics/commit/6503012b099eb1b870db7e5ed21df395d4f3e974) reused the checked 327-row foundation and 36,249 additional numerical objects from 186 manifests. The audit matched 184 declaration reports across 34 support and release modules. A second kernel pass replayed 810 declarations in 30 separate import environments with zero repeats and exclusions. Numerical proofs had already been compiled in their respective jobs. Hashes and job reports are provenance. The theorem imports the Lean proofs.

## Reproduction

Run the following commands in this directory with Python 3.11 or later. The example and geometry programs need only the standard library. The [figure data](certificates/coverage/coverage.csv) and [map source](../paper/coverage-map.tex) are included in the article archive.

~~~sh
python3 -IB certificates/coverage/example.py
python3 -IB certificates/coverage/geometry.py
python3 -IB certificates/coverage/match.py
python3 -IB certificates/expanded_project.py --current --check
~~~

The [clean checkout](https://github.com/nazeeh111/open-physics/actions/runs/53228620039) regenerated all 39,096 Lean source modules and verified the manifest. Its SHA-256 digest was `258d5753235ea73d330fc12657a82210d6e26ccc590099c6dfc005105a8c74bf`. To rebuild from source with Lean 4.19.0, allow substantial time, storage and memory for the last command.

~~~sh
out="$(mktemp -d)/proof"
python3 -IBu certificates/expanded_project.py --current --prepare "$out"
cd "$out"
shasum -a 256 -c expanded-source.sha256
lake exe cache get
LEAN_NUM_THREADS=1 lake build CQC.CurrentRelease
~~~

For the paper, extract the source archive in an empty directory and run `pdflatex -no-shell-escape coverage.tex` three times. The two scripts under `anc` independently check the worked example and integrate the covered region in both coordinate orders.

Nazeeh Abdul-Hadi directed the project. Two coordinated OpenAI Codex sessions developed the arguments and implementations. The supporting session contributed rows 1292–1296, the physical reductions, the small-bias estimate, the disk closure method and the matrix symmetry proofs. The numerical session implemented the proof schedules, the packed arithmetic for series checks, the list and corner verification and the article with its exact calculations.
