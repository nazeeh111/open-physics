# A bound from qubit purity

**Every state with qubit purity at most $38401/64000$ passes for all allowed bases.** The [six-page paper](../paper/reach.pdf) explains the local test and gives the exact cutoff for this verification. Its [LaTeX](../paper/reach.tex), [figure source](../paper/map.tex) and [complete arXiv source bundle](../paper/arxiv/reach.tar.gz) include a rank-two example.

[The 1,049-row theorem](Current.md) extends this result to purity $0.6721$. The proof and data below refer to the 734-row selection.

For rank-one projective measurements that are mutually unbiased within each party, write $I_Q,I_R$ for the two classical mutual informations. The [Lean theorem](certificates/extended/CQC/ExpandedRelease.lean) proves

$$
I_Q+I_R+10^{-10} I_Q I_R \le S(\rho_A)+S(\rho_B)-S(\rho_{AB}).
$$

Entropies are in bits. It applies to positive semidefinite states of trace one under the purity and basis conditions. There is no inverse of the state or full-rank assumption. Even when the purity test fails, the two absolute biases of Alice's outcomes may lie in the larger verified region. The exact endpoint concerns coverage by this particular list and the small triangle. It gives no violation at higher purity.

The [thirteen sharp tests](Lower.md) use the two measured qubit probabilities directly. One shared set of 585 rectangles is both necessary and sufficient for all thirteen, when using this list and the central triangle.

## What Lean checks

The [selection](certificates/extended/radial.json) fixes 734 out of 1,753 addresses. Each included address has **both** numerical decisions, one for the matrix and one for the disk. The 734 include all of the [previous 599](Radial.md).

| Family | Earlier | Included here | Outside this selection |
| --- | ---: | ---: | ---: |
| Bounded | 115 | 246 | 746 |
| Tail | 3 | 7 | 273 |
| Unrestricted | 481 | 481 | 0 |
| All | 599 | 734 | 1,019 |

The [proof list](certificates/extended/CQC/ExpandedRows.lean) gives the two declarations at every recorded address. The [release](certificates/extended/CQC/ExpandedRelease.lean) proves the closed-disk and equality statements and the entropy bound for arbitrary complex unitary frames. Exactly 242 rectangles meet the open disk. The first missing corner is at address 215.

The [joint replay](https://github.com/nazeeh111/open-physics/actions/runs/53183307396) at [d3a0948dfe](https://github.com/nazeeh111/open-physics/commit/d3a0948dfe1b8b21a26bd906f5f1dd99d6398b65) used the 327-row foundation and checked 16,446 additional numerical objects against 82 manifests. The imported calculations had already been compiled by Lean. A separate kernel pass replayed the 19 support and release modules in three groups of 2, 281 and 63 declarations. Each group reported zero repeats and zero exclusions. In particular, the single-leaf tail lemma was replayed in its own import environment. This lets Lean check the equation for the cut verifier afresh. The final entropy theorem reports only `propext`, `Classical.choice` and `Quot.sound`.

The [full argument](../paper/cover.pdf) uses independent integer programs for the entire table. The [implication from a passing table](certificates/CQC/GlobalRelease.lean) is available in Lean. The 1,019 pairs outside this selection are the gap between this release and a closed proof by that route. Later jobs can check more entries without altering the scope of this paper.

## Reproducing the result

From this directory, the first three commands reproduce the worked example, integrate the bias region in two ways, and compare the figures and both selections with the original data. The fourth checks the proof archive. These checks require Python 3.11 or later and the standard library.

~~~sh
python3 -IB certificates/reach/example.py
python3 -IB certificates/reach/geometry.py
python3 -IB certificates/reach/match.py
python3 -IB certificates/expanded_project.py --check
~~~

For a full source build use the pinned Lean 4.19.0 toolchain and a fresh directory with ample time, memory and space. Preparation regenerates the numerical sources, verifies the archived statements and emits a digest for each module in the dependency graph. The final command checks the proof from those sources.

~~~sh
out="$(mktemp -d)/proof"
python3 -IBu certificates/expanded_project.py --prepare "$out"
cd "$out"
shasum -a 256 -c expanded-source.sha256
lake exe cache get
LEAN_NUM_THREADS=1 lake build CQC.ExpandedRelease
~~~

The [clean Linux checkout](https://github.com/nazeeh111/open-physics/actions/runs/53185182422/job/164697678433) at [the numerical branch revision](https://github.com/nazeeh111/open-physics/commit/154da38a1dd55a053d3c54f032c106384abe1464) regenerated all 19,278 modules. An independent reconstruction from the earlier foundation and the proof archive yielded the same SHA-256 digest for `expanded-source.sha256`, `781f1f26923eb9c966ee88adbb09fd1accfad7f64f7e96af3d42ddd29fe47a17`. This is a source recovery check. The numerical proof and kernel replay used the separate runs above.

The main repository uses a monochrome edition of the six-page article with the same checked data, examples and Lean sources. To typeset the article, extract its source bundle into an empty directory and run `pdflatex -no-shell-escape reach.tex` three times there.

Nazeeh Abdul-Hadi directed the work. Two coordinated OpenAI Codex sessions developed the arguments, formal proofs, computations and figures. The supporting session prepared the monochrome edition and supplied rows 1292–1296, the geometric and physical reductions, the small-bias bound, and improvements to the parser, motion and horizontal tests. The numerical session assembled the proof lists, added checkpoint and tree proofs, checked the limiting corners, and produced this article and its exact examples.
