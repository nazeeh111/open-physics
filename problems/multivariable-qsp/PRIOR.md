# Prior work and statement check

**20 December 2026.** The target is an arbitrary finite complex Laurent polynomial $P$, an exact length $n$ and $m\ge 2$ commuting signals. Both the dimension and the allowed interleaved rotations matter. Only the diagonal phases of [Ito et al., equations (6)–(8)](https://arxiv.org/pdf/2410.02332v3) are permitted. An exact recovery procedure can use algebraic coefficients with specified complex embeddings.

[Qingyun Qian’s proposal, Physics Commons #4138](https://github.com/OpenRSI-Foundation/physics-commons/issues/4138) gives this formulation and permits a decision test for a supplied pair once the missing entry has been resolved. The initial check on 20 December found only the automatic intake reply. [Open Quantum Problems A48](https://open-quantum-problems.vercel.app/p/A48) also asks for a concise algebraic description of all pairs. The project answers the single-entry question with a finite list and a recursive pair test. The separate request for a nonalgorithmic pair characterization remains open here.

## Status checked again on 24 December 2026

Physics Commons closed the proposal on 21 December. [Schuture’s review](https://github.com/OpenRSI-Foundation/physics-commons/issues/4138#issuecomment-7920076756) explains why the exact formulation can be settled by an exhaustive use of known results. The [first repository version](https://github.com/nazeeh111/open-physics/tree/8a0d6bd5cee55b0913fed3720b7efacd905ff69f/problems/multivariable-qsp) is dated 20 December UTC. These dates record the versions checked here. They establish no priority claim.

The review’s argument is sound. For a nonzero residual $R$, any partner satisfying $QQ^\star=R$ divides it. A Laurent polynomial has finitely many divisor classes modulo units. For each class represented by $G$, the ratio $R/(GG^\star)$ must be a positive real scalar. Its positive square root fixes the magnitude. The exponent box of a length-$n$ word bounds the remaining translations, and conjugation by a diagonal phase removes the constant phase. If $R=0$ only $Q=0$ is possible. Testing all retained pairs at the requested length with Ito et al. is therefore exhaustive.

The preprint goes further by proving uniqueness of the shift under inversion, bounding the number of candidates with a sharp family, and excluding every partner for the bidegree $(2,2)$ example. This revision adds formal proofs of the greedy construction, exact lengths, finite rejection criterion and the counterexample. The review does not supply a polynomial-time guarantee for finding one witness.

## What the closest statements supply

| Work | Statement compared with the target |
| --- | --- |
| [Rossi and Chuang](https://arxiv.org/abs/2205.06261), Theorem 2.4 | Bivariate completion from prescribed real parts of two entries under a stability assumption. The given data differ from a prescribed full complex first entry. |
| [Mori, Mizuta and Fujii](https://arxiv.org/abs/2310.00918) | Identifies inconsistencies in the proposed bivariate characterization and explains why revised necessary conditions do not suffice. |
| [Németh, Kövér, Kulcsár, Miklósi and Gilyén](https://arxiv.org/abs/2312.09072v1), Theorem 4.2 | Gives the specific obstructed pair in equations (11)–(12) and results for restricted models. The displayed first entry and partner are theirs. The exclusion of **every** possible partner for that first entry is proved in the present paper. |
| [Ito, Mori, Sakamoto and Fujii](https://doi.org/10.22331/q-2026-05-12-2102), Theorem 1, Algorithm 1 and §§4–5 | Decides a supplied pair constructively and rules out the preceding pair at every length. Section 5 explicitly separates finding a suitable complement from describing pairs without a recursive test. We use their decision procedure. |
| [Laneve and Wolf](https://arxiv.org/abs/2407.20823v2), Theorem 11 | Sufficient decomposition conditions in a different signal formalism. |
| [Laneve](https://arxiv.org/abs/2506.20484v2), Theorem 4.13, Corollary 4.14 and Conjecture 4.15 | Adversary protocols and a dimension question. A protocol with extra space need not be a single-qubit diagonal-phase word. |
| [Low](https://arxiv.org/abs/2610.01125v1), [Shen et al.](https://arxiv.org/abs/2610.08714v1), [Jing et al.](https://arxiv.org/abs/2610.03393v1) | Different signal access, workspace or allowed processing unitaries. See in particular the comparison of the single-qubit class on page 10 of Jing et al. |
| [Bivariate simulation](https://arxiv.org/abs/2605.12450) and [free-reflection QSP](https://arxiv.org/abs/2612.21570) | A numerical synthesis application and a reflection query model, respectively. Neither supplies the specified single-qubit decision and recovery theorem. |
| [Qatlib’s formalization of results of Ito et al.](https://quantum-atlas-ai.github.io/qatlib/en/units/QSPIto26.html) | Component results and a supplied pair. The [Lean proof](lean/README.md) here starts with a single Laurent polynomial and has no external pair-test hypothesis or Qatlib dependency. |

## The factorization step

The ambiguity of a multidimensional Fourier magnitude under reversal, translation, factor choices and phase is classical. See M. H. Hayes, *The reconstruction of a multidimensional sequence from the phase or magnitude of its Fourier transform*, IEEE Trans. Acoust. Speech Signal Process. **30** (1982), 140–154, [Bendory, Beinert and Eldar, Theorem 3.21](https://arxiv.org/abs/1705.09590v3), and [Grohs, Koppensteiner and Rathmair, Theorem 3.7](https://arxiv.org/abs/1901.07911v2). The residual here may have no spectral factor. Simultaneous inversion forces its translation, parity allows the use of squared signals, and the two commuting actions on prime factors give the candidate bound.

The factor implementation and the separate rank check use logarithmic derivative methods related to [Gao’s work on multivariate factorization](https://doi.org/10.1090/S0025-5718-02-01428-X). The [FLINT algebraic number interface](https://flintlib.org/doc/qqbar/index.html) provides exact scalar arithmetic. See also [Johansson](https://arxiv.org/abs/2011.01728). The elementary mixed-radix proof in the paper makes the termination argument independent of this implementation.

## Search record

The initial check preceded the derivation. Searches covered arXiv full text and abstracts, general web results, the two public question pages, public code and formal proofs, and the remote branches, recent history and pull requests of [open-physics](https://github.com/nazeeh111/open-physics). I followed the statements of the closest results and repeated the search before publication. Useful queries combine “multivariable quantum signal processing” or “multivariate QSP” with “single-qubit”, “complementary polynomial”, “given P”, “top-left entry”, “Laurent”, “phase retrieval”, “spectral factorization”, “A48”, “Ito” and “Lean”.

| Branch checked | Revision before this investigation |
| --- | --- |
| main | [4bb2f5d](https://github.com/nazeeh111/open-physics/tree/4bb2f5d38ae99d4f20d493ef9fc091fa23656fb2) |
| codex/battery-locality-lean-check | [44fed66](https://github.com/nazeeh111/open-physics/tree/44fed662d91dc9d171db9272cf6b5a77542ecdf2) |
| codex/dec14-upgrade | [b5c0c84](https://github.com/nazeeh111/open-physics/tree/b5c0c8484310c4bd7384cab49ad54afcc71c25d2) |
| cursor/add-citation-cff-3529 | [126e312](https://github.com/nazeeh111/open-physics/tree/126e31280df4eca7f2e87dc115e2c9ba85426b65) |

The later comparison included [main at d6643aa](https://github.com/nazeeh111/open-physics/tree/d6643aa30430a2c174241be50e86c893156188f3). For a fresh check, list current heads with `git ls-remote --heads origin`, fetch the branches and run `git grep -IiEn 'quantum signal processing|M-?QSP|2410\.02332|2312\.09072|Laurent|complementary (entry|polynomial)|phase retrieval' REV -- '*.md' '*.tex' '*.lean' '*.py'` for each revision. Compare the signal matrices, the data supplied as input and the quantifier on $Q$. Other uses of Laurent polynomials in this repository concern different problems.

The initial search found no earlier proof of the same statement. The subsequent Physics Commons argument is recorded and credited above.
