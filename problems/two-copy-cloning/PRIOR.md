# Earlier results and checks

The comparison uses both the statement and the title. The local identifier P17 belongs to the [physics research plan](../../RESEARCH_PLAN.md#p17).

## The 2026 paper

[Parallel repetition in the two-player quantum cloning game](https://arxiv.org/abs/2608.00930v1) by E. Coe Naig and Stephen A. Fenner gives $(5+\sqrt{17})/16 \leq \omega_2 \leq (11+\sqrt{65})/32$ in Theorem 4.1 and Corollary 5.1. The lower value is about $0.5701941$ and the upper about $0.5956956$.

For the lower strategy, form $N$ by stacking the four Bell contractions with their factor $1/2$ omitted. The average test is $N^*N/16$. The controlled signed flips in [strategies.py](checks/strategies.py) give the characteristic polynomial of $NN^*$ as

```math
(t-2)^2(t-3)^3(t-4)^2(t-5)^3
(t^2-7t+4)(t^2-10t+8)(t^2-11t+22).
```

The largest eigenvalue is $5+\sqrt{17}$. The $64\times64$ product adds 48 zeros. For the upper bound, contracting one competing Bell pair on a common referee wire costs $1/2$ in operator norm. The two endpoint challenges cost $1/4$ since their decoders act on opposite players and both coordinates change. Keeping only one competing pair for the other overlaps gives the comparison matrix in Section 1.2 of the [compatibility paper](paper/compatibility.pdf). Its characteristic polynomial is $(t-2)(t-3)(t^2-11t+14)$ after scaling by four. The factor of sixteen in the final value includes averaging the four challenges.

## Public advances

[Chucheng Xiang's archive at 3541eb8](https://github.com/xccElephant/two-copy-cloning-game-bounds/tree/3541eb8b5284453a513f0458ed928123c3b41729) gives the same cubic used here and the four commutations for that circuit. The from-scratch replay reconstructed the state, verified all four commuting pairs and computed its exact success probability. The smaller upper certificate passed with zero residual words and bound $14402843421928886609/25000000000000000000$. For Xiang's larger certificate we checked positivity and independently recomputed the word expansion by grouping signed permutation orbits. The constant was $5755757881/10^{10}$. The absolute residual was $94163/(2\cdot 10^9)$ over 14,237 nonzero orbits, giving exactly $719528587/1250000000$.

```sh
python3 -IB scripts/verify_lower_bound.py --solve-from-scratch
python3 -IB scripts/verify_nc_sos.py certificates/cert_nc_sos_T2.json.gz
python3 -IB scripts/verify_nc_sos.py certificates/cert_nc_sos_T3_P01_SameCoord.json.gz
```

[Ronak Patel's archive at 36b65a8](https://github.com/ronak14p/two-copy-quantum-cloning-bound/tree/36b65a8decb1df7f700eb9398b5e58298096cb21) gives its own permutation strategy. The exact replay, run from its `verifier` directory with NumPy, gave 3,892 words, 962 columns and the following totals.

```text
constant            36822951782632602931138688
absolute residual   47848990226679566976
upper               143839842311026678166819/250000000000000000000000
```

Run `python3 -B verify.py` in that directory. The replay included the Bell expansion, 256 Pauli products and the rotation quadrature. The local strategy check independently implements the ten active rows in Patel's construction. Neither external upper certificate is an input to the Gram proof here.

## Additional public proofs and attribution

A second search turned up earlier notes on the same problem. We corrected the comparison and attribution after the first release. Four pinned notes by Magicalliuning are particularly relevant.

- [Exact values under Bell commutation and one-sided partial swaps](https://gist.github.com/Magicalliuning/aea098e66946a274e83fe2e06cb9a87a/5e35bb21874f85697d043c28662714644106d32d) proves the same sharp value under the four commutations by decomposing the two mixed accepted vectors according to the standard Bell tests. It also gives a state-dependent estimate and an optimum for a partial-swap family. The three supplied TypeScript checks passed. Our proof uses a resolvent and a different decomposition. It also treats low ranks and gives the sharp value for trivial private registers in this class.
- [Unrestricted upper bound](https://gist.github.com/Magicalliuning/2e888413f2180e41f4529c9c96f147dc/481af588ebe3726710d0e48082cae8b3b1624d73) reports $920393097004245344/1600000000000000000=0.57524568562765334$. It uses joint variations of gates and accepted vectors along a maximizing sequence. We checked the analytic variational conditions and verified the pinned hashes of the base and focus matrices. Fraction-free elimination gave positive leading principal minors in all 38 blocks (738 and 1,016 minors). The public API truncated the checker for the remaining coefficient expansion. Positivity alone does not certify the reported number.
- [The exact one-player overlap region](https://gist.github.com/Magicalliuning/07934432379ae86d8ad68889e83bc37a/d2d8e202d38cfe2b7b247395af8b6a5ff2d32aa6) supplies the angle estimate and the scalar inequality used in Section 5 of [Fixing one player](paper/fixed.pdf). Its TypeScript checks passed, including the example at maximal mixed overlap. The paper here derives a narrower necessary interval for strategies reaching the cubic score, then bounds each commutator on both occupied directions.
- [Binary readout on one occupied player space](https://gist.github.com/Magicalliuning/8ddec46735b6663f0c617a4e298cca38/b6681c494f52cb47ac0bd0fc6f897e7fecd3debf) gives another sufficient condition for the cubic value. It credits skippyssk, [board entry 1805927](https://lefttosolve.com/api/desk/board?problem=exact-two-copy-quantum-cloning-game&since=1805926), for the earlier three-cycle construction. The first two notes credit npnelson for the one-sided dual (2392416) and signed word and stationarity methods (2393365, 2395153, 2397566). These board attributions are taken from the linked notes.

For the first note run `node --experimental-strip-types bell-check.ts`, then the same command with `bell-identity.ts` and `verify.ts`. The second note calls for `node --experimental-strip-types verify.ts base` followed by `node --experimental-strip-types verify.ts focus` and the separate `bareiss.ts` check. The intermediate split certificate is optional for the strongest bound. We used the two corresponding inputs for the last check.

## Search for a resolution

On 12 December 2026 we checked the [QIQCOP statement](https://qiqc-op.com/problem/op_f92f25883c32f923/) and its [progress issue](https://github.com/Naixu-Guo/quantum-open-problems/issues/186), the [Left to Solve entry](https://lefttosolve.com/physics/p/exact-two-copy-quantum-cloning-game), public papers and proof repositories, and the branches and pull requests of [open-physics](https://github.com/nazeeh111/open-physics). The matching changes in [217986](https://github.com/lefttosolve2/open-math-agents/pull/217986), [239977](https://github.com/lefttosolve2/open-math-agents/pull/239977), [241894](https://github.com/lefttosolve2/open-math-agents/pull/241894) and [250459](https://github.com/lefttosolve2/open-math-agents/pull/250459) contained problem statements with proof placeholders. The [formalization of 2608.00930](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2608.00930) covers the published bounds. We found no matching proof of an exact unrestricted value.

## Address restrictions

[Magicalliuning’s one-sided completion result](https://gist.github.com/Magicalliuning/aee0f0595c0c17f6eb775f7a24097814/ed49ac243b3f9c49b7384c18d6ebc8341df4125a), [private rotations](https://gist.github.com/Magicalliuning/b10f18f107739efc5a1bb1c854c0f269/ebfbe92770068da049fbdd01160b7a5bb9eb3ed3) and [four controlled private unitaries](https://gist.github.com/Magicalliuning/a03842c4a338c133f4efd082cda414ac/0a4a96c7c12c260d813e408bca076b2b5e10d82c) concern specific pairs of gates on one side. The [two-endpoint dual](https://gist.github.com/Magicalliuning/cf147fe4dd9f61a46b8d045be4decb11/ec7bde3858ae055a40c5692eb03110ec8f2b2adf) covers arbitrary fixed gates, leaving a feasibility problem. [Block permutations](paper/blocks.pdf) allows unrelated address tables but uses exact transport on both players. These conditions have different scopes. The local estimate and integer matrix checks here do not take the one-sided estimates as assumptions.

## Later estimates and the present certificates

The [variational proof](paper/variational.pdf) rederives the gate and input variations, uses four three-letter families from the upper-bound note and checks its own integer factors. It adds projected squares, more directions and 250 further word families. Its input-cost argument removes the need to take any earlier upper certificate as a premise. [Verification data](certificate/README.md) include the main calculation and the finite-rotation cross-check.

Magicalliuning also studied [second-order perturbations](https://gist.github.com/Magicalliuning/5e56bf9c4bf4b1dd5e160c8f0f5b702e/b778a0fa2a27c2890afec2c9076d01904e58e1a9), [local optimality for one private qubit](https://gist.github.com/Magicalliuning/8c446dc66b8d796b4d200704fd1c5ef2/a264c9a57298a4bf369b379a4344c38981fbc967) and [a fourth-order error estimate](https://gist.github.com/Magicalliuning/347ca45c9397d6623a8f9017a664da04/d03fcacd83c6175a1944488fc156e2a9a0ad6b78) near particular gate pairs. The estimate in the block-permutation paper is quadratic around any pair in its specified two-player class. The newer local results are comparisons only.

## December 14 follow-up

A fresh title and statement search found no proof of the unrestricted value. We checked both the main branch and the merged [interval update](https://github.com/nazeeh111/open-physics/pull/1) in the other public branch, the paper and problem records, recent proof notes and the additional submission [279130](https://github.com/lefttosolve2/open-math-agents/pull/279130). Its submitted Lean file at commit `7f3e43b505c61b965373fd7f618570b1bc3ba221` left both the answer and the proof as placeholders. We extracted the definitions from lines 27–113 of that source, verified the file digest and proved equality of its score set with ours by definitional equality. The [comparison instructions](lean/README.md#matching-the-public-statement) reproduce the Lean check against the pinned revision. We did not use either incomplete declaration. The public Left to Solve board itself could not be read directly from this environment. Credits for specific entries on that board are given through the cited public notes.

- [Liuning Peng, Part I](https://gist.github.com/Magicalliuning/28211756c03542eebc6b8e23901d25bd/76541d0f6a5e6ad46741d84b0cae5708807e4e99) studies the single-gate inequality and proves a rank-one bound. [Part II](https://gist.github.com/Magicalliuning/29210fab6a9801e6073ca78e8009239e/fe6cbe8d42b3f664302b8d4e69003bb85fac1c15) gives the reduction from the four complex inverse responses. The antecedent of the last theorem still requires coercivity for general symmetric matrices. Section 2 of [Schmidt spectra](paper/schmidt.pdf) rederives the reduction, including the conjugations on the right and the four auxiliary labels. We checked the algebra separately. We do not count Peng's reported kernel runs in our own Lean coverage.
- Peng's [one-coordinate result](https://gist.github.com/Magicalliuning/ce6b6d1d01c665b83ccfc2c2407f1554/5e3a1f9a38d622e0c533b9dcb300cae9a18e08cc) uses a weaker hypothesis than commutation of the four full Bell tests. Both mixed insertions at just one position must have orthogonal identity and traceless Pauli ranges on occupied columns. We checked the source digests and ran both TypeScript checks. This does not imply that an unrestricted maximizer has that property.
- Peng also treats a [uniform neighborhood of the amplified example](https://gist.github.com/Magicalliuning/afd024fd2f3d2abec8305a1c1331afad/dc43766e50eacdbd1d322b3412367357d83b2ac0) and a [fixed-player dual](https://gist.github.com/Magicalliuning/cf147fe4dd9f61a46b8d045be4decb11/ec7bde3858ae055a40c5692eb03110ec8f2b2adf). The neighborhood theorem is local. The matrix variables of Proposition 4.1 here refer to four real settings produced by the new equivalence.

The integer data, independent reductions and a dyadic rectangular example are pinned at [470a8d2](https://github.com/nazeeh111/open-physics/tree/470a8d2eff75096115568d71a7966e8531095df0/problems/two-copy-cloning/checks). The linked directory also holds earlier checks. Use `schmidt.py` without arguments to check both digests and all printed margins, then `schmidt_cross.py` and `array_example.py`.

## Polynomial tests

Peng’s [weighted squares and algebra criterion](https://gist.github.com/Magicalliuning/5d178381f996a413958f7b207901df0a/359ca931a4c5d167a4e7a0e20cbfb12462d52cc8) separates a linear test from an algebra condition for the original private rows. The [polynomial matrix bounds](paper/prices.pdf) use the different generators of the four-setting problem. They give exact finite tests for every degree, a commuting limit and an obstruction for degree two. The limiting construction is related to the [Navascués–Pironio–Acín hierarchy](https://arxiv.org/abs/0803.4290). It uses a cyclic subspace for each setting and a doubled space for the four orthogonal maps.

The transfer uses the [variational paper at revision 53dcb9b](https://github.com/nazeeh111/open-physics/blob/53dcb9b995eac94a48759bdf13fda14748d82fff/problems/two-copy-cloning/paper/variational.pdf). It replaces exact eigenvectors at the norm by approximate eigenvectors on Hilbert space. The new integer example and two independent checks are pinned at [3a07785](https://github.com/nazeeh111/open-physics/tree/3a077859f6a2681451a2211422a0a8a192eba69a/problems/two-copy-cloning/checks). An independent audit changed the Fourier shift in the second-order condition and found that 2,304 of the 16,384 ordered comparisons failed. The direct Bell-lift check tests all output sectors.

## Centered Schmidt moments

The [extended spectrum paper](paper/schmidt.pdf) retains the earlier proof for equal entries and ratio $28/25$. Sections 6–8 add two weighted moment calculations, a choice of scale for the two mixed directions and a bound on each prefix of the Schmidt list. The [integer factors and both checkers](https://github.com/nazeeh111/open-physics/tree/2164ed732b66e1b2a817ab64fe328e35bc4cdea6/problems/two-copy-cloning/checks) use Peng's single-gate reduction through Sections 2–3. A rank-one hypothesis on Peng's symmetric matrix and a rank-one hypothesis on each of the two original mixed vectors concern different matrices. The latter case allows the two norms to be arbitrary.

In a separate check, the formula for each reshuffled block agreed exactly with a direct vector Gram on rank-three inputs with enlarged output spaces. Reversing the two degrees broke the check. A second review used complex gates with coupled coordinates and tested the comparison for signed coefficients, including missing singular directions. Both reviews checked the numerical margins of Theorem 8.1 independently.

## The strict comparison with 23/40

We checked the [QIQCOP problem](https://qiqc-op.com/problem/op_f92f25883c32f923/), the public [Left to Solve description](https://lefttosolve.com/physics/p/exact-two-copy-quantum-cloning-game), recent gists and public proof repositories again on December 14. The [NLQC parallel theorem](https://github.com/fspeelman/NLQC-Lean/blob/95d94261b410e87e6691b2bf0b7f5463bd2f0bdb/NLQC/Papers/EscolaFarrasQuantumCloning/Parallel.lean) gives $(3/4)^m$ and $(1/2+1/(2\sqrt2))^m$ as bounds for the Bell game. The two-round improvement for a preparation test in [the accompanying notes](https://github.com/fspeelman/NLQC-Lean/blob/95d94261b410e87e6691b2bf0b7f5463bd2f0bdb/docs/sources/EscolaFarrasQuantumCloning.md) uses a different test.

The [57-orbit bound](https://github.com/nazeeh111/open-physics/tree/53dcb9b995eac94a48759bdf13fda14748d82fff/problems/two-copy-cloning) was $0.57508300402410648678633992625$. The next calculation used 173 orbits and grouped input increments by source before applying Cauchy–Schwarz. The [data and verifiers](https://github.com/nazeeh111/open-physics/tree/f13965721566f73b5500af8190bf374056e1b980/problems/two-copy-cloning) give $0.5749500014697400826842006797$. The executable [comparison tool](checks/interval.py) keeps the interface from the earlier interval update and resolved $23/40$ strictly with these data.

The [formal channel argument](https://github.com/nazeeh111/open-physics/tree/ceeedaa49a1eb8732459bff580c143b7bb85a5ec/problems/two-copy-cloning/lean) treats complete positivity on every finite extension. It proves that the reversible model and the general channel game have the same set of scores. The upper bound at $23/40$ uses the written variational argument and the external arithmetic checks.

## Three questions

A further check on 14 December matched the two-copy game by its statement in [PR 295158](https://github.com/lefttosolve2/open-math-agents/pull/295158). At revision `e5b6e194d3c90b5e1efa84235a2bf73d4d8b75ab`, both `exactValue` and the theorem `statement` have proof placeholders. We found no exact unrestricted value on either public branch of open-physics. The earlier [interval branch](https://github.com/nazeeh111/open-physics/tree/b5c0c8484310c4bd7384cab49ad54afcc71c25d2/problems/two-copy-cloning) had a wider interval.

The first three-question draft undercredited [Liuning Peng’s 12 December note](https://gist.github.com/Magicalliuning/07934432379ae86d8ad68889e83bc37a/d2d8e202d38cfe2b7b247395af8b6a5ff2d32aa6) in the comparison with four uniform questions. Its Section 4 already gives the qubit scalar optimum $(4+r)/16$ for $r>2$, $r^3-r^2-20r-12=0$. It also contains the ray-angle comparison, qubit Bell pairings and a third decoding direction. We rechecked revision `d2d8e20` by comparing the three files with the earlier download and running the unmodified TypeScript checks under Node 24.14. The output agreed byte for byte with the supplied verification. The revised [Sections 4 and 5](paper/faces.pdf#page=6) give the complex overlap condition, the common decoder construction for lists, and an explicit Gram matrix separating full triple realizability from the scalar constraints. The two relaxations agree on the uniform objective.

The [three-question paper](paper/faces.pdf) uses the Gram method of Naig and Fenner. Its sharp weighted result concerns distributions with at least one probability zero. The [stronger uniform certificate](https://github.com/nazeeh111/open-physics/tree/b4bcba3a18113888abb1ed5f4261f9fa11dcac9d/problems/two-copy-cloning) is used only to compare the value of a four-question relaxation with the value of the game.

## Signed incidence matrices

[Peterson and Sinclair](https://arxiv.org/abs/0910.3958v2) describe the Gaussian action of an orthogonal group. [Watrous, Chapter 4](https://cs.uwaterloo.ca/~watrous/TQI/TQI.4.pdf) gives the Birkhoff–von Neumann theorem used in the finite discretization. [Barvinok](https://arxiv.org/abs/math/0510612) approximates orthogonal matrices with matrix-weighted permutations. [Bowen, Chapman, Lubotzky and Vidick](https://arxiv.org/abs/2408.00110) relate permutations and nonlocal games using an antisymmetric subspace. In [our construction](paper/permutations.pdf), enlarging the space and averaging with scalar weights allows a common embedding and fixed decoding map for ordinary permutations. The cubic strategy in Section 5 comes from the sources credited above.

We rechecked the two public branches of this repository, the [QIQCOP entry](https://qiqc-op.com/problem/op_f92f25883c32f923/), arXiv, the prior public verifiers and the titles of the public proof submissions by 14 December (New York time). We found no matching resolution of the four-question case. This search is limited to material accessible to us.

## Single failures and the Schmidt lists

[Liuning Peng’s transfer estimate](https://gist.github.com/Magicalliuning/5a684f7734c7ba735bf648c7bcc5634c/2c41654d395b51a5da307f1cd5a14ad113cee49f) bounds the qubit excess by $35m/16+m^{3/4}/2$. It already gives the cubic result when there are no single failures. We compared the pinned files with the latest public bytes of the same revision, checked both SHA-256 manifests and ran the original TypeScript checks for the estimate and the recorded-reference comparison. Both outputs agreed byte for byte. Peng's [signed-cut obstruction](https://gist.github.com/Magicalliuning/1541b3841057bb9bd88ae736af32ccda/04c08e2ceb6bac1de035c5303f0eaa2454532e4e) explains why one must take care with the squared difference between the transfer arrays.

The [linear estimate](paper/failures.pdf) uses that difference in the [single-gate formulation](https://gist.github.com/Magicalliuning/29210fab6a9801e6073ca78e8009239e/fe6cbe8d42b3f664302b8d4e69003bb85fac1c15). A positive semidefinite kernel weights pairs of Schmidt coefficients. This gives a term $7m/4$ in every local Bell dimension. The higher-dimensional permutation extends the idea of the qubit strategy. The comparison of the simultaneous-pass and simultaneous-failure lists uses no assumption of a prescribed reference with private labels. See also Peng's [support rigidity](https://gist.github.com/Magicalliuning/10123a36c0713a140e591285ab7982c4/fc4f7e79a44f43f6b485811c1d7e7b1df27e925a) and [equality on recorded vectors](https://gist.github.com/Magicalliuning/75573f55d4bc773cfbb3c6673286009b/1e22b2b1df3b4edbf82d302b211c921cb11aac64).

A 15 December check of the public branches, arXiv, QIQCOP and the recent public proof submissions found no matching unrestricted solution. We compared titles and statements. The cloning changes in the earlier upgrade branch are included in the main line. The other recently active branch concerns battery locality.

## What produces a private record

In [Rigidity of the support bound and an exact restricted cloning value](https://gist.github.com/Magicalliuning/10123a36c0713a140e591285ab7982c4/fc4f7e79a44f43f6b485811c1d7e7b1df27e925a), Liuning Peng characterizes the references saturating two comparisons in terms of coherent private labels. His subsequent [best-response theorem](https://gist.github.com/Magicalliuning/75573f55d4bc773cfbb3c6673286009b/1e22b2b1df3b4edbf82d302b211c921cb11aac64) assumes a recorded witness with full private support and concludes that one player already forces the cubic bound. Our [first theorem](paper/records.pdf#page=2) obtains the recorded form to a dimension-independent error from the two measured defects. It does not require the local supports in the given spaces to be full. We make no assertion of a best-response theorem on unused private directions.

The estimate for many sequential steps uses the argument of [Gao](https://arxiv.org/abs/1410.5688v2) and [O’Donnell and Venkateswaran](https://doi.org/10.1137/1.9781611977066.25). The new part of the measurement construction is the identification of the private effects from the two crossed decompositions, with a bound on the sum over earlier scales.

## Rechecking from the two endpoints

[Rechecking the endpoints in two-copy quantum cloning](paper/retest.pdf) uses the reverse order to the [single-failure estimate](paper/failures.pdf). The latter enters one direction of the stability comparison. The proof uses the same attaining construction. Liuning Peng's [support comparison](https://gist.github.com/Magicalliuning/7669429e67d3021272fc80865e96d093/f40f0ca8726fd380470dd5768d544b4c26272095) and [inverse moments across two filters](https://gist.github.com/Magicalliuning/6165c2d74a5c71f69370b5c4d967ca99/cc37507b67b7a165ffc74d846ce17184440d4328) study transfers at one position with conditions on reference and residual vectors. The endpoint comparison starts with arbitrary accepted endpoint vectors, retains disagreement between the two transfers, and uses the identity $d^2CMJCTJ=CTMJ$ in the notation of its Section 2.

The [complex checks](checks/retest.py) compare the two orders, the exact completed squares and the upper estimate on unequal local systems and on common attaining inputs for $d=2,3,4,5$. They use floating point arithmetic. [Retest.lean](lean/Cloning/Retest.lean) verifies the identity for matrix units over a semiring, with the scaling removed. It checks projection, inner product and scalar estimates separately. The full game applications are written proofs.

The 15 December search included the three branches of this repository, the original paper and QIQCOP listing, new public notes, and the Left to Solve statement repositories. The updated [statement pull request](https://github.com/lefttosolve2/open-math-agents/pull/279130) still left the value and proof as placeholders. The unrestricted value remains open in the sources checked.

## Two more notes of 15 December

In [A unit coefficient for single Bell failures in two-copy quantum cloning](https://gist.github.com/Magicalliuning/b2160c09edb9c4d16c761066b38007fa/92d88c2d2efa1e4300b1d23dd72140d803907c0e), Liuning Peng uses the same single-failure mass as [the linear bound](paper/failures.pdf) and improves the coefficient $7/4$ to $(80d+206)/(183d)$. This equals one for qubits. The proof replaces the kernel by an eighth power of a Gram kernel and averages the spectral threshold with distribution function $3x^2-2x^3$. The cut can be chosen at any positive threshold, since the polar map there is isometric. The two orientations account for the factor $1/2$ in the mass across a cut. The polynomial inequalities in Sections 3 and 5 were checked using the author's exact script. It reported fourteen successful subtriangles and zero unresolved ones. The coefficient in the mixed comparison is divided by four on passing to the accepted-vector quotient. This leaves the unrestricted value open.

Peng’s [orthogonal records, finite column extraction and common readout bounds](https://gist.github.com/Magicalliuning/6eb2648f9a98ad7685f20b8d3f5d8a23/436806d614ac7bf3075c7164477faf4c959852d1) contain a second reduction in [Note 7](https://gist.github.com/Magicalliuning/6eb2648f9a98ad7685f20b8d3f5d8a23/436806d614ac7bf3075c7164477faf4c959852d1#file-note07-md), based on the [four-setting equivalence](paper/schmidt.pdf#page=4). Each group of four vectors has pairwise orthogonal local supports on each side. The two bases have change-of-basis entries $\pm 1/2$. In particular, the difference of the two endpoint contractions carries the factor $4/(s^2-1)$ when the contractions are in record coordinates. Both auxiliary indices must be kept in the same order. The initial reduction and its normalization were checked separately from the further restricted estimates. Both archived distributions were checked against the author's SHA-256 lists. A new check of the public listing and repository branches on 16 December found no claimed exact solution for the unrestricted game.

## Orthogonal records and fixed measurements

The 16 December check of the paper, the QIQCOP statement, public notes and the repository branches found no settlement. We used [Liuning Peng’s 15 December reduction](https://gist.github.com/Magicalliuning/6eb2648f9a98ad7685f20b8d3f5d8a23/436806d614ac7bf3075c7164477faf4c959852d1#file-note07-md) from the four-setting problem to the two lists of orthogonal records. [Note 09, Section 4](https://gist.github.com/Magicalliuning/6eb2648f9a98ad7685f20b8d3f5d8a23/436806d614ac7bf3075c7164477faf4c959852d1#file-note09-md) gives the contact example and a different sufficient condition involving the record supports after splitting them. Our [neighborhood theorem](paper/neighborhood.pdf) uses proximity of the two measurement triples on just one side. It controls an operator-norm neighborhood in this equivalent optimization. The [earlier gate neighborhood](https://gist.github.com/Magicalliuning/8c446dc66b8d796b4d200704fd1c5ef2/a264c9a57298a4bf369b379a4344c38981fbc967) was centered on a pair of physical gates.

For a fixed pair of measurements on Alice’s side, [Proposition 5.1 and Corollary 5.2](paper/neighborhood.pdf#page=11) give a Gram formulation and a quantitative loss. The rank argument is the standard extreme-point estimate of [Pataki](https://doi.org/10.1287/moor.23.2.339). Both integer verifiers below are standalone. The first constructs the degree-four matrix polynomial in a three-dimensional coordinate system. The second works in the four original coordinates, uses two auxiliary copies, takes Taylor coefficients and completes squares in reverse order. Reversing the sign of the $-3/8$ correction in each calculation caused both tests to fail.

~~~sh
python3 -IB checks/neighborhood.py
python3 -IB checks/neighborhood_cross.py
~~~

[Neighborhood.lean](lean/Cloning/Neighborhood.lean) verifies specific analytic and scalar steps. The finite matrices and the entire neighborhood proof are outside this formal coverage.

## The comparison with 0.5749

The [173-orbit paper](https://github.com/nazeeh111/open-physics/blob/b4bcba3a18113888abb1ed5f4261f9fa11dcac9d/problems/two-copy-cloning/paper/variational.pdf) left $0.5749$ unresolved. The [254-orbit revision](paper/variational.pdf) uses the same joint variation method of Liuning Peng, who credits npnelson, and adds a bound on branch norms from the [three-question inequality](paper/faces.pdf). Both expansions of the [pinned data](https://github.com/nazeeh111/open-physics/tree/da56802ac3aaacacf7d3c172c458b8792e2cb4fc/problems/two-copy-cloning) gave the same 345,296 signed coefficients. Independent eliminations gave
$91983948513304816060781332261/(16\cdot10^{28})$
and
$91983948518116458539118338701/(16\cdot10^{28})$.
Both are strictly below $0.5749$. [Replay details](certificate/replay.txt) include the hashes, input cost, residuals and the pivot counts. The [eight comparisons](checks/interval-example.json) include two rational queries less than $10^{-41}$ from the cubic score. The better of these two upper bounds exceeds the attainable score by more than $0.00008452200252463249$.

## Positions, signs and compression

In the [four-setting criterion](paper/schmidt.pdf) based on [Peng’s reduction](https://gist.github.com/Magicalliuning/29210fab6a9801e6073ca78e8009239e/fe6cbe8d42b3f664302b8d4e69003bb85fac1c15), a label is a position in a four-element group together with a sign. Fixing a position still allows both signs. A position is distinct from a qubit index in the original game. [Peng’s result on a binary readout](https://gist.github.com/Magicalliuning/8ddec46735b6663f0c617a4e298cca38/b6681c494f52cb47ac0bd0fc6f897e7fecd3debf) concerns the occupied support in the gate formulation. The [prior planar example](ROUTES.md#a-loss-from-omitting-the-label-condition) showed the cost of ignoring the matching relation in the array.

[Theorems 1.1 and 5.1](paper/matching.pdf) determine the exact threshold with either player’s position fixed for three choices of the mismatch weight. At the cubic comparison the smallest sufficient weight in this class is $0.09067088922997\ldots$. The proof uses the simultaneous transpose identity and joint vectors with a shifted setting. Both matrix calculations were rechecked by independent assemblies. Altering the character on the shift in either assembly caused rejection, as did changing the first printed coefficient from 2319501 to 6319501.

[Peng’s Notes 09, 14, 16 and 33](https://gist.github.com/Magicalliuning/6eb2648f9a98ad7685f20b8d3f5d8a23/436806d614ac7bf3075c7164477faf4c959852d1) give examples, a support criterion and the comparison with a resolvent. [Theorem 7.1](paper/matching.pdf#page=18) uses two local norm inequalities with no sign condition. The example proves sharpness of the leading coefficient and vanishes on the extra term. [Theorem 6.1](paper/matching.pdf#page=16) concerns position projections applied to the state. Equal frequencies alone can occur at equality.

## Residual comparison and status on 17 December 2026

[Residual bounds](paper/charges.pdf) uses the same signed coefficients, with a sharper comparison for mixed-to-endpoint terms, mixed-to-mixed terms, and the input increments. The earlier variational proof and the signed word method of Liuning Peng, who credits npnelson, supply the starting identity. The calculation changes neither the solution of Xiang and Patel for the lower bound nor the attribution to skippyssk for the earlier three-cycle construction. Both implementations in this project are internal checks.

The [main and finite-rotation replays](certificate/README.md#residual-bounds) give upper bounds strictly below $0.57489967225$ and $0.57489967227$, respectively. [The comparison record](checks/interval-example.json) shows how much uncertainty remains. The exact value is open. A new [Physics Commons proposal](https://github.com/OpenRSI-Foundation/physics-commons/issues/1795) asks the same question. The follow-up there concerns the earlier certified interval. The [QIQCOP entry](https://qiqc-op.com/problem/op_f92f25883c32f923/) still lists the problem as unsolved. Searches by statement and title, including the public proof requests, the public notes and the branches of this repository, turned up no proof of the exact unrestricted value.

## A common binary readout with unequal question probabilities

[Two referee directions and a local coherence test in two-copy quantum cloning](https://gist.github.com/Magicalliuning/6e431ea50b08f452d76dfe0b54ce89a4/24e27e1f79dd48cacd8352aa71fbbbbe0ec75b23) contains the signed identity used in the perturbation argument. In [Two-copy quantum cloning with a binary readout on just one occupied player space](https://gist.github.com/Magicalliuning/8ddec46735b6663f0c617a4e298cca38/b6681c494f52cb47ac0bd0fc6f897e7fecd3debf), Liuning Peng uses that identity to bound the uniform endpoint-optimized excess by $2\,700\,000\,000$ times a single player's readout error. The same note supplies the linear space used to describe equality and the polar correction on the occupied supports. The construction credited there to skippyssk is also related to the strategies of Xiang and Patel.

[The weighted argument](paper/cyclic.pdf) folds the mixed columns into three rows. It uses both players' readouts and solves for the value as the weights vary. At uniform questions it bounds a larger excess, obtained by dropping the cost for unequal endpoint sums, by $21\,000\,000(D_A+D_B)$. A bound using one error can still be stronger if the errors are very different. These are error masses with the normalization of the unscaled mixed rows in Peng's note. The [integer checks](https://github.com/nazeeh111/open-physics/tree/1c06f02eac3ec124352e1122b0ab0b2dd344e9d7/problems/two-copy-cloning/checks) use a quadratic identity on a closed parameter interval. Two implementations and a separate examination of the derivation are part of this work. They do not represent outside peer review.

The [Physics Commons intake thread](https://github.com/OpenRSI-Foundation/physics-commons/issues/1795#issuecomment-7795423572) accepted the question as PC-90170. This records its admission to the problem list. The thread supplied no unrestricted solution in the 17 December check.
