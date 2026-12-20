
# Review decisions for the three-point paper

The [first mathematical review](one-triple-original.md) concerns the initial argument. The [second review](one-triple-return.md) covers the [complete 21-page manuscript](https://github.com/nazeeh111/yang-mills-existence-mass-gap/blob/08f0e4ae122d679f8dd7dd091a36f4a67cfca635/paper/one-triple.tex) at the source hash in the report. The [publication edition](../../paper/one-triple.tex) preserves the entire mathematical text and bibliography byte for byte. The [comparison](../publication.md) describes the revised closing note. Both are internal Codex reviews. The packet and source identifiers allow the versions to be distinguished. The initial line numbers in the first report are historical.

## Corrections and scope

* **Time ordering.** Section 6 now places the first spatial argument at the earlier Euclidean time. In the ordered slab product this argument supplies the bra. The common factor $(-i)^3$ multiplies every term. Reversing the placements can conjugate only the amplitudes in a complex linear combination. We checked the [slab action](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OS/Slabs.lean#L101-L109) and the [ordered recursion](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Fields/Tall.lean#L42-L45). The first control evaluates the corrected orientation directly. The reviewer's earlier control tests the reversed orientation and its reality requirement.
* **Possible cancellations.** The uniform offset bound and the compact-distribution moment lemma give an exact lower edge even for signed matrix elements. Taking a root at an arbitrary fixed offset or replacing the limsup by a limit can lose information. The deterministic schedule in Proposition 5.6 avoids a generic choice. The diagonal assertion in Proposition 5.9 uses weak convergence on the vacuum and does not assume norm convergence there.
* **Common support.** A missing pair is tested in the Hilbert space of the averaged vacuum measure. The three contractions transform together. Only the resulting exclusion for the positive two-point measure is passed to each character by continuity and full support. The second charge test uses all compact words in that character.
* **Quantitative statement.** The numerical coefficient in Corollary 5.4 includes a geometric constant from the common analytic neighborhood. There is no effective numerical Wilson threshold in this argument.

## Reproduction from the problem directory

~~~sh
python3 -IB verify.py --inventory-only
python3 -ISB one_triple_check.py
python3 -ISB one_triple_audit.py
python3 -IB paper/build.py --match one-triple
cd lean
lake build OneTriple
lake env lean -DwarningAsError=true OneTriple.lean
~~~

The byte comparison uses the recorded TeX Live 2026 environment. The pinned Lean toolchain and dependencies are described in the [Lean instructions](../../lean/README.md). The [first control](../../one_triple_check.py) evaluates finite ordered products, joint Fourier projections, signed moment recovery, endpoint geometry and normalization. The [independent control](../../one_triple_audit.py) includes angular and spectral comparisons and three $SU(2)$ neighborhoods with 44 links each. Neither samples the continuum trajectory. The [Lean file](../../lean/OneTriple.lean) formalizes nine scalar implications and identities. The [earlier identity theorem check](../../lean/NullPairs.lean) assumes a common extension to the two parameter curves.

No control verifies the analytic continuation domains, dense-family attachment, existence construction or missing interacting rate. For the full inventory and negative log tests see the [verification record](../README.md).
