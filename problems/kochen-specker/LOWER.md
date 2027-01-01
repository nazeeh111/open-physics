# An independent exclusion through 25 rays

**Computer-assisted theorem.** Let $V$ be a set of at most 25 distinct real rays in dimension three. It is possible to mark exactly one ray in each orthogonal triple of $V$ without marking any orthogonal pair.

Here a ray means a line through the origin. Changing the sign or length of a chosen representative does not change the ray. The use of *all* pairs matters, including pairs whose unique common perpendicular is absent.

## Logic of the proof

Suppose there were a counterexample, taking one with the fewest rays. Each ray belongs to a basis and has at least three perpendicular neighbours. The orthogonality graph has no four-cycle, since two different lines determine a unique common perpendicular.

1. [A geometric argument](TEN.md) rules out ten or fewer bases. Its three area estimates have [two exact calculations](AREAS.md). The conclusion holds even if some other triples need no mark.
2. List just the bases. The [counting proof](CENSUS.md) verifies that the connected lists are complete and distinct by comparing two counts of **labelled** extensions. It then forms all unordered multisets of components. There is no arrangement with at least eleven bases on fewer than 17 rays.
3. For each such list recover the missing perpendicular pairs by cases. The [edge-completion checker](COVER.md) follows a trace. For instance, if a proposed marking works on the current edges, every counterexample extending that graph must add an edge joining two marks. Taking the first such edge, in order, accounts for every possibility. A geometric contradiction on a partial graph is used only if additional edges cannot repair it.
4. In the 25-ray layer with eleven bases, 147 complete starting arrangements have [separate SAT proofs](CUBES.md). Their identities are reconstructed from the trace. The solver-free Python reader rebuilds the clauses from the triples, checks all given symmetries, checks all geometric blocks and proves the final empty clause by reverse unit propagation. Its use of the [five-missed-bases theorem](EQUATOR.md) rests on the geometric [four-base calculation](POLE.md), independent of this enumeration.
5. Two residual graphs require additional algebra. Both have [integer product certificates](GEOMETRY.md), verified against the actual emitted edge masks. The corresponding one-based rows of the combined 15-to-20 layer are 3,521,748 and 7,960,443. They have 15 and 17 bases respectively.

This is an independent search in the sense that none of these five steps relies on the result of a previous small-set enumeration or the validity of an external obstruction library. It uses ideas from the cited searches. The code, the reasoning in the component proofs and correct execution on the identified inputs remain part of the trusted base.

## Coverage

The unit in this table is an arrangement of triples, before any optional pairs are considered. The table counts only those rows left for the completion proof.

| Rays | Bases | Arrangements |
|---:|---:|---:|
|17–24|at least 11|2,193,241|
|25|11|945|
|25|12|18,337|
|25|13|199,433|
|25|14|1,227,675|
|25|15–20|8,450,966|
|**Total**||**12,090,597**|

The [combined record](CHECKS.md#check-lower25) covers 434,715,950 trace words. The 147 SAT proofs include [2,870,237 checked steps](CHECKS.md#check-syntax) and 59 geometric clauses. Every deferred root has [a verified proof with no outstanding geometric case](CHECKS.md#check-cubes25b11). The 12-basis layer uses 16 parts. Its first part has 1,147 roots and every other part has 1,146.

The independent replay was executed in parts. The final command checked the saved execution records and their links to the files, reran the short deferred trace and checked both algebraic leaves. The [mass test](CHECKS.md#check-bound26) runs one order higher than required, through 26, and uses the same [inventory](cert/basis26.sha256) as the completion reader. This extra order certifies the basis arrangements there. Completion on 26 rays is a separate obligation.

## Reproducibility

The commands below assume a 64-bit little-endian machine with Python 3, a C++17 compiler supporting 128-bit integers and zlib. Use assertions throughout. On Linux, add `-lcrypto` to the two compile commands for the inventory-bound readers. The SAT solver and algebra search packages are unnecessary for checking.

Start with the [census instructions](CENSUS.md#replay) to regenerate or verify the binary inputs. Follow [the area calculations](AREAS.md), [the pole calculation](POLE.md), and [the equatorial extension](EQUATOR.md) for the mathematical prerequisites. The combined reader below covers all graph and SAT proofs. A fresh run can take hours.

~~~sh
c++ -std=c++17 -O3 tools/mass.cpp -o scratch/boundmass
c++ -std=c++17 -O3 tools/cover.cpp -lz -o scratch/boundread
c++ -std=c++17 -O3 tools/syntax.cpp -lz -o scratch/syntax
python3 -B tools/index.py 26
python3 -B tools/lower.py --through 25
scratch/syntax cert/cubes/n25b11/r*.gz
python3 -B tools/check.py --upper
~~~

On the original machine, `python3 -B tools/lower.py --receipts` instead checks the previous run records. It relies on those records. It does not re-execute every proof. The numerical tables in this note are summaries of those executions. The executable which combines the two kinds of trace is [lower.py](tools/lower.py). The older `replay.py` by itself expects an ordinary trace at eleven bases, so use `lower.py` for the full argument.

[The upper bound](UPPER.md) is obtained by 31 exact rays. Deleting each of them makes that example colourable. That latter check establishes inclusion minimality only. The unrestricted cases from 26 to 30 remain outside this theorem.
