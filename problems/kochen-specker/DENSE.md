# Order 26 with at least fourteen bases

**Computer-assisted theorem.** Every set of 26 distinct real rays with at least fourteen orthogonal triples has a marking. In particular an uncolourable set of that size would have to use twelve or thirteen bases, by the separate results for [at most ten](TEN.md) and [exactly eleven](BUDGET26.md).

Suppose otherwise. By the [lower bound](LOWER.md), deleting any ray leaves a colourable set. A ray in no triple could be put back unmarked. A ray with only its two basis neighbours could be put back by marking it precisely when neither neighbour is marked. Consequently the triples cover the rays and every degree is at least three.

## Which objects were counted?

A root is a list of triples up to renaming the 26 rays. It includes all geometric triples in a potential example. It leaves the extra perpendicular pairs unspecified. The [census](CENSUS.md) constructs every connected list, checks the numbers of labelled extensions and forms multisets of connected lists. There are no roots with more than twenty bases. The table counts lists before the extra pairs are filled in. A trace word is one instruction in the [completion proof](COVER.md).

| Bases | Roots | Trace words | Product proofs | Sign proofs after the trace |
|---:|---:|---:|---:|---:|
|14|1,466,188|1,261,594,147|2|0|
|15|8,575,252|296,691,864|16|0|
|16|22,850,752|61,706,082|51|0|
|17|22,551,687|23,552,691|37|4|
|18|5,952,625|5,956,610|13|0|
|19|248,066|248,066|0|0|
|20|581|581|0|0|
|**Total**|**61,645,151**|**1,649,750,041**|**119**|**4**|

For fourteen bases the verifier splits the root stream into 128 residue classes. With one-based root number $r$, part $j$ takes precisely the roots with $(r-1)\bmod 128=j$. Each other row has a single part. The [coordinator](tools/dense.py) checks all parts against the [common inventory](cert/basis26.sha256). It also checks the total against the number of roots for all basis counts in the stated range.

## Why the last two columns finish the proof

A geometric output is a partial graph which the branch proof leaves for separate analysis. The [replay reader](tools/replay.py) checks the emitted adjacency masks against the trace, checks symmetry and the exact triangle count, and consumes the matching certificate in order. It rejects a missing or extra record. For an example of the data, the [compressed certificate for part 45](cert/cover26/t14-045.jsonl.xz) contains the two remaining fourteen-basis records.

The [product argument](GEOMETRY.md) uses identities among scalar products. It gives a strict contradiction for each of 119 graphs. The [sign checker](tools/sign_check.py) verifies explicit deductions on the other four. Each contradiction uses required edges and distinctness of the rays, so adding edges cannot repair it.

The [summary of local replays](CHECKS.md#check-dense26) collects verified partitions and rechecks the geometric obligations. A log by itself cannot establish completeness. For a fresh generation and independent replay use `python3 -B reproduce.py dense` after the prerequisites in the [reproduction guide](RUN.md).
