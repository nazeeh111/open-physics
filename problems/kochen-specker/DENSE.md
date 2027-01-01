# Order 26 with at least thirteen bases

**Computer-assisted theorem.** Every set of 26 distinct rays in $\mathbb{R}^3$ with at least thirteen orthogonal triples has a marking. In particular an uncolourable set of that size would have to use **exactly twelve bases**, by the separate results for [at most ten](TEN.md) and [exactly eleven](BUDGET26.md).

Suppose otherwise. By the [lower bound](LOWER.md), deleting any ray leaves a colourable set. A ray in no triple could be put back unmarked. A ray with only its two basis neighbours could be put back by marking it precisely when neither neighbour is marked. Consequently the triples cover the rays and every degree is at least three.

## Which objects were counted?

A root is a list of triples up to renaming the 26 rays. It includes all geometric triples in a potential example. It leaves the extra perpendicular pairs unspecified. The [census](CENSUS.md) constructs every connected list, checks the numbers of labelled extensions and forms multisets of connected lists. There are no roots with more than twenty bases. The table counts lists before the extra pairs are filled in. A trace word is one instruction in the [completion proof](COVER.md).

| Bases | Roots | Trace words | Product proofs | Sign proofs after the trace |
|---:|---:|---:|---:|---:|
|13|137,353|4,606,254,668|0|0|
|14|1,466,188|1,261,594,147|2|0|
|15|8,575,252|296,691,864|16|0|
|16|22,850,752|61,706,082|51|0|
|17|22,551,687|23,552,691|37|4|
|18|5,952,625|5,956,610|13|0|
|19|248,066|248,066|0|0|
|20|581|581|0|0|
|**Total**|**61,782,504**|**6,256,004,709**|**119**|**4**|

For each of thirteen and fourteen bases the verifier splits the root stream into 128 residue classes. With one-based root number $r$, part $j$ takes precisely the roots with $(r-1)\bmod 128=j$. At thirteen bases, the first nine parts have 1,074 roots each and the other 119 have 1,073 each. Each row from fifteen through twenty has a single part. The [coordinator](tools/dense.py) checks all parts against the [common inventory](cert/basis26.sha256). It also checks the total against the number of roots for all basis counts in the stated range.

The [partition table](cert/dense26.txt) records the counts for each of the 262 parts. It separates determinant-sign and frame rejections **inside** a trace from product and sign proofs needed **after** the trace. To check the numbers of starting lists separately, choose how many components to use of each order and basis count. For a bucket with $c$ different components there are $\binom{c+j-1}{j}$ multisets of $j$ of them. Multiply these choices, keeping terms up to 26 rays. This agrees with the generating function recurrence in the census.

The thirteen-basis row needs more proof words than all the larger rows combined. Sparse lists specify fewer perpendicularities at the outset, leaving more choices for extra pairs. No branch in this row required a separate geometric certificate.

## Why the last two columns finish the proof

A geometric output is a partial graph which the branch proof leaves for separate analysis. The [replay reader](tools/replay.py) checks the emitted adjacency masks against the trace, checks symmetry and the exact triangle count, and consumes the matching certificate in order. It rejects a missing or extra record. For an example of the data, the [compressed certificate for part 45](cert/cover26/t14-045.jsonl.xz) contains the two remaining fourteen-basis records.

The [product argument](GEOMETRY.md) uses identities among scalar products. It gives a strict contradiction for each of 119 graphs. The [sign checker](tools/sign_check.py) verifies explicit deductions on the other four. Each contradiction uses required edges and distinctness of the rays, so adding edges cannot repair it.

The [reference totals](CHECKS.md#check-dense26) are useful for spotting a mismatch. To verify the multiset calculation and the partition sizes on their own, run `python3 -B tools/dense.py --counts-only`. This does not check the exclusions. For a fresh independent replay that generates any missing traces, use `python3 -B reproduce.py dense` after the prerequisites in the [reproduction guide](RUN.md).

By default the dense stage frees each trace it generated only after a successful replay, verification of all geometric outputs, a match to the partition table and a final check that the file still has the same identity and digest. Pre-existing traces are preserved. Set `KS_KEEP_DENSE=1` to keep newly generated traces for later receipt checks. Each replay replaces local logs and receipts for the same part. Preserve historical records separately, and use one driver per checkout. The 262 compressed streams occupied about 6.68 GB in total in the reference run.
