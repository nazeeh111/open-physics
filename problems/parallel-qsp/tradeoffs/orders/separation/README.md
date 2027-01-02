# Grouping roots while separating sparse disks

This folder reproduces the partition step of the paper with exact arithmetic in Python 3.11 or 3.12. It uses only the standard library. The output assigns every occurrence to a group of the prescribed size. The guarantees concern separation and moments. They do not certify factor norms or optimality.

## Run

From this directory, check the largest supplied example without importing the solver.

```sh
python3 -BS verify.py cases/mixed1024.json certificates/mixed1024.json
```

This example divides 1,024 occurrences among eight equal groups. The verifier checks 65,024 same-group pairs and 1,906 dyadic cells. The largest certified absolute moment discrepancy is at most 4.

To construct and check another assignment, save the output to a new file.

```sh
python3 -BS solve.py cases/schedule.json > local.json
python3 -BS verify.py cases/schedule.json local.json
```

To replay every saved proof and run the negative controls, use `python3 -BS tests.py`. Add `--rebuild` to regenerate the certificates byte for byte and check the schedule, rectangle counts, chart boundaries and ties. The table on standard output should match [results.csv](results.csv). Test messages go to standard error.

## Input and output

An input contains two arrays. For example,

```json
{"sizes":[2,1,1],"points":[[0,0],["1/2","1/16"],["1/2","1/16"],[1,0]]}
```

* The positive group sizes must sum to the number of occurrences. The largest may be at most twice the smallest.
* Each point gives the real part and **squared** imaginary part in coordinates where the test interval is [0,1]. A height of 1/4 uses the entry `"1/16"`. Write each coordinate as an integer or a string of the form `"-3/7"` or `"5"`. Include repeated occurrences separately. The real parts can lie outside [0,1].

The certificate's `labels` are zero-based group numbers in input order. The input digest is SHA-256 of the compact JSON object with sorted keys. The verifier recomputes the counts and the entire proof summary, including one example pair when present. The summary counts witness incidences across pairs, allowing the same occurrence to serve different pairs. The first two witnesses of each pair are the endpoints themselves.

## What the verifier proves

**All disk centers.** For a closed disk centered at any real point in [0,1] with radius at most one, suppose its concentric double contains fewer than half as many occurrences as there are groups. The disk contains at most one occurrence from each group.

For G groups, every same-group pair with both members in |z| ≤ 100 must have at least ⌈G/2⌉ distinct witnesses. Every disk in the claim lies in this chart. With squared distances denoted by d, each witness satisfies

```text
d_w(x) <= 4 max(d_i(x), d_j(x))   for every real x.
```

On the branch where d_i dominates, the difference d_w − 4 d_i is a concave quadratic and the constraint is linear. Checking the vertex or the finite boundary is exact. The other branch exchanges i and j. This sufficient test avoids any sampling of disk centers. It can reject a different valid partition that lacks a fixed witness set.

**All dyadic scales.** The verifier checks an absolute bound of 40 on each group's discrepancy from its prescribed proportion for each of the six monomials of degree at most two in local unit-square coordinates. It uses half-open squares in two charts. The first uses z on |z| ≤ 100 with initial square [−128,128) × [0,256). The other uses the reciprocal of the conjugate with square [−1,1) × [0,2). At each cell, integer square roots give enclosing local coordinates with widths at most 1/(10⁹ n). At a single distinct site the count discrepancy controls all smaller cells. The reported `moment_upper_millionths` rounds the largest bound upward in millionths.

## Cases and cost

The [source list](sources.csv) identifies seven root inventories relative to the companion factorizer directory and records their original file digests. For an original row with location a, use x = (a+1)/2 and divide its squared height by four. Rows in `sites` give imaginary parts, rows in `quadratics` give squared heights and two-entry rows are real. Repeat by multiplicity in original order and use k groups of size q. Only the inventories and sizes are used. Two further inputs place equally spaced roots across [0,1]. For [schedule.json](cases/schedule.json), the solver returns six colors in two rounds. Adding one to each output label gives 1, 2, 5, 3, 4, 1, 5, 6 in the first round and the same sequence followed by 3 in the second.

The rectangle sweep takes O(n log n) comparisons and integer updates. The exact moment solver takes additional time. The independent verifier can try every occurrence for each same-group pair, so the number of witness tests is at most cubic. The implementation expands multiplicities and is intended for explicit inventories.
