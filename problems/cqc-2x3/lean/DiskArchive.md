# Disk support on all 1,753 rectangles

[Proof map](Cover.md) · [Disk tests](DiskChecks.md) · [Ordered table](DirectionTable.md) · [Lean checks](DiskArchiveChecks.lean) · [Dependencies](disk-archive-axioms.txt)

## Scope of the calculations

One step in the proof asks for a bound that depends on the two
absolute qubit means $x\le z$. Each rectangle of the [recorded cover](Records.md)
comes with a proposed bound. We need it at every point of that
rectangle satisfying $0<x\le z$ and $x^2+z^2<1$, for every admissible
pair of auxiliary variables in the unit disk.

The first and last families below require both orders of the two
means. A tail record requires only the reverse order. Repeated visits
to a rectangle reuse the same check, so the number of directions is
$2(992+481)+280=3{,}226$.

| Trial | Rectangles | Directions | Subdivision leaves |
| --- | ---: | ---: | ---: |
| [Bounded](certificates/disk-bounded.json.gz) | 992 | 1,984 | 470,309 |
| [Tail](certificates/disk-tail.json.gz) | 280 | 280 | 18,337 |
| [Unrestricted](certificates/disk-free.json.gz) | 481 | 962 | 28,052 |
| Total | 1,753 | 3,226 | 516,698 |

The [independent integer implementation](certificates/readback/readback.cpp)
accepted all 3,226 directions. It reconstructs the endpoints and
tests the leaf inequalities without a search or floating point
arithmetic. Lean proves the error estimates and the implications
from successful Lean tests to disk support. A kernel proof of a
particular success requires a separate reduction. The integer
calculation does not discharge these premises in Lean. The other
pointwise requirement is the [pair of matrix inequalities](MatrixArchive.md)
on each rectangle.

At admissible points the smaller mean is positive but can approach
zero. For the tail the [reverse order](CQC/DiskBounded.lean)
cancels the common factor of its square before the interval tests.
For the unrestricted family the [first order](CQC/DiskFreeEntry.lean)
also uses the locations of the active pivots. The independent reader
decodes the original weights and checks the sides of each active
pivot before computing the two contributions.

The bounded family uses the sharper table below in 340
directions and the basic table in 1,644 directions.
Of the tail directions, 275 use the sharper table. The
remaining five and both orders on the unrestricted records use
the basic table. The first unrestricted rectangle has separate
[kernel proofs of both directions](certificates/CQC/DiskUProved.lean).
Those proofs use their own subdivisions. The [second example](#a-pair-checked-directly-from-the-archive)
takes both strings directly from the archive. The [paper](../paper/cover.pdf)
has a separate verification on the entire cover.

## Contact tables

Put $s=X^2$, $t=Z^2$, $s+t\le R<1$, $c=79/100$. In degree $i$ write

$$
 p_i=\sum_{j=0}^i t^j(s+t)^{i-j},\qquad
 q_i=\sum_{j=0}^i s^j(s+t)^{i-j}.
$$

The [polynomial identities](CQC/VerticalPolynomial.lean) and
[coefficient formulas](CQC/VerticalCoefficients.lean) give the
terms of $K$, $D$ and $W$ respectively as

$$
 \frac{(p_i+q_i)/(i+2)-ct^i}{2i+3},\quad
 \frac{q_i-ct^i}{2i+3},\quad
 \frac{p_i-c(i+1)t^i}{2i+3}.
$$

Every term is nonnegative. Since $p_i,q_i\le(i+1)R^i$, the first
is at most $2R^i/(2i+3)$ and the second is at most $R^i/2$. If
$s\ge1/2$, then $s p_i=(s+t)^{i+1}-t^{i+1}\le R^i$. This gives
the same improved bound for the third term as for the first. For
$n$ terms retained, let $E=R^n/(1-R)$. Summation gives

| Cost | Upper bound on the omitted sum |
| --- | --- |
| $K$ | $2E/(2n+3)$ |
| $D$ | $E/2$ |
| $W$ if $s\ge 1/2$ | $2E/(2n+3)$ |
| $W$ otherwise | $E$ |

[DiskSharp](CQC/DiskSharp.lean) proves these estimates and
[DiskTighter](CQC/DiskTighter.lean) applies them to the contact
table. The improved $W$ estimate requires a verified lower bound
on the entire range of $s$. Tables at variable arguments keep the
original bounds. [DiskRefined](CQC/DiskRefined.lean) transports
the modified initial table to the same analytic inequality and
proves that caching after a horizontal cut preserves the test.

## Subdivision and readback

Each interior node specifies which of the two rectangle coordinates
or the horizontal probe to bisect. A leaf specifies truncation
orders and a rule. Both children include the midpoint. There is
no list of sampled vertical coordinates. Each of the [leaf
inequalities](DiskChecks.md) covers the full admissible vertical
interval. The [collection theorem](CQC/DiskCollection.lean)
requires a matching record for every visit, including both
the packed weights and signed trial coefficients. Repeated visits
may use the same proof. A missing forward direction is allowed
only for a tail record.

The [bounded](certificates/CheckB.lean), [tail](certificates/CheckT.lean)
and [unrestricted](certificates/CheckU.lean)
Lean drivers read the trees and evaluate the tests on the original
record declarations. Independently, the [coefficient reader](certificates/disk_input.py)
extracts the parameters from all 1,753 regenerated records. The
integer implementation recomputes the [dyadic operations](certificates/readback/readback.hpp), the
[three term sums and their differences](certificates/readback/readback-costs.hpp)
and the subdivision checks. The units are $2^{-43}$. All products
are computed in signed 128-bit arithmetic. Each input to a product
of quadratic models has coefficient one-norm plus maximum absolute
remainder at most $2^{63}-1$. Consequently each convolution sum and
the sum of discarded absolute products are less than $2^{126}$,
leaving room for the rounding allowance. Conversion to the 64-bit
grid representation checks the result. An out-of-range intermediate
or a missing node fails the run.

## Reproduction

Use the pinned project, Python 3.10 or newer and a C++17 compiler
with a signed 128-bit integer type. The [replay](certificates/disk_archive.py)
checks both the decompressed data and the reconstructed inputs.
It accepts a new output directory for each run.

~~~sh
out=$(mktemp -d)
python3 -IB certificates/disk_archive.py "$out/bounded" --family B
python3 -IB certificates/disk_archive.py "$out/tail" --family T
python3 -IB certificates/disk_archive.py "$out/free" --family U
lake build CQC.DiskCollection
lake env lean -DwarningAsError=true DiskArchiveChecks.lean > "$out/report"
cmp "$out/report" disk-archive-axioms.txt
lake env python3 -IB certificates/disk_archive.py "$out/execute" --mode lean --only T01_0001
~~~

The reader first checks the exact list of directions, including
negative tests for omissions, duplicates and invalid flags. Each
integer run rejects four damaged trees before checking the selected
directions. For a short arithmetic check use
`--family B --only B01_0073` or `--family U --only U01_0001`.
Each of these options tests both directions. The last command in
the block executes the Lean test on one tail record. Omitting `--only` runs the entire selected
family, which can take substantially longer. The default is `T`.
Use `--mode generate` to reproduce inputs without executing a disk test.

## A pair checked directly from the archive

For record `U01_0011`, let $x$ and $z$ be the smaller and larger
absolute qubit means. The [support theorem](certificates/CQC/DiskPairU01_0011.lean)
proves the disk inequalities wherever

$$
0<x\le 1/25,\qquad 3/8\le z\le 2/5.
$$

The calculation uses the exact
[forward](certificates/CQC/DiskPairU01_0011Front.lean) and
[reverse](certificates/CQC/DiskPairU01_0011Back.lean) strings from
the compressed archive. They have 16 and 17 leaves. Lean checks
the parser and each leaf by kernel reduction. It also checks the
two rows that determine the spectral pivots. Together these give
`diskU01_0011 : rU01_0011.Throughout Entry.Supports` without a
numerical premise. This theorem supplies the disk part of one
trial. The [matrix part](MatrixChecks.md) is a separate condition.

To replay the [five declarations](certificates/disk-u01-0011-axioms.txt),
use the pinned Lean project and a fresh directory.

~~~sh
lake build CQC.DiskCollection
out=$(mktemp -d)
lake env python3 -IB certificates/disk_pair.py "$out/pair" U01_0011
~~~

The [generator](certificates/disk_pair.py) checks the three
reproduced proof sources byte for byte before it calls Lean. It
also checks the declaration names and compares the dependency
report. Adding `--generate-only` skips the Lean call. Supplying
a different B, T or U record requests a new calculation, with no prior
claim that its kernel check has finished.

The test text, the order of the two directions and the choice of
precision all enter the calculation. A different subdivision with
the same number of leaves would require a fresh check.

## Compiled direction checks

We also ran the Lean disk code on the actual input trees in 18 disjoint logs. The [sorted transcript](certificates/direction-execution.txt) records 1,984 bounded, 962 unrestricted and 280 tail directions. Its [reader](certificates/direction_log.py) compares the names, precision choices, direction counts and reported results with the three original archives. It rejects repeated and missing directions. Reading a log does not repeat the arithmetic.

To read the transcript, then reproduce the evaluations using the Lean interpreter, run the following after the ordinary build. The arithmetic can take substantial time.

~~~sh
python3 -IB certificates/direction_log.py
out=$(mktemp -d)
for family in B U T
do
  lake env python3 -IB certificates/disk_archive.py "$out/$family" --family "$family" --mode lean || exit 1
done
python3 -IB certificates/direction_log.py "$out/B/evaluation.txt" "$out/U/evaluation.txt" "$out/T/evaluation.txt"
~~~

Neither numerical route is a kernel reduction. See the [combined proof](Combined.md) for the separately certified addresses.

## A bounded example and the ordered table

For the bounded record `B01_0073` the smaller and larger absolute
means range over

$
0.26218159\le x\le0.26615565,\qquad
0.27666666\le z\le0.28333333.
$

The [forward](certificates/CQC/DiskPairB01_0073Front.lean) and
[reverse](certificates/CQC/DiskPairB01_0073Back.lean) strings have
29 and 25 terminal cells. [The pair proof](certificates/CQC/DiskPairB01_0073.lean)
combines the two reductions and gives disk support throughout this
rectangle. Run the same pair driver as above with `B01_0073` in a new
directory. [Four declarations](certificates/disk-b01-0073-axioms.txt)
record the two reductions, their conjunction and the resulting support.
The [ordered proofs](OrderedDisk.md) identify this calculation and the
one on `U01_0011` with the precise entries of the complete table.

For an additional check on `U01_0011`, run the following after
regenerating its pair.

~~~sh
python3 -IB certificates/disk_unrestricted.py "$out/pair/CQC/RecordU01.lean" --index 11
~~~

This [second calculation](certificates/disk_unrestricted.py) reads the
original numerical arrays into rational intervals. It subdivides anew,
independently of the two strings, and uses 9,035 and 344,384 terminal
boxes. The default `--index 1` reproduces the earlier 11,308 boxes on
`U01_0001`. These counts describe an independent check.

Nazeeh Abdul-Hadi directed the investigation. OpenAI Codex developed
the sharper bounds, tree search, independent integer evaluator and
Lean transfer, building on the coordinated theory of the vertical
inequality and the recorded cover. See [prior work](../PRIOR.md).
