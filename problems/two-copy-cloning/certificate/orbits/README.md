# Exact thresholds for two-copy quantum cloning

The best known strategy scores **0.57481515620563046788…**.
The unrestricted winning probability is **strictly below
0.57488965882107157466**, even for commuting player algebras.
The remaining gap is less than 0.000074502616. The exact value is open.

[Paper](../../paper/orbits.pdf) · [Source](../../paper/orbits.tex) · [Integer tables](../../checks/interval-orbits.json) · [Strategy checks](../../checks/strategies.py)

## Check a proposed answer

Use Python 3.10 or newer in this directory. All commands use the
standard library and read the files in place.

```sh
python3 -IB compare.py --tables --threshold 0.574815 --threshold 0.57488 --threshold 23/40
```

The value is strictly above the first proposal and strictly below
the last. The middle one remains unresolved. Fractions and decimal
strings are read exactly. The fast check verifies the strategy, the
mass inequalities and the arithmetic of the pinned tables. It skips
the expansion of the squares.

## Replay the certificate

```sh
python3 -IB compare.py --both
python3 -IB test.py -v
```

The first command rebuilds the new comparison twice and checks every
field, including the signed coefficient digests and exact residuals.
The two programs run one at a time to limit memory. Run
`python3 -IB check.py` or `python3 -IB independent.py` to see the
individual integer tables. Add `--json` to `compare.py` for the tables,
interval and selected comparisons in one record.

These checks build on the [previous signed comparison](../short/README.md).
For the full chain, follow its prerequisite checks for multiplication,
positivity, projection and elimination, then the short comparison.
The new programs check the inherited lists against that work. They
do not repeat the large computations producing the lists.

## Find a multiplier without an optimizer

```sh
python3 -IB scale.py --places 20
python3 -IB scale.py --json 0.57488965882107157465 0.57488965882107157466
```

The first command finds the smallest passing 20-place threshold
in the proof's range, with multiplier **0.99999957618**.
The second gives no multiplier for the preceding grid point and
the full open interval of positive multipliers for the passing point.
The interval is only about $1.66 \times 10^{-11}$ wide.
A failed test excludes this particular comparison only.

For each threshold the program intersects four sets of linear
inequalities. They come from the two trial levels and the two ends
of the mass interval. It sorts exactly the points where a signed
coefficient changes sign. As the trial threshold increases the
tested rectangle shrinks, so a working multiplier stays valid.
This permits a binary search on the grid. The first probe near
the recorded bound is a hint, checked like any other probe.

Thresholds must lie in $[0.5748896575,0.57488966429732551)$.
The lower limit enforces the mass estimate. The upper limit is
the earlier strict bound.

### Try new data

Use `--extra FILE` or `--extra -` to keep the existing comparison,
including the published multiplier, and vary the weight on a new
collection of squares and identities. Here is a complete small input.

```sh
printf '%s\n' '{"blocks":[["orbit",[[[0,[],[]],0,0]],[[1]]]],"eq":[]}' |
  python3 -IB scale.py --extra - --json 0.57488965882107157465 0.57488965882107157466
```

This adds the squared norm of the accepted vector at question zero
in units of $10^{-23}$. It spends some of the slack. The second
trial tolerates multipliers from zero up to roughly 5819, with
both endpoints excluded by the positive strict test. The first
still fails. Replace the JSON with another collection in the same
format to check whether its signed terms improve the bound.

## Reading the data

* `base.json.gz` contains the earlier signed coefficients. A row
  `[[x,y,p,q],c,t]` contributes
  $[c+10^{12}(z-2.2995589464)t]/(81\cdot10^{60})$ to the moment with
  boundaries $x,y$ and player words $p,q$. The two signed lists have
  6,276 and 548 nonzero entries. The primary program checks their
  published digests and reproduces both tables of the
  [earlier record](../../checks/interval-short.json). The independent
  program also matches the digests to that record.
* `columns.json.gz` contains `blocks` and `eq`. Each block is
  `["orbit", descriptors, matrix]`. A descriptor is
  `[[x,p,q],i,j]` with one axis weight in each position. Each column
  gives a squared norm of a linear combination of these weighted
  group averages. The group has 36 elements. Before multiplication
  by the common factor, each squared norm has coefficient $10^{-23}$.
  There are 90 columns across nine blocks.
* The 2,281 signed equation weights are integers in units of
  $10^{-19}$, in the conventions of `short/second.py`.
  The factor $0.99999957618$ multiplies the entire correction,
  including both the squares and the equations.
  Of the 196 stationarity words, 104 have five letters. Each starts
  and ends at the accepted question, so that one letter cancels in
  each orientation. All resulting moments have length at most four.

### Encoding

Each boundary is a question number from 0 to 3. Alice's list of
Pauli letters comes before Bob's. Encode a letter by $16x+4h_1+h_2$,
where $x$ is its question and $h_i=0,1,2,3$ label $I,X,Y,Z$.
Use only the wires tested on that player. A square uses at most two
letters per descriptor. The indices $i,j$ select the four weight
functions numbered from zero in the paper. Matrix rows follow
descriptor order and each column supplies one squared norm.

An equation entry is a pair `[rule, integer]`. For a canonical
short moment `k = [x,y,p,q]`, the rules are `["trial",k,side]`
with side 1 or −1, `["eig",k]` for their difference and
`["diff",k,j]` for derivative number `j` starting at zero in
[the Pauli routines](../verify.py). The stationarity rule
`["skew",x,p,q]` needs a word on one player with zero total mask.
A five-letter word must start and end at question `x`.
After adding the terms, all nonzero coefficients must have length
at most four. The paper specifies all four normalizations.

## How the checks differ

The primary program expands each squared norm by factoring the group
correlations into the two independent axis permutations. It accumulates
the constant and slope of each signed coefficient. The independent
program counts commutation signs one letter at a time, groups pairs of
full permutations by their relative action and inserts the Bell projections
directly at each endpoint. It recovers the slopes by subtraction. Both
use the previously established canonical moment and differentiated
rotation rules.

For each table, divide the seven integers by its scale. The first two
are signed coefficients of the masses $a,b$. The remaining five are
absolute sums in the classes $00,01,03,11,12$. Each pair names two
questions numbered from zero. Only the value tables include the old
allowance for words longer than four.

The table at four times the new upper bound and the slope table suffice
for the proof. The second value table supplies an extra check at the
old center. Value residuals subtract the trial level. Slope residuals
subtract one. Every residual is strictly negative.
