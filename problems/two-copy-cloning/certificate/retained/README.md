# Projected squares for two-copy quantum cloning

The winning probability is **strictly below 0.57488966817958473**.
This applies to all finite local dimensions, joint processing of the
two outputs and an arbitrary referee marginal. The proof also works
for commuting player algebras. The known strategy scores
$0.57481515620563046788\ldots$. The difference between this upper
bound and that score is strictly between $0.00007451197395426211$
and $0.00007451197395426212$. The exact value remains open.

## What to check first

The [exact output](../../checks/interval-retained.json) includes
two tables of seven integers with a common denominator per table.
These are enough to check the last four inequalities, together with
the [earlier differentiated table](../expanded/tables.py). To check
the displayed numbers, deliberately corrupt one coefficient in memory,
and test both orientations of a one-sided equation, run the following
commands in this directory with standard Python 3.10 or later.

```sh
shasum -a 256 -c SHA256SUMS
python3 -IB test_retained.py -v
```

## Recompute the coefficients

For the additional calculation run both programs with assertions enabled.

```sh
python3 -IBu check.py
python3 -IBu replay.py
```

[The first program](check.py) subtracts a modified square from an
original square and contracts equal projections. It calculates the
slope of each signed coefficient directly. [The second](replay.py)
computes the cross terms and the square of the change, projects both
sides of each auxiliary pairing, and determines the slopes from the
values at the two endpoints. Both use the same Pauli word conventions,
the earlier expansion of the variation and the final scalar comparison.
Each checks the digests of the complete lists of 642 constants and
480 slopes in the [serialization used earlier](../increments/README.md).
The checks use integers and fractions throughout.

For a full verification, first run the [shifted square
calculation](../expanded/README.md#reproduction) and the [accepted
input calculation](../increments/README.md#replay). Keep the two
shifted square transcripts. The following optional invocation also
compares their numerical entries with the earlier tables.

```sh
python3 -IBu check.py --logs ../expanded/primary.log ../expanded/finite.log
```

Without this option both programs take the earlier differentiated table
as an input. Checking a transcript does not establish how it was
produced. The large positivity tests, multiplication of 640,017
coefficients and elimination by rotation identities belong to the
earlier calculation.

To reproduce the exact output, including the sample threshold queries,
run the following command in this directory.

```sh
python3 -IBu check.py --json \
  --threshold 0.57481 --threshold 0.574815 --threshold 0.57485 \
  --threshold 0.5748896 --threshold 0.57488966817 \
  --threshold 0.57488966817958473 --threshold 0.57488966818 \
  --threshold 0.57488967 --threshold 0.57488973659 \
  --threshold 0.574889736596 --threshold 0.574889736597 \
  --threshold 0.5748897366 --threshold 0.5748897383 \
  --threshold 0.57488973830424 --threshold 0.57489 --threshold 0.575 \
  | cmp - ../../checks/interval-retained.json
```

## From the data to four inequalities

Write $\lambda=4\omega_{\rm c}$, where $\omega_{\rm c}$ is the
commuting supremum. Use the [accepted input conventions](../increments/README.md#input-and-sign-conventions)
with $D=10^{15}$, $E=10^{12}$, $M=16ED^2/10^8$ and
$\ell=2.2995589464$. The [new data](factors.json.gz) use zero-based
indices and the following rules.

* `ids` selects 13 of the 38 projected factors in `centers`
  of [the earlier data](../expanded/factors.json.gz). For each one,
  `rows` selects the rows to change. Subtract the corresponding
  `alpha` rows divided by ten times the order of the group fixing
  the two Pauli labels. All other rows stay unchanged. Add the
  original sum of squared column norms minus the modified sum,
  multiplied by $10^{-22}$. This difference is bounded above by the
  omitted nonnegative term, because the modified square is nonnegative.
* `factors` specifies eight further sums of squared norms to subtract
  in the convention of [the earlier steps](../increments/steps.json.gz).
  Keep the original eight subtractions. Omit the old linear subtraction
  with index 2, the one for $a/4-e$.
* `beta` gives the **changes** in the 164 equation weights, in units
  of $1/E$. A general variable $z$ replaces $\ell$ in the signed
  trial terms of both the earlier comparison and the additional
  equations. Each one-sided equation is zero at $z=\lambda$.

Collect every contribution to a moment before taking an absolute
value. The signed coefficients at scale $1296M$ have the form
$A_\nu+E(z-\ell)B_\nu$. At each endpoint $z=4U,\ell$, with
$U=0.57488966817958473$, divide the seven `integers` in the output
by their `scale`. Call the first two values $d$ and the last
five $r$. The two masses are $a$ and $b=1/2-a$. The absolute moment
bounds in order of boundary classes $00,01,03,11,12$ are

$$
w(a)=(a,(a+b)/4,a/4,b,b/2).
$$

With $d'$ and $r'$ given by `DIAGONAL` and `PRIMAR`Y in
[the earlier table](../expanded/tables.py), the residual is

$$
\frac{d'\cdot(a,b)+r'\cdot w(a)}{D^4}-z
-\frac{4}{10^8}\big(d\cdot(a,b)-r\cdot w(a)\big).
$$

The true pair must make this expression nonnegative. For fixed $z$
it is affine in $a$. For fixed $a$ it is convex in $z$, since the
absolute values of affine coefficients have nonnegative weights.
The four values at $z=4U,\ell$ and $a=7/32,1/4$ are strictly
negative. This excludes the entire rectangle, including its boundary.
The [earlier estimate](../../checks/interval-increments.json)
already excludes $\lambda\ge\ell$.
