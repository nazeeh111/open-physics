# From a qutrit comparison to exact coefficient cancellation

This part of the Lean development gives common verification rules for the
[77 fixed comparisons](RectCatalog.md). These rules reduce each inequality to finite checks. Each instance needs
positive matrices, the signed localizing inequalities, the entry
identities, and an accepted cancellation plan.

## Mathematical conventions

Let $C$ be the qutrit density, $T=\sqrt C$, and $U,V$ the two
centered readouts in mutually unbiased bases. If $w$ is their Fourier
representation, write

$$
  E_w(t)=\tfrac12 \operatorname{value}_w(t)
        =\tfrac13\operatorname{Re}\operatorname{tr} t(T,U,V).
$$

The second equality holds for represented words. No inverse of $C$
occurs. In particular the comparison rules include singular $C$
and scores on closed interval endpoints. The first readout may also be
unrestricted. The trace program uses the same seven matrix features as
the physical inequality, including the two iterated Jordan products.

| Lean file | Role |
| --- | --- |
| [WeylRectangles](CQC/WeylRectangles.lean) | `main_eq` identifies the homogeneous trace expression with one ninth of `augmented`. `Check.transfer` changes score units by positive factors and restores the physical comparison. |
| [WeylLarge](CQC/WeylLarge.lean) | `Large.matrix_sign` uses the packed quadratic form with 120 bits of magnitude for each matrix entry and 36 for the multiplier. The product bound fits the original coefficient field. |
| [WeylBandProof](CQC/WeylBandProof.lean) | `Direction.signed` proves the localizing rule for either frequency coordinate. |
| [WeylPattern](CQC/WeylPattern.lean) | `Pattern.Correct.scale` reuses an exact unit trace with an integer multiplier. `bundle_encoded` combines such traces. |
| [WeylCatalogProof](CQC/WeylCatalogProof.lean) | `read_scaled` proves the denominator conversion. `certified_bounded` and `certified_unbounded` state the complete sufficient conditions. |

### Band factor

For the selected Fourier coordinate let $y$ be the sum of the three
Fourier coefficients. Under each of the 36 sign changes and translations
it is a real score. When $l\le y\le h$, the integer conditions

$$
  c\le0,\qquad a=clh,\qquad b=-c(h+l)
$$

give $a+by+cy^2=(-c)(y-l)(h-y)\ge0$. In a quadratic-form entry
with sector difference $d$ modulo three, averaging keeps one frequency
in the linear part. The quadratic part keeps
$(-d,-d)$, $(1-d,-1-d)$, and its reversal. This accounts for the
factor two in the fourth layer. A constant term survives only at sector
difference zero. The proof also covers coincident endpoints and zero
weights. No finite interval is inferred from an unrestricted coordinate.

### Integer accounting

The score factors are $a/100,b/100$, with $a,b$ positive integers.
Multiplying the scale of each feature by $10^6$ gives the integer
vector $s$ defined by `integralScale`. For each original coefficient
numerator $M_{ij}$ with denominator $10^{13}$, the test checks

$$
  12\cdot10^{25}P_{ij}=-d M_{ij}s_i s_j,
$$

where $d>0$ is the matrix archive denominator. The skew term has its
own identity in `SkewFits`. Consequently 192 times the trace expression
with integer matrices equals $-16d$ times the rescaled target.
The sign is deliberate. The trace summaries negate their input, whereas
the summaries from the positive forms are nonpositive. Their exact
cancellation proves the required lower bound after division by positive
factors.

## Rechecking the rules

From this Lean project, with the pinned dependencies installed, run

```sh
lake build CQC.WeylLarge CQC.WeylBandProof CQC.WeylCatalogProof
lake env lean -s131072 -DwarningAsError=true RectanglesAcceptance.lean > rectangles-replay.txt
cmp rectangles-replay.txt rectangles-axioms.txt
```

[The acceptance file](RectanglesAcceptance.lean) includes actual B01 and
T01 band factors and checks that a sign change and a one-unit change of
the constant fail the coefficient conditions. It prints dependencies
for both comparison rules, intermediate lemmas, the controls, and two
sparsity proofs. The [recorded report](rectangles-axioms.txt) concerns
these declarations only. The [catalogue replay](FixedComparisons.md)
checks the 77 applications and supplies the fixed comparisons to the
conditional entropy theorem.
