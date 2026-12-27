# Fixed qutrit comparisons in the rectangle argument

[Proof map](Cover.md) · [Quantifiers](CQC/TileTarget.lean) · [Comparison statements](RectCatalog.md) · [Sign and trace rules](Rectangles.md)

## What has been proved

The proof splits the problem into matrix inequalities that can be
settled once and inequalities that depend on the two qubit means.
This step settles all 77 of the first kind. For instance, the same
comparison for a label can be used at any point assigned to that
label. The second kind still requires the matrix and disk estimates
for the individual rectangles.

The proof of [verified_atoms](certificates/CQC/RectProved.lean) supplies
both fields of `AtomTests`. For each named label the input matrices,
bands and skew coefficient are those of [RectCatalog](CQC/RectCatalog.lean).
There are 44 comparisons with both readouts restricted, and 33 with an
unrestricted first readout. The comparisons quantify over qutrit
densities, including singular ones, and centered real scores in a pair
of mutually unbiased qutrit bases. They are independent of the joint
state in the entropy theorem.

The ten [small-square comparisons](SquareProof.md) and the two
[cap endpoint comparisons](CapProof.md) are separate. With these
89 results in place, [AllFixed](certificates/CQC/AllFixed.lean)
proves three implications.

| Declaration in `CQC.Cover.Application` | Conclusion subject to `TileConditions` |
| --- | --- |
| `all_from_scalar_cover` | Lower bound on the defect in terms of the reserve, nonnegativity in bits and the equality classification |
| `relative_from_scalar_cover` | Relative lower bound in terms of the quantum mutual information |
| `cqc_bits_from_scalar_cover` | The requested inequality in bits |

The state arguments are a pair of complementary settings and a
positive semidefinite trace-one complex matrix of size six. The proof
uses the existing all-rank transfer. It introduces no hypothesis on a
spectrum, a nonzero outcome probability or a choice of real bases.

**Open formal obligation.** `TileConditions` requires real witnesses
at every admissible point of the tiles. The [matrix](MatrixReduction.md)
and [disk](DiskChecks.md) tests concern functions on a continuum.
A proof for every fixed comparison leaves these point-dependent
checks to be supplied. The [paper](../paper/cover.pdf) uses a
separate computer-assisted verification.

## From positive forms to a trace identity

For each archive the [generator](certificates/rectgram.py) builds one
certificate for each reduced Gram matrix and one for its congruence.
The first four forms act on 135 coordinates in the bounded family
and on 105 coordinates in the two other families. A form for a
band acts on 90 coordinates. Each bounded case has ten forms and
each of the other cases has seven, giving $44\cdot10+33\cdot7=671$.

Write $H$ for the symmetric reduced matrix in the integer units of
the checker. Its entries are $2^{80}$ times the original entries,
with division by $5^{10}$ on the band forms. The multiplier on
these forms restores the common factor. The reduced proof checks
a triangular factor and bounds a residual with a positive diagonal
reserve. For the sparse map $S$ the lifted matrix is $S^T H S$,
so evaluation on a complex column $v$ gives $(Sv)^*H(Sv)$.
This remains valid if $S$ has a kernel. The [sign proof](certificates/rectscreen.py)
adds the localizing multipliers and centering terms. The band
factors, scaling and sign conventions are given in [Rectangles](Rectangles.md).

For the other side of the identity a [common trace library](certificates/rectlibrary.py)
provides proofs for unit words. The [entry formulas](certificates/rectslots.py)
separate the distinct symmetric entries of the two feature matrices
and the skew term. For an off-diagonal pair both ordered terms occur.
There are thirty independent contributions. They are linear in
the corresponding integer multipliers.

The [packed rows](certificates/CQC/PackedPatterns.lean) allow the
same list of 23,496 trace coefficients to be used in every case.
[RectReconstruct](certificates/CQC/RectReconstruct.lean) identifies
the stored descriptors and proves that the generated multiplier
list is exactly the list attached to the trace expansion. One way to
see why the rows stay in the right order is to append a common
suffix. If a block $L$ has one of its columns described by
$F_L(t)=\operatorname{map}(\pi,L)\mathbin{+\!+}t$, where $+\!+$
denotes concatenation, then
$F_{L\mathbin{+\!+}M}(t)=F_L(F_M(t))$. Each of the 30 short blocks
is checked with an arbitrary suffix. Composing the resulting
identities and taking the empty suffix produces the two full columns.
This transfers the finite cancellation test to the expansion required by
the analytic comparison. The [final stage](certificates/rectfinal.py)
checks the two rescaled matrices, the skew coefficient, all multiplier
bounds and exact coefficient cancellation with the sign proof.
The comparison rules then apply to the corresponding catalogue label.
`verified_atoms` performs exhaustive case splits on the two label types.

## Independent integer readback

The [audit](certificates/rectaudit.py) uses the Python standard library.
It decodes the packed Lean rows, compares them to the archived integer
arrays and checks $S^THS$ by direct summation. For the triangular
witness $L$ it forms the entries of $R=H-LL^T$ by integer dot products.
It checks both

$$
 \max_{i,j}|R_{ij}-2^{109}\mathbf{1}_{i=j}|<2^{100},\qquad
 \min_i \left(R_{ii}-\sum_{j\ne i}|R_{ij}|\right)>0 .
$$

The latter inequality implies positivity by bounding each cross
term below by $-|R_{ij}|(|v_i|^2+|v_j|^2)$. The audit also checks
the integer scaling identities for both feature matrices and the
skew term. The independent results for the complete collection are

| Quantity | Value |
| --- | ---: |
| Reduced matrix entries | 5,414,552 |
| Lifted matrix entries | 7,603,200 |
| Maximum absolute residual after removing the reserve | 15,171,459,229,871,731,420,636,598,128 |
| Minimum diagonal dominance margin | 648,562,506,508,485,782,178,592,224,306,440 |
| Rescaled matrix entries | 7,546 |
| Skew checks | 77 |

Controls include a singular lift, a zero image, altered data, a
nontriangular witness and an extra packed digit. The readback is
independent evidence about the data and the positive forms.

### Independent trace expansion

The [trace reader](certificates/trace_audit.py) checks the common
part of the calculation a second way. It reads canonical Lean source
files after matching their hashes. It imports neither the generator
nor the integer matrix reader.

Let $\omega=\exp(2\pi i/3)$, $D e_j=\omega^j e_j$ and
$S e_j=e_{j+1}$, with indices modulo three. The nine modes are

$$
 E_{ab}=\omega^{ab}D^a S^b,\qquad
 E_{ab}e_j=\omega^{a(j+2b)}e_{j+b}.
$$

For each word the reader follows these matrix entries from right to
left, starting in each of the three columns and retaining only paths
that return to the same column. Negating the column and all mode
indices leaves the phase unchanged. For Hermitian inputs this
negation conjugates the monomial of the scalar coordinates. Thus
twice the real trace is obtained by weighting each path with $2$
for phase $1$ and $-1$ for the other two phases. The reader divides
by three for the normalized trace, with an exact divisibility test.
As a check, the coefficient of the product of the four nonconstant
modes of $U,V$ is $8$ for $U^2V^2$ and $-4$ for $UVUV$ in this
normalization.

After multiplying by the separate trace factors the reader sums
coefficients within each orbit of the two independent changes of
sign of the indices. It checks the negative of the resulting
polynomial, as required for cancellation, against each of the 90
unit patterns. It also expands the Jordan products directly in the
two feature matrices, verifies all 30 slots including the skew
term and reads the 130 rows of the bank. Each signed digit is
removed by subtracting its centered residue and dividing by
$2^{224}$. A nonzero quotient after the last digit fails the test.
All 23,496 coefficients and their monomial indices agree. The
combination with the localizing and centering terms is checked
in the Lean proofs.

### Checking the complete polynomial identities

The [cancellation audit](certificates/balance_audit.py) reads the
generated matrices, words, centering terms and trace multipliers.
It uses the matrix and trace readers above. It recomputes the sums
by adding integers indexed by monomials, independently of the
generator and the routing instructions in the Lean proofs.

For row word $w_i$ and column word $w_j$ the monomial is
$\overline{w_i}w_j$. Conjugation negates the frequencies in $w_i$.
Write $d$ for the sum of its original frequencies minus the sum
for $w_j$, in $(\mathbb Z/3\mathbb Z)^2$. For a localizing factor
$a+by+cy^2$, expand each of the three powers of the score $y$ in
Fourier modes. Averaging over translations retains exactly the
ordered tuples of modes whose frequencies sum to $d$. For example,
if $d=0$, the quadratic term on either axis retains $(0,0)$,
$(1,2)$ and $(2,1)$, in scalar indices on that axis. Counting both
orders gives the coefficient $2c$ on the product of modes 1 and 2.

Before this expansion, the audit divides every lifted entry by
$2^{80}$ and requires a zero remainder. It rebuilds the two
centering terms per comparison by direct multiplication with the
traces of $T^2U$ and $T^2V$ in the same normalization. It checks
each component against its signed summary, then adds all the
summaries and the weighted trace rows. The residual must vanish
at every monomial. The complete check covers 671 matrix expansions,
154 centering expansions and 1,725,174 summary entries across the
77 identities. Negative controls alter a coefficient and add an
extra packed digit.

## Replay

Work in the pinned Lean 4.19.0 project after installing its
dependencies. The [catalogue driver](certificates/fixed_catalog.py)
checks the [77 source archives](certificates/rectangle-input.sha256)
and compares the regenerated Lean files to the [source manifest](certificates/fixed-source.sha256).
No floating point result is a hypothesis of a theorem.
Allow ample working space for the generated files. Use a new
output directory for each run.

~~~sh
lake build CQC.GramLift CQC.WeylPattern CQC.WeylCatalogProof
lake build CQC.WeylBandProof CQC.WeylLarge CQC.TileTarget
out=$(mktemp -d)
lake env python3 -IB certificates/fixed_catalog.py "$out/sample" --only B01 T01 U01
python3 -IB certificates/rectaudit.py "$out/sample" --only B01 T01 U01
python3 -IB certificates/trace_audit.py "$out/sample"
python3 -IB certificates/balance_audit.py "$out/sample" --only B01 T01 U01
~~~

The three single cases regenerate 33 modules. Other selections
include the other members of each selected proof group. For the
complete verification including the final implications, prepare
these dependencies for the [closed regions](Regions.md).

~~~sh
lake build CQC.WeylRecords CQC.WeylSquareCheck CQC.CapClassification CQC.ClosedSmall
lake env python3 -IB certificates/fixed_replay.py "$out/full"
python3 -IB certificates/rectaudit.py "$out/full/rectangles"
python3 -IB certificates/trace_audit.py "$out/full/rectangles"
python3 -IB certificates/balance_audit.py "$out/full/rectangles"
~~~

The complete replay checks 260 modules for the two closed regions,
209 catalogue modules and two final consumers. The [dependency report](certificates/fixed-axioms.txt)
contains 5,773 distinct declarations. The driver checks each printed
name and dependency set and compares the concatenated output with
the recorded report. `--generate-only` stops after reproducing the
sources. It performs no Lean check.

Nazeeh Abdul-Hadi directed the investigation. OpenAI Codex developed
the common trace formulas, certificate generators, finite proofs
and independent audit in coordination with the all-rank and scalar
proof development. See [prior work](../PRIOR.md) for the earlier
mathematical results.
