# Information in bits on the positive support

[Formulas](CQC/ExplicitBits.lean) · [Application](certificates/CQC/SupportRegions.lean) · [Singular example](RankExample.lean)

For a Born table $p_{ij}$ with marginals $a_i,b_j$ and a positive
semidefinite matrix $M$ with eigenvalues $\lambda_i$, the expressions
`Support.measured` and `Support.spectral` are

$$
 I_2(p)=\sum_{p_{ij}>0}p_{ij}\log_2\frac{p_{ij}}{a_i b_j},
 \qquad
 S_2(M)=-\sum_{\lambda_i>0}\lambda_i\log_2\lambda_i.
$$

For each positive cell, its row and column sums dominate the cell.
Both are therefore strictly positive. Lean expands the logarithm of
the quotient only in that case. For a zero cell the contribution is
zero, including when an entire row or column vanishes.
`measured_eq` proves agreement with the difference of Shannon entropies.

The spectral theorem supplies the Hermitian eigenvalues, counted with
multiplicity. Positivity excludes negative ones. For a zero eigenvalue
the corresponding term in the entropy vanishes. `spectral_eq` identifies
the positive-support formula with [von Neumann entropy](CQC/CoverSpectrum.lean).
The same result applies to the [two partial traces](CQC/CoverState.lean).

## Scope of the application

The inputs are four unitary matrices whose columns are the bases, two
overlap conditions with squared moduli $1/2$ and $1/3$, a complex
positive semidefinite matrix on the six product indices, and trace one.
[SupportRegions](certificates/CQC/SupportRegions.lean) concludes the
inequality for those data in the formulas above.

* `closed_regions` applies if one qubit mean vanishes, if both have
  absolute value at most $1/5$, or if either has absolute value at least
  $1999/2000$. It has no further comparison hypotheses.
* `from_rectangle_inputs` allows arbitrary means. It uses both
  comparison hypotheses of [the joint theorem](Regions.md).

## Checks

In [RankExample](RankExample.lean) the matrix is diagonal in the product
basis, with entries $1/2$ at $(0,0)$ and $(1,1)$ and zero elsewhere.
The checks establish positivity, trace one, the two occupied positions,
the Born law, an empty third column, entropy one bit and measured
information one bit. [Further tests](ExplicitBitsAcceptance.lean) include
a table with one occupied cell and the entropy of the zero matrix.
The latter tests just the spectral formula, which does not require unit
trace.

Build the following modules before running the [regional replay](Regions.md)
so that its output library contains `CQC.ExplicitBits`.

~~~sh
lake build CQC.ExplicitBits
lake env lean -s131072 -DwarningAsError=true ExplicitBitsAcceptance.lean > support-check.txt
lake env lean -s131072 -DwarningAsError=true RankExample.lean >> support-check.txt
cmp support-check.txt support-axioms.txt
~~~

With `out` from that replay, use the following to check the application.

~~~sh
lake env sh -c 'LEAN_PATH="$1/regions/lib:$LEAN_PATH" lean -s131072 -DwarningAsError=true --root=certificates certificates/CQC/SupportRegions.lean' sh "$out" > support-region-check.txt
cmp support-region-check.txt certificates/support-region-axioms.txt
~~~

The [formula and example reports](support-axioms.txt) and
[application reports](certificates/support-region-axioms.txt) list the
logical dependencies. The physical and comparison hypotheses are in
the theorem statements.

Nazeeh Abdul-Hadi directed the investigation. Codex proved these
identities and examples using the spectral, entropy and Born-table
development of the companion proof.
