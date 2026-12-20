# Independent review of the binary momentum-density test

Reviewed the December 2026 manuscript and controls in Stack+ packet
`0f69b2a2bb10a51bdcbffc61f6dc28d4327b91ca37dbe2e19d42c6732e29e27a`.
The `verify --current` checks before and after review returned verified
integrity and no stale files. The pinned manuscript SHA-256 is
`9202d0dfd3532b43e58b6157e2464f2363284d09394e06bfba59e51f7e08d25e`.
Line numbers below refer to that [TeX](../../paper/binary-stress.tex)
unless another file is named.

## Verdict

**Accept as a conditional reduction.** I found no blocking mathematical
divergence from the stated theorems. The argument converts a calibrated
binary measurement of periodic link configurations into a continuum
spectral integral. It requires exact probabilities at an increasing
number of lags. The second, coefficient-free sign measurement adds finite
history assumptions. The last section changes the experiment to a
selected infinite history with a specified physical embedding.

| Issue and severity | Evidence and consequence | Observation that would settle it |
| --- | --- | --- |
| Open infrared estimate. Critical for a solution of P12, acknowledged in lines 56–72 and 1448–1454. | The limit in lines 187–204 is an identity with a nonnegative integral. No upper estimate makes it zero. An arbitrarily small positive value is compatible with spectrum accumulating at zero. | For every required group, on an admissible common construction, prove that the ordered limit is zero for some fixed physical $g>0$, or supply an independent sufficient infrared bound. The construction must also meet the axiomatic existence standard of [Jaffe and Witten, Sections 3–4](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf). |
| Fixed-lag false inference. High if used as evidence of a gap, correctly limited in lines 1180–1196. | Even an $a^{10-o(1)}$ upper bound at one fixed lag can survive gaplessness. The exact model below has a positive leading compression and energies decreasing to zero. | Under the selected-history hypotheses, a defect smaller than every power along a subsequence suffices. At admissible increasing lags, an upper bound of order $a^{10-o(1)}$ contradicts the gapless lower bound. |
| Wilson normalization source coverage. Low, no evidence of a mismatch. | Lines 563–564 cite `Extraction/LatticeFamily.lean` 68–83, which identifies the expectation against `law`. The definition of `law` itself is imported outside the packet. The pinned companion conventions agree with lines 94–100 by $\lVert U-I\rVert^2/2=1-\operatorname{Re}\operatorname{Tr}(U)/d_G$. | To independently certify that last definitional equality in the Lean source, include the defining Wilson action, face count and probability law at the same revision. For this review I accepted the stipulated external convention. |

## Construction, phase and units

- **One witness, lines 517–559.** `Independent/ConstructionRun.lean` 14–31
  fixes the family before extraction. `Nonperturbative/Continuum.lean`
  26–48 gives the refined order, table, final witness, almanac,
  full-mesh positional convergence and core together. `Independent/Core.lean`
  18–23 ties the trace and reconstruction to those choices.
  `Spec/Closed.lean` 19–73 keeps the stress on the same quotient.
  `Euclid/Null.lean` 74–91 and 138–168 allow a real lift and finite
  character projection. `Euclid/Stress.lean` 31–70 identifies its
  quotient class. `Source/Construction.lean` 42–127 and `Source/Local.lean`
  91–130 then give actual real, local, invariant cylinders translated
  without retuning. Time reflection of the *whole* cylinder is essential.
- **Cutoffs, lines 561–598 and 793–824.** `Lattice/Scale.lean` 28–43,
  67, 99–109 and 164–184 give $h\,\mathrm{side}=P_p$ and physical
  coordinates. `RG/History.lean` 107–118, 213–218 and 234–240 supply the
  positive coupling band and logarithmic column cost.
  Applying `Source/Insertion.lean` 77–114 to the inverse terminal column
  goes from the fixed reference vector to the bare coefficient. The sum
  of column log costs divided by $\log(1/h)$ tends to zero by a weighted
  average of $J_j^{-2}$. Fixed grade rescalings cost powers of $b_N$.
  The remaining factor is $h^{-4}$. Thus the stated choice of $L$ and
  positive limiting stress norm imply $B(0)=h^{8+o(1)}$.
- **Spatial ties.** `FullVolume/Profiles.lean` 25–36 and `Strings.lean`
  52–58 give the inner limit at separated positions through coordinate
  ties. `FullVolume/Literal.lean` 62, `Discrete.lean` 48–52,
  `Skein.lean` 18–24 and `Cohort.lean` 37 give a common Lipschitz
  estimate by telescoping steps of size $h$ on a separated neighborhood.
  It extends the generic volume limit of `Extraction/Limits.lean` 57–68
  to the reflected axial pair. No diagonal in period and mesh is needed.
- **Full Hamiltonian, lines 602–791.** `Phase/Mixture.lean` 65–91 and
  113–149 give full support, whole-word averaging, null equality and the
  translation law in every character. The positive designated trace
  asymptotic in `Integration/ManuscriptTraceTests.lean` 61–75,
  `TraceExtension/LogScaling.lean` 73–75 and `WilsonTrace.lean` 47–55
  rules out a scalar trace in the common quotient. A one-dimensional
  character chamber would factor every separated word by slab
  composition and continuity, contradicting that fact. `OS/Slabs.lean`
  19–31 and 101–154 constrain label size and buffers independently of
  spatial diameter. `EveryPhase/Pack.lean` 94–155, `Extension.lean`
  51–69, `Next/BOUNDARY/Core.lean` 198–214 and `EveryPhase/Projection.lean`
  35, 94–100 and 124–126 identify the full chamber with the physical
  representation, with heat multiplier $\exp(-sE)$ and simple ground.
- **Ward comparison.** The total word assumptions match `ward-gap.tex`
  108–158. Rotating a spanning set of contractions in a small cap yields
  $M_{01}\ge M_{00}$. Conversely a hole for $J$ gives the same hole
  for all $T_{j0}$. Spatial derivatives of their pairings cost a bounded
  $P_j e^{-\rho H}$ by the cone condition. Conservation forces the same
  exponential rate for the Laplace transform of the positive measure
  $E\,d\nu_{00}$. This gives $M_{00}\ge M_{01}$ even for accumulation at
  zero. The prior comparison gives $m\le M_{01}\le2m$. This uses the
  total vacuum representation. No estimate for separately appended
  charged superselection sectors follows. Continuity in the character
  of the filtered weight follows by polynomial approximation in
  $e^{-E}$. Full support then promotes an averaged zero to zero at
  every character, including non-atoms.

## Measurement and coalescing lags

- **Lines 260–300.** The real trace has null level sets by connectedness
  and the [analytic zero-set theorem](https://arxiv.org/abs/1512.07276).
  The conditional rank is uniform. Conditioning on the complement of
  both spare links gives a product law because no face contains both,
  and the thresholds depend only on that complement. The conditional
  sign product is therefore $(\Theta X)\tau_sX/L^2$.
- **Lines 305–379.** Positive coupling makes the exponential Gram kernel
  positive. The commuting spatial gauge projection and the two spatial
  half weights preserve positivity. With the earlier endpoint as row,
  increasing the displacement by $h$ multiplies each trace term by
  $\lambda_i/\lambda_j$. Hence $E=h^{-1}\log(\lambda_j/\lambda_i)$
  can have either sign at finite period. The fixed endpoint transforms bound
  the $4\rho$ absolute exponential moment. Interior transforms pass by
  uniform integrability and determine each weak limit. The same argument
  applies to the volume limit. The earlier continuum pad $t-2\rho$
  supplies the negative endpoint.
- **Lines 381–504.** On the unit disk the conformal map has imaginary
  part bounded by $\rho$. The Taylor tail is bounded after multiplication
  by $e^{-\rho|x|}$. In $|E|\le1/(2h)$ the substitution enlarges
  $|E|$ by at most $e^{1/2}<2$. Outside, the log of the weighted
  polynomial bound, up to an additive constant, is at most
  $(\log 2/8-7/16)\rho/h<-\rho/(4h)$. The $4\rho$ moment thus controls
  the squared error even for negative differences. This permits
  $n\sqrt h\to0$ with $n\to\infty$ and $nh\to0$. The growth test in
  `finite-window.tex` 102–139 uses $n\sqrt h\to\infty$. The finite-difference lower
  bound on coefficient growth explains why ordinary entrywise errors
  cannot replace the positive measure argument.

## Sixteen-square alternative

**Lines 826–1131.** I used the finite trajectory hypotheses separately.
The four oriented averages use eight incident links and 32 distinct outer
links. The sign transforms almost surely because its analytic argument
takes nonzero values. In the additive law the clover is the equally
oriented four-face average. The radial integration by parts in
`ball-information.tex` 1664–1699 and 2232–2252 costs
$O(R)O(R^{-4})=O(R^{-3})$ for any fixed inner offset. The leading
cross-covariance is $I/(2R^2)$ per color. The spatial sign condition
leaves precisely two products, whose sum is the sole exchange-even
direction. Its sign has nonzero quadratic coefficient by the expectation
of the absolute argument. Conditional Gaussian standard deviation is
the norm of a standard vector in $2\dim\mathfrak g$ dimensions, with
an integrable reciprocal.

The local comparison in `ball-information.tex` 1204–1235 puts its lower
size bound on the enclosing scale. A fixed connected inner box and a
disjoint annular tree are allowed. The period condition holds since
$P_p/h$ outgrows $8b^\nu$. With $R\le b^{\nu/200}$, both
$b^{-\nu/8}$ and the $O(b^{-1/4})$ sign error are $o(R^{-4})$.
Normalizing by $q^4$ leaves only the loss $r^{-4}$, absorbed by powers
of $H$. This supplies the initial singular-value input in
`physical-shells.tex` 1566–1580, 1822–1863, 2113–2159 and 2208–2228.
The reflected column bound and residual estimates there at 2425–2463
then give the claimed one-dimensional matching. Moving a real lag
between arguments by translation keeps the residual at time $t$.
A thermal contraction estimate on that residual would be invalid.

## Selected history and charge assumptions

**Lines 1133–1348.** The further hypotheses in `physical-shells.tex`
2380–2411 and 2584–2634 identify the centered 21-dimensional span
inside the auxiliary space through the same phase and heat. The
auxiliary Hamiltonian elsewhere is immaterial. The indicator defect
is $-2\langle v,Q_gv\rangle$ before its positive part. A spectral
hole on the span or a positive definite compression bounds the defect
by a constant times the squared residual $a^{10-o(1)}$. At $q=1$
strict positivity on the span follows from absence of a zero atom
and finite dimension, even if $m=0$.

For the lower bound, the same randomized partition labels at all lags
work because the joint trace law has no diagonal mass on the disjoint
copies. The factor after rounding is $1/(2L^2)$. A positive earlier pad
gives polynomial density and uniform convergence of the finite-difference
multiplier after heat damping. A fixed degree $k$ then costs $a^{-k}$
in supremum norm, yielding $a^{8+2k+o(1)}$. For common grid lags
$d_i\to\infty$ with $d_i=o(\log(1/a))$, fixed mass in
$[l,L]\subset(0,g)$ contributes order at least $e^{-d_iL}$ against
a possible $O(e^{-d_i g})$ cost. The former is $a^{o(1)}$.

**Lines 1350–1424.** This result requires the entire real-time input of
`curl-weight.tex` 196–280, including local spectral affiliation,
bounded-energy forms, and the angular charge action on compact words
with tensor indices and orbital derivatives. The Euclidean translation
identity alone does not establish those conditions. With that input,
`curl-weight.tex` 140–154 gives the $D^{-10}$ lower bound at energy
scale $1/D$. Exterior multiplication by spatial momentum has squared
norm at most $E^2$, so $d\sigma_C\le3E^2\,d\sigma_J$ by rotations.
The dyadic multiplier hence gives at least a constant times $D^{-8}$
on the padded momentum density. All lags are integer physical lengths.
For $D\asymp a^{-1/5}$ the projection error $a^{1-o(1)}$ is
$o(D^{-4})$ in the square-root multiplier norm. Rounding yields
$a^{48/5+o(1)}$, whereas a physical gap yields the $a^{10-o(1)}$
upper bound. No extra charge law was used in the main theorem.

## Independent checks

Both commands passed with assertions enabled.

```sh
python3 -B work/ym20/stress-towers/binary_stress_check.py
python3 -B work/ym20/binary_stress_audit.py
```

The supplied controls include 1,536 signed-axis tests, 3,969 conditional
pairs, 16,384 periodic paths, 441 Taylor coefficients and 1,408 dyadic
bounds. The [independent script](../../binary_stress_audit.py) imports none
of their code.

1. A three-state chain with $h=1/9$, $P=8$ and an asymmetric marked
   strip agrees exactly with the spectral formula on 17 lags. Reversing
   the energy sign or the moved residual shift fails at every nonzero
   lag. A forward shift increases the thermal residual norm.
2. For two conditional $\mathrm{SU}(2)$ links with central staples and
   $\beta=1/2$, direct Haar quadrature gives sign product
   $-0.133333333$ against target $-2/15$. Using untilted ranks gives
   $-0.832633436$.
3. A finite four-dimensional Gaussian frequency sum at $R=8$ gives
   $R^2$ times the clover/annulus covariance $0.480265620$. The absent
   constant mode contributes $0.019625992$ in the comparison with
   $1/2$. In frequency variables $u_j=2-2\cos p_j$, the diagonal
   curl multiplier is $(u_a+u_b)/\sum_j u_j$. Averaging the four
   shifts over frequency signs introduces $(1-u_a/4)(1-u_b/4)$.
   Removing orientation signs changes the factor to $u_a u_b/16$ and
   gives $0.000000197$. This finite calculation supplies no continuum
   error certificate.
4. For a gapless spectral control take $z=e^{-E}$, weight one at $1/4$
   and weights $2^{-j}$ at $z_j=1-2^{-j-1}$ for $j\ge1$. There is no
   atom at energy zero. For $g=\log 2$, the unnormalized $Q_d$ form on
   the constant vector equals $47/336$ at $d=1$ and
   $-25149077/564408320$ at $d=3$. At $d=1$ weighting the measure by
   $(z-1/4)^2$ gives $-109/7440$. On the low-energy atoms
   $a/2\le z_j^a-(1/4)^a\le4a$ for $0<a\le1$ by the mean value theorem.
   Their original form sums to $-1/21$. Thus the bounded difference
   $a^4(z^a-(1/4)^a)$ has a strictly negative form of order $a^{10}$.
   This example tests the spectral inference only.

The review accepts the upstream mathematical results under their
own hypotheses, as allowed by the review brief. It does not certify
the upstream prover build, verify the additional history or charge
hypotheses on a particular trajectory, or give an infrared estimate.
