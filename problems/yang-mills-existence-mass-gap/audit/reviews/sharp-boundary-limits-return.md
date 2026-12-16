# Review of the spectral alternative at the light cone

**Verdict.** The packet passes the independent mathematical check of Sections 5–6 and their dependencies in Sections 1–4. No gap follows from flatness alone. The asserted additional condition is an equivalence in a fixed theory under the stated hypotheses and the zero-average branch. It is unproved for the proposed Yang–Mills construction.

Reviewed workspace Stack+ packet `10c84cfdcda28e01bb0f253cb9a86b7bc8b66c93aa939587e6dcab58124b2048`, artifact `work/dilation/sharp-boundary.tex` SHA-256 `dbf0ee512d9d00a3f08429879838b19c95477e00867774632cc9a17a3a10c281`. I read the pinned copies of the evidence files in the packet. I also checked the null-projection implication directly against `paper/null-spectrum.tex` Theorem 1.2 in the private project and the role of the four cited EveryPhase Lean files under the local upstream checkout. The proof here is analytic. It is distinct from any formalization of the source theory.

**Minor wording issue, lines 181–184.** “The latter include a gap” could imply a proof of a gap. The intended observation is that a gap is sufficient for this branch and all the moment conclusions, while integrability alone need not exclude positive support arbitrarily close to zero. Replacing the phrase by “The second alternative is compatible with a gap” resolves the ambiguity. The estimates and the explicit limitation at lines 812–858 already give the correct interpretation.

## Inputs and iteration

- Lines 74–179, 223–277. The sign convention for the time charge agrees with the null and transverse papers. The null-projection theorem gives a positive logarithmic lower limit for any nonzero punctured-null projection, with a change of upper reference scale contributing only a bounded numerator. Consequently `L=0` excludes the full null projection including the stress sector, with centering removing the stress vacuum. The infrared-density packet (122226a1…) requires the same real wedge condition, ordered Euclidean heat insertion, fixed-sector identification, positivity, trace threshold and local Lorentz generators as stipulated here. Its C¹ result gives `a(s)=O(s)` after averaging, hence fourth-power cumulative weight. Its radial operators preserve the filtered domain away from E=0. The initial step thus matches transverse-weight (441929e0…) Theorem 1.2. This step does not need any uniform approximation of a Schwartz word by increasing compact supports.
- Lines 280–398. The fourth-rank contraction uses one factor s before squaring. A nonzero rest spin-two selection requires maximal boost weight at least two, and the symmetric cubic selection requires three. Applying the filtered estimates to the finitely many covariant components is legitimate because the current actions precede the annular filter. Integration of the rest inequality uses `sqrt(r_Z)/s→0`, supplied by `a(0)=0` and `r_F=O(s³)`. Thus `r_Z=O(s^(4+α))` and the coefficient `−sqrt(s)/6` in improved-charges (abb5dbf4…) lines 454–459 has precisely the same order after squaring. No interchange of an energy projection with an unbounded current is required.
- Lines 400–468. The norm square scales as `R^(6−2(2+α)−2−4+1−3)=R^(−6−2α)`, giving the required charge exponent `2+α` after taking the square root and multiplying by R. This is an all-real-R estimate from the pointwise density. The dyadic norm sum in improved-charges Proposition 3.1 is unnecessary here. Only the family commutator estimate is used, and its proof applies at every real radius. The first word has total coordinate bound `2D₀R`; the second has spacelike margin at least `(D₁−2D₀−1−sup|supp g|)R` from the charge. The fixed plateau and D₁ in the text meet these bounds before choosing the translation range. The constants may depend on the chosen compact word or growth family. The sign and support quantifiers agree with transverse-weight Theorem 1.1.
- Lines 478–549. Each projected vector in the radial error is of norm `O(s^((1+α)/2))` because its packet has no null component. The two products give the displayed exponent. The logarithmic curvature inequality is only used on the positive set. A slope larger than the entire integrable tail of the negative curvature is strictly positive from then on, so the positive component does not end at a finite zero. Otherwise the positive variation of log max(1,x) is bounded on a final half-line. For each fixed finite family of filters the intersection argument takes place in a Fréchet space. The compact-test estimate gives a residual set of zero liminf for the scaled projected norms. On that set the dichotomy upgrades liminf to boundedness. Differences of residual members cover the entire space. Thus each half-power gain applies to every finite sum before the next step. There is no interchange of infinitely many estimates with a varying test.

## Removing the filters

- Lines 555–576. The skew radial commutator has the scalar adjoint `(s∂s+1)` on densities with respect to ds, by testing on the open half-line. Polarization and domain stability therefore propagate flatness to every logarithmic derivative. Each ordinary derivative is a finite linear combination with a factor `s^(−j)`; arbitrarily many available powers absorb it. The multiplier from the 00 projector is `(2/3)|p|⁴/s²`; after inserting `s²a(s)` the annular scalar integral is smooth and bounded below near zero. This also works with a compact test that equals one on a smaller fixed annulus.
- Lines 584–625. The scalar measure is absent at energies below μ by the trace law. The spin-two 00 weight has no inverse s powers left after writing the density as `s²a(s)`. The original compact charge vacuum norm therefore decays to every power by the same scaling used for the improved charge, and its commutator is exact. The Schwartz truncations have uniform second and fourth vacuum bounds since they converge in all seminorms of that one fixed test. For spacelike translations the two crossed product norms are bounded by the fourth vacuum bounds using locality and Cauchy–Schwarz. The analytic curve gives the claimed estimate with any fixed exponent below one. Even the single choice 1/2 in the transverse paper suffices for rapid decay. The lower endpoint of `[1/R,2/R]` excludes any vacuum component. The dyadic sequence `R=2^l/v`, starting at l=1, covers `(0,v]` and gives a geometric sum at every strictly positive requested decay order. The zero order is trivial. This controls precisely the range where the packet estimates were not uniform.
- Lines 629–679. The continuous linear maps with normalization `u^(−q)` are pointwise bounded because the previously proved *squared*-mass density can use an exponent larger than 2q. Uniform boundedness on Schwartz space is valid for a family indexed by all real `0<u≤1`. The compact reference filter covers the intersection with the forward cone. Two hemispheres suffice for d≤h, including zero spatial momentum. For d>h the direction is defined since `s≤u<h²/16`. The cap radius `h/(10d)` gives `|p_perp|²≤h²/25`, and the light-cone component bound produces the indicated compact reference band. The cap count and changes of tensor labels/tests cost fixed powers for each chosen q. For d≥1 take common time derivatives of the original test while keeping the exponent m in (5.1) fixed. This gives summable large d. For d<1 choose q before m and then δ smaller than 1/(2m). The dyadic norm loss is at most `u^(−δm)`. The small-energy estimate is available to arbitrary order *after* choosing this δ. Consequently it also controls the remaining `E≤2u^δ`. This order of choices avoids any assumed bound on m as q increases.
- Lines 681–721. There is no null vector left in the vacuum complement. Dyadic masses give the domain of every inverse power. Truncating inverse multipliers and applying uniform boundedness proves the seminorm version without assuming closed graph bounds in advance. On the complement `S^(1/2)≤H` transfers inverse powers to the heat estimate. For a strictly time-ordered positive-time point word, use the invertible transformation to consecutive translation variables. Each Fourier multiplier is exponentially small at positive energy with strictly positive padding. The cutoff extensions in lines 698–702 agree on a neighborhood of the product of closed cones, not only on their interiors. Hence any cone-supported distributional components and their derivatives are unaffected. Pairing against a strictly ordered negative-side word gives its continued Wightman distribution as the scalar product. Equivalently, smearing both sides by the cone extensions gives the same Gram matrices, by the consecutive-variable spectral condition, and the same reconstructed vectors by density. For two fixed finite sets of distinct points choose a small generic spatial tilt avoiding finitely many hyperplanes for both signs. The minimum of the finitely many projected internal gaps is positive. For a relative spatial shift x and time lag t, the two tilted lags have the form `c t ± b·x`, so one is at least `ct`. The fixed shifts and padding are absorbed for large t. The tensor-label changes are fixed for the two tilts, and spatial translation commutes unitarily with the heat operator. Thus the estimate really is uniform under arbitrary relative spatial translations. Coincident points are outside this assertion. Conversely the annular test suppresses the vacuum, and finite `S^(−1/2)` norm dominates the inverse cubic integral. Integer inverse powers in the theorem imply that case by splitting at s=1.

## Wedge cost and interpretation

- Lines 724–804. The wedge half-space packet (18c15f82…) assumes the same real-time fields, sign-adjustable translation charge, unique vacuum and nontrivial complement. Compact-product vectors are total here by Schwartz continuity and compact approximation. At parameter a=0 its `L_a` is the stated product norm with the vacuum removed; the ordered derivative lists and the entry `−Box T23−∂2∂3 Θ/3` match. The half-space convention uses a spatial upper generator in the phase, whereas the present P₂ is lower. Their signs disappear in the absolute value. In both places both adjoint entries are counted, or harmless fixed factors can be absorbed if entries coincide. The hypothesis for a uniform response in half-space Theorem 1.2 is `m=0`, and arbitrary large supports at each R are allowed here as there.
- At large N, `∫s^(−2−N)dρ₂` is finite near zero by flatness and at infinity by temperedness. The estimate is `d_R≤C_N R^(1−N) J`. Choosing N after p,n proves rapid decay for each fixed polynomial budget. A fixed positive response costs at least a fixed positive multiple of `R^(N−1)` for each sufficiently large N, giving divergence after division by any prescribed power. With m>0 the vacuum centering and cone bound give `d(R)≤1/(mR)`. This shows equivalence of the stated *absolute* approximation criterion, because for m=0 one has `d(R)≥c_*` while `d_p(R)→0`. No optimizer or relative approximation is needed. The sequence is taken after fixing a single p.
- Lines 812–858. The positive measure `s² exp(−1/s)ds` has no empty interval at zero. The change of variable and incomplete factorial sum correctly rule out an exponential-in-order bound for its inverse moments. This is a measure diagnostic, not a Wightman countermodel. The charged stress and phase identifications remain assumptions. The four cited EveryPhase files exist in the local pinned checkout; their physical roles agree with the conditional discussion. Neither the existence of a norm comparison for the same selected phase and all product probes, nor the actual zero-average branch or trace threshold for those groups, follows here. The order is fixed-period extraction, volume extraction, character prescription, then the infrared tests in that same representation. The finite-energy witness follows from nontriviality and simplicity by countable union of positive bounded energy windows.

## Independent controls

These deterministic tests gave a reference boost range 0.5052–2.0110 in units of h in 30,000 cases across both regimes. The 625 exact rational exponent tests and 3,000 opposite-tilt tests passed. They check the numerical constants separately from the analytic proof.

```python
from math import sqrt,sin,cos,hypot,exp,log,atan,pi
from random import Random
from fractions import Fraction as Q
rand=Random(19817)
h=.014
lo,hi=float('inf'),0
for i in range(30000):
 d=h*10**rand.uniform(-8,8)
 E=(1+rand.random())*d
 s=min(h*h/16,E**2)*rand.random()
 p=sqrt(max(0,E**2-s))
 if d<=h:
  a=p*rand.random()
  gam=h/d
  Ep=.5*(gam*(E+a)+(E-a)/gam)
  assert h/2<=Ep<=2*h
 else:
  gam=d/h
  z=(h/(10*d))*rand.random()
  plus=E+p*cos(z)
  minus=(s+(p*sin(z))**2)/plus
  Ep=.5*(gam*minus+plus/gam)
  assert h/2<=Ep<=3*h
 lo=min(lo,Ep/h)
 hi=max(hi,Ep/h)
print('dimensionless boost range',lo,hi)
for j in range(25):
 alpha=Q(j,2); lam=alpha+Q(1,2)
 charge=6-2*(2+alpha)-2-4+1-3
 assert charge==-6-2*alpha
 assert 2+alpha-Q(1,4)-(1+lam)==Q(1,4)
 for p in range(25):
  N=j+p+2
  assert 1-N+p < -j
  m=1+max(j,p)**2; delta=Q(1,4*m)
  assert j+2-delta*m>j+1
print('625 rational moment and wedge exponent checks')
# The two signs of a generic spatial tilt use the same longitudinal component.
d=[.031,-.027,.013]
c=(1-sum(z*z for z in d))**.5
for j in range(3000):
 x=[rand.uniform(-1e8,1e8) for i in range(3)];tau=10**rand.uniform(-1,7)
 v=sum(a*b for a,b in zip(x,d))
 assert max(c*tau+v,c*tau-v)>=c*tau
print('3000 tilted separation checks')

```
