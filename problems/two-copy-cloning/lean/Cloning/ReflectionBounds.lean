import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlled reflections and the real two-coordinate comparison

The main input is the predicate `RealTests`. It asks for the
two-dimensional inequality on the real three-slot normals of the paper.
It does not assume an inequality for complex four-slot controls.

* `RealTests.boundary` and `RealTests.above_reuse` supply the rank-one
  boundary comparisons and the strict pivot threshold from this chart.
  `RealTests.affine` uses the explicit direction (2,-4,1,0). The cycle
  comparison `uniform_cycle` works directly at the cubic root.
* `Slots.of_complex` keeps the joint restriction on the two complementary
  lengths in the complex slot plane. `Slots.transfer` uses the stated
  polynomial tests to control all three majorants and localizes any
  contact of the even majorant. `Slots.rigidity` gives the retained
  lengths at a contact when the second boundary comparison is strict.
  The entrywise estimates also apply to complex quadratic forms.
* `RealTests.compression_all` proves the strict threshold for the
  projection argument through y = 16/5. `projection_slope` proves the
  sign needed at a stationary compression from its moment identities.

The physical reduction, the sign decomposition, the global proof of
`RealTests`, and the finite polynomial covers are external inputs. The
projection argument's differentiation, curvature and interval exclusion
are outside this module. No conclusion about arbitrary decoders is assumed.
-/

namespace Cloning.ReflectionBounds

noncomputable section

open scoped ComplexConjugate

/-- Squared length remaining in the complementary plane. -/
def room (a : ℝ) : ℝ := (3 - a^2)/2

/-- Signed overlap parameter. Its square enters the determinant. -/
def gap (a b : ℝ) : ℝ := (1 - a*b)/2

/-- Magnitude in the normalization of the ellipse. -/
def amplitude (z : ℂ) : ℝ := Real.sqrt 2 * ‖z‖

/-- The two vectors have coordinate magnitudes (x,y) and (z,w).
The retained coordinates are the first and the last. -/
def Slots (ρ η d I J : ℝ) : Prop :=
  ∃ x y z w : ℝ, I = x^2 ∧ J = w^2 ∧ ρ = x^2 + y^2 ∧
    η = z^2 + w^2 ∧ |d| ≤ x*z + y*w

theorem room_amplitude (w : ℂ) : room (amplitude w) = 3/2 - ‖w‖^2 := by
  unfold room amplitude
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem gap_amplitude (w z : ℂ) :
    gap (amplitude w) (amplitude z) = 1/2 - ‖w‖*‖z‖ := by
  unfold gap amplitude
  rw [show Real.sqrt 2 * ‖w‖ * (Real.sqrt 2 * ‖z‖) =
    Real.sqrt 2 ^ 2 * (‖w‖ * ‖z‖) by ring,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

/-- Reverse triangle inequality for the removed coordinate followed by
the triangle inequality for the two remaining coordinates. -/
theorem Slots.of_complex (x y z w u v : ℂ)
    (hu : 3/2 - ‖u‖^2 = ‖x‖^2 + ‖y‖^2)
    (hv : 3/2 - ‖v‖^2 = ‖z‖^2 + ‖w‖^2)
    (huv : conj x*z + conj y*w = ((1/2:ℝ) : ℂ) - conj u*v) :
    Slots (room (amplitude u)) (room (amplitude v))
      (gap (amplitude u) (amplitude v)) (‖x‖^2) (‖w‖^2) := by
  rw [room_amplitude, room_amplitude, gap_amplitude]
  refine ⟨‖x‖, ‖y‖, ‖z‖, ‖w‖, rfl, rfl, hu, hv, ?_⟩
  have h := abs_norm_sub_norm_le (((1/2:ℝ) : ℂ)) (conj u*v)
  rw [← huv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2),
    norm_mul, Complex.norm_conj] at h
  have g := norm_add_le (conj x*z) (conj y*w)
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj] at g
  exact h.trans g

section Geometry

variable {ρ η d I J a b L M ν : ℝ}

theorem Slots.lengths (p : Slots ρ η d I J) :
    0 ≤ I ∧ 0 ≤ J ∧ I ≤ ρ ∧ J ≤ η := by
  obtain ⟨x, y, z, w, rfl, rfl, rfl, rfl, _⟩ := p
  exact ⟨sq_nonneg x, sq_nonneg w, le_add_of_nonneg_right (sq_nonneg y),
    le_add_of_nonneg_left (sq_nonneg z)⟩

theorem Slots.overlap (p : Slots ρ η d I J) : d^2 ≤ ρ*η := by
  obtain ⟨x, y, z, w, _, _, rfl, rfl, h⟩ := p
  have hsq := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  linarith only [hsq, sq_nonneg (x*w - y*z)]

theorem ellipse_identity (a b : ℝ) :
    4 * (room a * room b - gap a b ^ 2) = 8 - 3*a^2 - 3*b^2 + 2*a*b := by
  unfold room gap
  ring

theorem Slots.ellipse (p : Slots (room a) (room b) (gap a b) I J) :
    0 ≤ 8 - 3*a^2 - 3*b^2 + 2*a*b := by
  rw [← ellipse_identity]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr p.overlap)

/-- Weighted two-coordinate Cauchy inequality. The omitted square is
(L*x*y - M*z*w)^2. This proof includes zero weights and collinear vectors. -/
theorem Slots.joint (p : Slots ρ η d I J) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    L*M*d^2 ≤ (L*I + M*J) * (L*ρ + M*η - (L*I + M*J)) := by
  obtain ⟨x, y, z, w, rfl, rfl, rfl, rfl, h⟩ := p
  have hsq := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  linarith only [sq_nonneg (L*x*y - M*z*w),
    mul_le_mul_of_nonneg_left hsq (mul_nonneg hL hM)]

theorem Slots.larger_root (p : Slots ρ η d I J) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    L*I + M*J ≤ (L*ρ + M*η + Real.sqrt ((L*ρ + M*η)^2 - 4*L*M*d^2))/2 := by
  have h : (2*(L*I + M*J) - (L*ρ + M*η))^2 ≤ (L*ρ + M*η)^2 - 4*L*M*d^2 := by
    linarith only [p.joint hL hM]
  linarith only [Real.le_sqrt_of_sq_le h]

/-- The trace comparison selects the larger root. -/
theorem Slots.cap (p : Slots ρ η d I J) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (htr : L*ρ + M*η ≤ 2*ν)
    (hdet : 0 ≤ ν^2 - ν*(L*ρ + M*η) + L*M*d^2) :
    L*I + M*J ≤ ν := by
  by_contra! h
  have first : 0 < L*I + M*J - ν := by linarith only [h]
  have second : 0 < ν + (L*I + M*J) - (L*ρ + M*η) := by linarith only [h, htr]
  linarith only [mul_pos first second, p.joint hL hM, hdet]

theorem Slots.cap_strict (p : Slots ρ η d I J) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (htr : L*ρ + M*η ≤ 2*ν)
    (hdet : 0 < ν^2 - ν*(L*ρ + M*η) + L*M*d^2) :
    L*I + M*J < ν := by
  by_contra! h
  have first : 0 ≤ L*I + M*J - ν := by linarith only [h]
  have second : 0 ≤ ν + (L*I + M*J) - (L*ρ + M*η) := by linarith only [h, htr]
  linarith only [mul_nonneg first second, p.joint hL hM, hdet]

/-- A supporting line for the total deficit, valid for any slope. -/
theorem Slots.tangent (p : Slots ρ η d I J) {t : ℝ} (ht : 0 ≤ t) :
    2*t*|d| ≤ ρ - I + (η - J) + t^2*(I+J) := by
  obtain ⟨x, y, z, w, rfl, rfl, rfl, rfl, h⟩ := p
  linarith only [sq_nonneg (t*x-z), sq_nonneg (t*w-y),
    mul_le_mul_of_nonneg_left h ht]

theorem Slots.deficit (p : Slots (room a) (room b) (gap a b) I J) :
    (a^2 + b^2 + 4*a*b - 10)/6 ≤ room a + room b - I - J := by
  have h := p.tangent (by norm_num : (0:ℝ) ≤ 1/2)
  have h' := neg_le_abs (gap a b)
  unfold room gap at *
  linarith only [h, h']

theorem Slots.deficit_sq (p : Slots ρ η d I J) (hs : ρ + η ≤ 3) :
    d^2/3 ≤ ρ + η - I - J := by
  obtain ⟨_, _, hi, hj⟩ := p.lengths
  have hex : 0 ≤ ρ + η - (I + J) := by linarith only [hi, hj]
  linarith only [p.joint (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1),
    mul_nonneg (show 0 ≤ 3 - (I + J) by linarith only [hs, hi, hj]) hex]

/-- The tighter pivot pair needed at the lower transition. -/
theorem Slots.split (p : Slots (room a) (room b) d I J) :
    I ≤ room a - d^2/6 ∨ J ≤ room b - d^2/6 := by
  have hs : room a + room b ≤ 3 := by
    unfold room
    linarith only [sq_nonneg a, sq_nonneg b]
  by_cases h : I ≤ room a - d^2/6
  · exact Or.inl h
  · exact Or.inr (by linarith only [p.deficit_sq hs, h])

/-- The higher u-band in the odd and negative-parity tests. -/
theorem Slots.second_cut (p : Slots (room a) (room b) (gap a b) I J) :
    (27*((a+b)/2)^2 - 48)/16 ≤ room a + room b - I - J := by
  have h := p.tangent (by norm_num : (0:ℝ) ≤ 3/5)
  have h' := neg_le_abs (gap a b)
  have he := p.ellipse
  unfold room gap at *
  linarith only [h, h', he]

/-- Upper ellipse root at fixed first coordinate. -/
def tip (a : ℝ) := (a + Real.sqrt (24 - 8*a^2))/3

end Geometry

section Pivots

/-- Cap for the reused digit. -/
def reuse (y : ℝ) : ℝ := 3/2 + y/(4*(y+4))

/-- With parameters (1,r) and (r,1) these are the denominators D and E. -/
def width (y t u : ℝ) : ℝ := (y+4)*t^2 + y*u^2

/-- The two diagonal additions A and R. -/
def addition (y t u a : ℝ) : ℝ := y*(t+u*a)^2 / (4*width y t u)

/-- Factors L₀ and M₀ before taking a Schur complement. -/
def base (y t u : ℝ) : ℝ := y*u^2 / (2*width y t u)

variable {a b y F t u r : ℝ}

theorem width_left (hy : 0 < y) (r : ℝ) : 0 < width y 1 r := by
  unfold width
  positivity

theorem width_right (hy : 0 < y) (r : ℝ) : 0 < width y r 1 := by
  unfold width
  positivity

/-- The same completion works for both pivots even at r=0. -/
theorem pivot (hy : 0 < y) (hw : 0 < width y t u) (a : ℝ) :
    room a + addition y t u a ≤ reuse y := by
  have hc : 4*width y t u * addition y t u a = y*(t+u*a)^2 :=
    mul_div_cancel₀ _ (by positivity)
  have hr : 4*(y+4)*(reuse y-3/2) = y := by
    rw [reuse, add_sub_cancel_left]
    exact mul_div_cancel₀ _ (by positivity)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*width y t u*(y+4) by positivity)
  calc
    0 ≤ ((y+4)*t*a-y*u)^2 + a^2*(y+4)*width y t u := by positivity
    _ = 4*(y+4)*(reuse y-3/2)*width y t u + 2*width y t u*(y+4)*a^2 -
          4*width y t u*addition y t u a*(y+4) := by
      rw [hc, hr]
      unfold width
      ring
    _ = _ := by
      unfold room
      ring

theorem cycle_above_reuse (hy : 26195/10000 ≤ y) :
    reuse y < 2*(y+2)/(y+3) := by
  have h : 0 < y := by linarith only [hy]
  have hpos : 0 < y^2 + 3*y - 8 := by
    linarith only [sq_nonneg (y-26195/10000), hy]
  unfold reuse
  apply (lt_div_iff₀ (by positivity : 0 < y+3)).mpr
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4*(y+4))
  have hr := mul_div_cancel₀ y (by positivity : 4*(y+4) ≠ 0)
  linarith only [hpos, congrArg (fun z : ℝ => z*(y+3)) hr]

theorem lower_box_above_reuse (hy : 0 < y) (hy' : y ≤ 1558/1000)
    (hf : 1587/1000 ≤ F) : reuse y < F := by
  unfold reuse
  apply lt_of_lt_of_le _ hf
  rw [← lt_sub_iff_add_lt']
  apply (div_lt_iff₀ (by positivity : 0 < 4*(y+4))).mpr
  linarith only [hy']

/-- Schur coefficient with a possibly reduced upper bound i on I. -/
def coeff (F A K i : ℝ) : ℝ := K*(F-i)/(F-i-A)

variable {A K i j I : ℝ}

theorem coeff_nonneg (ha : 0 ≤ A) (hk : 0 ≤ K) (hp : 0 < F-i-A) :
    0 ≤ coeff F A K i := by
  have hi : 0 ≤ F-i := by linarith only [hp, ha]
  exact div_nonneg (mul_nonneg hk hi) hp.le

theorem coeff_mono (ha : 0 ≤ A) (hk : 0 ≤ K) (hij : i ≤ j)
    (hp : 0 < F-j-A) : coeff F A K i ≤ coeff F A K j := by
  have hi : 0 < F-i-A := by linarith only [hij, hp]
  apply (div_le_div_iff₀ hi hp).mpr
  linarith only [mul_nonneg (mul_nonneg ha hk) (sub_nonneg.mpr hij)]

/-- Completing one square, keeping the actual length I in the final
charge and using i only in the denominator correction. -/
theorem arm (ha : 0 ≤ A) (hk : 0 ≤ K) (hi : 0 ≤ I) (hii : I ≤ i)
    (hp : 0 < F-i-A) (x z : ℝ) :
    (I+A)*x^2 + 2*Real.sqrt (A*K*I)*x*z + K*I*z^2 ≤
      F*x^2 + coeff F A K i*I*z^2 := by
  have hd : 0 < F-I-A := by linarith only [hii, hp]
  have he : (F-I-A) * coeff F A K I = K*(F-I) := mul_div_cancel₀ _ hd.ne'
  have hs := Real.sq_sqrt (show 0 ≤ A*K*I by positivity)
  refine le_trans (b := F*x^2 + coeff F A K I*I*z^2) ?_ ?_
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hd
    calc
      0 ≤ ((F-I-A)*x - Real.sqrt (A*K*I)*z)^2 := sq_nonneg _
      _ = _ := by
        linarith only [congrArg (fun v : ℝ => v*I*z^2) he, congrArg (fun v : ℝ => v*z^2) hs]
  · exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (coeff_mono ha hk hii hp) hi) (sq_nonneg _))

end Pivots

section Even

/-- Quadratic form of the three by three majorant T₊. The arguments x,
y and z can be real amplitudes or the moduli of complex coordinates. -/
def even (I J A R K H j x y z : ℝ) : ℝ :=
  (I+A)*x^2 + (J+R)*y^2 + (j+K*I+H*J)*z^2 +
  2*Real.sqrt (A*K*I)*x*z + 2*Real.sqrt (R*H*J)*y*z

/-- Polynomial in the numerator data used in the integer checks.
U,V are cleared pivots. The remaining arguments are the numerator of
the slack and the two cleared Schur coefficients. -/
def poly (ρ η d U V n l m : ℝ) : ℝ :=
  4*(n*U)*(n*V) - 2*n*((2*ρ)*l*V + (2*η)*m*U) + (2*d)^2*l*m

theorem poly_identity (ρ η d U V W ν L M : ℝ) :
    poly ρ η d U V (W*ν) (U*W*L) (V*W*M) =
      4*U*V*W^2*(ν^2 - ν*(L*ρ + M*η) + L*M*d^2) := by
  unfold poly
  ring

theorem poly_boundary {ρ η d U V W ν L M : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V)
    (h : d^2 = ρ*η) (hl : L*ρ ≤ ν) (hm : M*η ≤ ν) :
    0 ≤ poly ρ η d U V (W*ν) (U*W*L) (V*W*M) := by
  rw [poly_identity, h, show ν^2 - ν*(L*ρ + M*η) + L*M*(ρ*η) =
      (ν-L*ρ)*(ν-M*η) by ring]
  exact mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hm))

variable {ρ η d I J F A R K H j i k U V W n l m L M : ℝ}

theorem Slots.even (p : Slots ρ η d I J)
    (ha : 0 ≤ A) (hr : 0 ≤ R) (hk : 0 ≤ K) (hh : 0 ≤ H)
    (hi : I ≤ i) (hj : J ≤ k) (hpi : 0 < F-i-A) (hpj : 0 < F-k-R)
    (hl : coeff F A K i * ρ ≤ F-j) (hm : coeff F R H k * η ≤ F-j)
    (hdet : 0 ≤ (F-j)^2 - (F-j)*(coeff F A K i * ρ + coeff F R H k * η) +
      coeff F A K i * coeff F R H k * d^2)
    (x y z : ℝ) :
    ReflectionBounds.even I J A R K H j x y z ≤ F*(x^2+y^2+z^2) := by
  obtain ⟨hi0, hj0, _, _⟩ := p.lengths
  have hcap := p.cap (coeff_nonneg ha hk hpi) (coeff_nonneg hr hh hpj)
    (show coeff F A K i * ρ + coeff F R H k * η ≤ 2*(F-j) by
      linarith only [hl, hm]) hdet
  unfold ReflectionBounds.even
  linarith only [arm ha hk hi0 hi hpi x z, arm hr hh hj0 hj hpj y z,
    mul_le_mul_of_nonneg_right hcap (sq_nonneg z)]

/-- The rank-one inequalities are imposed with the original lengths.
The polynomial may instead use either reduced upper pair. -/
theorem Slots.cleared (p : Slots ρ η d I J)
    (ha : 0 ≤ A) (hr : 0 ≤ R) (hk : 0 ≤ K) (hh : 0 ≤ H)
    (hp : 0 < F-ρ-A) (hq : 0 < F-η-R)
    (hl : coeff F A K ρ * ρ ≤ F-j) (hm : coeff F R H η * η ≤ F-j)
    (hi : I ≤ i) (hj : J ≤ k) (hi' : i ≤ ρ) (hj' : k ≤ η)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W)
    (hn : n = W*(F-j)) (hL : l = U*W*coeff F A K i) (hM : m = V*W*coeff F R H k)
    (hpoly : 0 ≤ poly ρ η d U V n l m)
    (x y z : ℝ) :
    ReflectionBounds.even I J A R K H j x y z ≤ F*(x^2+y^2+z^2) := by
  rw [hn, hL, hM, poly_identity] at hpoly
  have hdet := nonneg_of_mul_nonneg_right hpoly (by positivity)
  obtain ⟨hi0, hj0, hiρ, hjη⟩ := p.lengths
  have hl' := (mul_le_mul_of_nonneg_right (coeff_mono ha hk hi' hp)
    (hi0.trans hiρ)).trans hl
  have hm' := (mul_le_mul_of_nonneg_right (coeff_mono hr hh hj' hq)
    (hj0.trans hjη)).trans hm
  exact p.even ha hr hk hh hi hj (by linarith only [hi', hp])
    (by linarith only [hj', hq]) hl' hm' hdet x y z

end Even

section Boundary

/-- One real rank-one comparison in the two active coordinates.
The variables need not be nonnegative. -/
def Binary (F P A K j : ℝ) : Prop :=
  ∀ x z : ℝ, (P+A)*x^2 + 2*Real.sqrt (A*K*P)*x*z + (j+K*P)*z^2 ≤ F*(x^2+z^2)

/-- The exact scalar inequality obtained by optimizing the first coordinate. -/
theorem binary_iff {F P A K j : ℝ} (hp : 0 < F-P-A)
    (hp0 : 0 ≤ P) (ha : 0 ≤ A) (hk : 0 ≤ K) :
    Binary F P A K j ↔ coeff F A K P * P ≤ F-j := by
  constructor
  · intro h
    have hs := Real.sq_sqrt (show 0 ≤ A*K*P by positivity)
    have h1 : A*K*P ≤ (F-j-K*P)*(F-P-A) := by
      apply le_of_mul_le_mul_left _ hp
      linarith only [h (Real.sqrt (A*K*P)) (F-P-A),
        congrArg (fun z : ℝ => (F-P-A)*z) hs]
    have hc : (F-P-A)*coeff F A K P = K*(F-P) := mul_div_cancel₀ _ hp.ne'
    apply le_of_mul_le_mul_left _ hp
    linarith only [h1, congrArg (fun z : ℝ => z*P) hc]
  · intro h x z
    linarith only [arm ha hk hp0 (le_refl P) hp x z, mul_le_mul_of_nonneg_right h (sq_nonneg z)]

/-- The denominator in the second mixed contribution. -/
def kernel (y r : ℝ) : ℝ := y*(1+r^2)^2 + 16*r^2

/-- The sum of the two squares in j. Monotonicity holds for the sum. -/
def mixed (y r a b : ℝ) : ℝ :=
  (b+r+r*(1+r*a))^2/(4*(1+r^2)^2) +
    y*(b+r-r*(1+r*a))^2/(4*kernel y r)

private lemma two_squares {x y x' y' c d : ℝ} (hc : d ≤ c) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ x') (hy' : y ≤ y') :
    c*(x+y)^2 + d*(x-y)^2 ≤ c*(x'+y')^2 + d*(x'-y')^2 := by
  have hs := add_le_add (pow_le_pow_left₀ hx hx' 2) (pow_le_pow_left₀ hy hy' 2)
  have hp := mul_le_mul hx' hy' hy (hx.trans hx')
  linarith only [mul_le_mul_of_nonneg_left hs (add_nonneg (hd.trans hc) hd),
    mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hc)]

variable {y r a b a' b' F : ℝ}

theorem kernel_pos (hy : 0 < y) (r : ℝ) : 0 < kernel y r := by
  unfold kernel
  positivity

theorem mixed_mono (hy : 0 < y) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ a') (hb' : b ≤ b') : mixed y r a b ≤ mixed y r a' b' := by
  have hk := kernel_pos hy r
  have hc : y / (4*kernel y r) ≤ 1 / (4*(1+r^2)^2) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 4*kernel y r)
      (by positivity : 0 < 4*(1+r^2)^2)).mpr
    unfold kernel
    linarith only [sq_nonneg r]
  have h₁ : b+r ≤ b'+r := by linarith only [hb']
  have h₂ : r*(1+r*a) ≤ r*(1+r*a') :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ha' hr)) hr
  have h := two_squares hc (by positivity) (by positivity) (by positivity) h₁ h₂
  unfold mixed
  simpa only [div_mul_eq_mul_div, one_mul] using h

/-- The whole upper boundary is available, including a vanishing
complementary coordinate. -/
theorem ellipse_tip (h : (gap a b)^2 ≤ room a * room b) :
    b ≤ tip a ∧ (gap a (tip a))^2 = room a * room (tip a) := by
  have he : 0 ≤ 8-3*a^2-3*b^2+2*a*b := by
    rw [← ellipse_identity]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr h)
  have hs : (3*b-a)^2 ≤ 24-8*a^2 := by linarith only [he]
  unfold tip
  constructor
  · linarith only [Real.le_sqrt_of_sq_le hs]
  · have hsq := Real.sq_sqrt ((sq_nonneg (3*b-a)).trans hs)
    unfold gap room
    linarith only [hsq]

theorem rooms_nonneg (he : (gap a b)^2 ≤ room a * room b) :
    0 ≤ room a ∧ 0 ≤ room b := by
  have h : 0 ≤ 8-3*a^2-3*b^2+2*a*b := by
    rw [← ellipse_identity]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr he)
  unfold room
  constructor
  · linarith only [h, sq_nonneg (3*b-a)]
  · linarith only [h, sq_nonneg (3*a-b)]

/-- On the ellipse boundary the two rank-one comparisons use opposite
choices of the distinguished direction. -/
def BoundaryTests (y r F : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (gap a b)^2 = room a * room b →
    Binary F (room a) (addition y 1 r a) (base y 1 r) (mixed y r a b) ∧
    Binary F (room b) (addition y r 1 b) (base y r 1) (mixed y r a b)

/-- Numerical inequalities on a single pair of lengths. -/
def RankBounds (y r a b F : ℝ) : Prop :=
  coeff F (addition y 1 r a) (base y 1 r) (room a) * room a ≤ F - mixed y r a b ∧
  coeff F (addition y r 1 b) (base y r 1) (room b) * room b ≤ F - mixed y r a b

theorem BoundaryTests.rank (p : BoundaryTests y r F) (hy : 0 < y) (hr : 0 ≤ r)
    (hf : reuse y < F) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : (gap a b)^2 ≤ room a * room b) : RankBounds y r a b F := by
  obtain ⟨hra, hrb⟩ := rooms_nonneg he
  obtain ⟨l, hl⟩ := ellipse_tip he
  have hs : (gap b a)^2 ≤ room b * room a := by
    simpa only [gap, mul_comm] using he
  obtain ⟨m, hm⟩ := ellipse_tip hs
  have hm' : (gap (tip b) b)^2 = room (tip b)*room b := by
    simpa only [gap, mul_comm] using hm
  have hw := width_left hy r
  have hw' := width_right hy r
  constructor
  · have h := (p a (tip a) ha (hb.trans l) hl).1
    have hp : 0 < F-room a-addition y 1 r a := by
      linarith only [pivot hy hw a, hf]
    have h₁ := (binary_iff hp hra (by unfold addition; positivity)
      (by unfold base; positivity)).mp h
    linarith only [h₁, mixed_mono hy hr ha hb (le_refl a) l]
  · have h := (p (tip b) b (ha.trans m) hb hm').2
    have hp : 0 < F-room b-addition y r 1 b := by
      linarith only [pivot hy hw' b, hf]
    have h₂ := (binary_iff hp hrb (by unfold addition; positivity)
      (by unfold base; positivity)).mp h
    linarith only [h₂, mixed_mono hy hr ha hb m (le_refl b)]

end Boundary

section Scaling

/-- Cleared pivot U or V. The multiplier s is the trial denominator
for the cycle comparison and 12 for the split comparison. -/
def pivotNum (y t u a F i s : ℝ) : ℝ :=
  4*s*width y t u*(F-i) - s*y*(t+u*a)^2

/-- Cleared coefficient of the squared retained coordinate. -/
def chargeNum (y u F i s W : ℝ) : ℝ := 2*s*y*u^2*(F-i)*W

def common (y r T : ℝ) : ℝ := 4*T*(1+r^2)^2*kernel y r

def mixedNum (y r a b F T : ℝ) : ℝ :=
  4*(T*F)*(1+r^2)^2*kernel y r -
  kernel y r*T*(b+r+r*(1+r*a))^2 - y*T*(1+r^2)^2*(b+r-r*(1+r*a))^2

/-- The sign test is a polynomial over the reals. It never divides by
a pivot. T clears the cap and s clears the two reduced lengths. -/
def test (y r a b F T s i k : ℝ) : ℝ :=
  poly (room a) (room b) (gap a b)
    (pivotNum y 1 r a F i s) (pivotNum y r 1 b F k s)
    (mixedNum y r a b F T)
    (chargeNum y r F i s (common y r T))
    (chargeNum y 1 F k s (common y r T))

variable {y t u a b F T s r i k I J W : ℝ}

theorem pivotNum_eq (hw : 0 < width y t u) (a F i s : ℝ) :
    pivotNum y t u a F i s = 4*s*width y t u*(F-i-addition y t u a) := by
  have hc : 4*width y t u * addition y t u a = y*(t+u*a)^2 :=
    mul_div_cancel₀ _ (by positivity)
  unfold pivotNum
  linarith only [congrArg (fun z : ℝ => s*z) hc]

theorem chargeNum_eq (hw : 0 < width y t u) (hp : 0 < F-i-addition y t u a)
    (s W : ℝ) :
    chargeNum y u F i s W =
      pivotNum y t u a F i s * W * coeff F (addition y t u a) (base y t u) i := by
  have hc : (F-i-addition y t u a) * coeff F (addition y t u a) (base y t u) i =
      base y t u * (F-i) := mul_div_cancel₀ _ hp.ne'
  have hb : 2*width y t u * base y t u = y*u^2 :=
    mul_div_cancel₀ _ (by positivity)
  rw [pivotNum_eq hw]
  calc
    chargeNum y u F i s W = 2*s*(2*width y t u * base y t u)*(F-i)*W := by
      rw [hb]
      unfold chargeNum
      ring
    _ = 4*s*width y t u*W*((F-i-addition y t u a) *
        coeff F (addition y t u a) (base y t u) i) := by
      rw [hc]
      ring
    _ = _ := by ring

private lemma mixed_clear {N K : ℝ} (hN : 0 < N) (hK : 0 < K) (F T p q y : ℝ) :
    4*(T*F)*N*K - K*T*p^2 - y*T*N*q^2 =
      4*T*N*K*(F - (p^2/(4*N) + y*q^2/(4*K))) := by
  calc
    _ = 4*(T*F)*N*K - K*T*(4*N*(p^2/(4*N))) - T*N*(4*K*(y*q^2/(4*K))) := by
      rw [mul_div_cancel₀ _ (by positivity : 4*N ≠ 0),
          mul_div_cancel₀ _ (by positivity : 4*K ≠ 0)]
      ring
    _ = _ := by ring

theorem mixedNum_eq (hy : 0 < y) (r a b F T : ℝ) :
    mixedNum y r a b F T = common y r T * (F-mixed y r a b) :=
  mixed_clear (by positivity : 0 < (1+r^2)^2) (kernel_pos hy r) _ _ _ _ _

theorem common_pos (hy : 0 < y) (ht : 0 < T) (r : ℝ) : 0 < common y r T := by
  have hk := kernel_pos hy r
  unfold common
  positivity

theorem pivotNum_pos (hy : 0 < y) (hw : 0 < width y t u) (hs : 0 < s)
    (hf : reuse y < F) (hi : i ≤ room a) : 0 < pivotNum y t u a F i s := by
  have hp : 0 < F-i-addition y t u a := by linarith only [pivot hy hw a, hi, hf]
  rw [pivotNum_eq hw]
  positivity

/-- The desired comparison in the three even coordinates, without
any restrictions on their signs. -/
def EvenBound (y r a b F I J : ℝ) : Prop :=
  ∀ x v z : ℝ, even I J (addition y 1 r a) (addition y r 1 b)
    (base y 1 r) (base y r 1) (mixed y r a b) x v z ≤ F*(x^2+v^2+z^2)

/-- From a sign of the explicit cleared polynomial to the full real
quadratic form of the even majorant. -/
theorem Slots.from_test (p : Slots (room a) (room b) (gap a b) I J)
    (hy : 0 < y) (ht : 0 < T) (hs : 0 < s) (hf : reuse y < F)
    (bounds : RankBounds y r a b F)
    (hi : I ≤ i) (hj : J ≤ k) (hi' : i ≤ room a) (hj' : k ≤ room b)
    (sign : 0 ≤ test y r a b F T s i k) : EvenBound y r a b F I J := by
  have hw := width_left hy r
  have hw' := width_right hy r
  have hp : 0 < F-room a-addition y 1 r a := by linarith only [pivot hy hw a, hf]
  have hq : 0 < F-room b-addition y r 1 b := by linarith only [pivot hy hw' b, hf]
  have hpi : 0 < F-i-addition y 1 r a := by linarith only [hp, hi']
  have hpj : 0 < F-k-addition y r 1 b := by linarith only [hq, hj']
  intro x v z
  exact p.cleared (by unfold addition; positivity) (by unfold addition; positivity)
    (by unfold base; positivity) (by unfold base; positivity) hp hq bounds.1 bounds.2
    hi hj hi' hj' (pivotNum_pos hy hw hs hf hi') (pivotNum_pos hy hw' hs hf hj')
    (common_pos hy ht r) (mixedNum_eq hy r a b F T)
    (chargeNum_eq hw hpi s _) (chargeNum_eq hw' hpj s _) sign x v z

/-- On the ellipse the determinant factors into two rank-one slacks.
This supplies the endpoint used by the monotonicity checks. -/
theorem RankBounds.at_boundary (bounds : RankBounds y r a b F)
    (hy : 0 < y) (hs : 0 < s) (hf : reuse y < F)
    (he : (gap a b)^2 = room a * room b) (hi : i ≤ room a) (hj : k ≤ room b)
    (T : ℝ) : 0 ≤ test y r a b F T s i k := by
  have hw := width_left hy r
  have hw' := width_right hy r
  have hp : 0 < F-room a-addition y 1 r a := by linarith only [pivot hy hw a, hf]
  have hq : 0 < F-room b-addition y r 1 b := by linarith only [pivot hy hw' b, hf]
  have hpi : 0 < F-i-addition y 1 r a := by linarith only [hp, hi]
  have hpj : 0 < F-k-addition y r 1 b := by linarith only [hq, hj]
  obtain ⟨hra, hrb⟩ := rooms_nonneg he.le
  have hl := (mul_le_mul_of_nonneg_right (coeff_mono (by unfold addition; positivity)
    (by unfold base; positivity) hi hp) hra).trans bounds.1
  have hm := (mul_le_mul_of_nonneg_right (coeff_mono (by unfold addition; positivity)
    (by unfold base; positivity) hj hq) hrb).trans bounds.2
  unfold test
  rw [mixedNum_eq hy, chargeNum_eq hw hpi, chargeNum_eq hw' hpj]
  exact poly_boundary (pivotNum_pos hy hw hs hf hi).le (pivotNum_pos hy hw' hs hf hj).le
    he hl hm

end Scaling

section Covers

/-- Either the test is strictly positive at the input or its derivative is
negative on the open path to the upper ellipse root. Endpoint comparisons
are supplied by the real rank-one gates. -/
def Cover (f : ℝ → ℝ) (b top : ℝ) : Prop :=
  0 < f b ∨ ∀ x ∈ Set.Ioo b top, deriv f x < 0

theorem Cover.close {f : ℝ → ℝ} {b top : ℝ} (p : Cover f b top)
    (hc : Continuous f) (hb : b ≤ top) (h : 0 ≤ f top) :
    0 ≤ f b ∧ (f b = 0 → b = top) := by
  rcases hb.eq_or_lt with rfl | hbt
  · exact ⟨h, fun _ => rfl⟩
  have hpos : 0 < f b := by
    rcases p with h₁ | h₂
    · exact h₁
    have hd : ∀ x ∈ interior (Set.Icc b top), deriv f x < 0 := by
      rwa [interior_Icc]
    have hs := strictAntiOn_of_deriv_neg (convex_Icc b top) hc.continuousOn hd
    exact h.trans_lt (hs (Set.left_mem_Icc.mpr hbt.le) (Set.right_mem_Icc.mpr hbt.le) hbt)
  exact ⟨hpos.le, fun hz => (hpos.ne' hz).elim⟩

theorem test_continuous (y r a F T s : ℝ) {i k : ℝ → ℝ}
    (hi : Continuous i) (hk : Continuous k) :
    Continuous (fun b => test y r a b F T s (i b) (k b)) := by
  unfold test poly mixedNum pivotNum chargeNum room gap
  fun_prop

variable {y r a b F T s I J : ℝ}

/-- Close one test cell. The second conclusion rules out an interior zero. -/
theorem BoundaryTests.close (q : BoundaryTests y r F)
    (hy : 0 < y) (hr : 0 ≤ r) (hs : 0 < s) (hf : reuse y < F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : (gap a b)^2 ≤ room a * room b)
    {i k : ℝ → ℝ} (hi : Continuous i) (hk : Continuous k)
    (hi' : ∀ t, i t ≤ room a) (hk' : ∀ t, k t ≤ room t)
    (c : Cover (fun t => test y r a t F T s (i t) (k t)) b (tip a)) :
    0 ≤ test y r a b F T s (i b) (k b) ∧
      (test y r a b F T s (i b) (k b) = 0 → b = tip a) := by
  obtain ⟨hl, heq⟩ := ellipse_tip he
  have hp := q.rank hy hr hf ha (hb.trans hl) heq.le
  have htop := hp.at_boundary hy hs hf heq (hi' (tip a)) (hk' (tip a)) T
  exact c.close (test_continuous y r a F T s hi hk) hl htop

/-- Upper test with the unreduced pivots, as in the cycle comparison. -/
def upperTest (y r a F b : ℝ) : ℝ :=
  test y r a b F (y+3) (y+3) (room a) (room b)

/-- The two denominator choices used at the lower transition. -/
def cut (a b : ℝ) : ℝ := gap a b ^ 2 / 6

def leftTest (y r a F b : ℝ) : ℝ :=
  test y r a b F 1 12 (room a - cut a b) (room b)

def rightTest (y r a F b : ℝ) : ℝ :=
  test y r a b F 1 12 (room a) (room b - cut a b)

theorem cut_nonneg (a b : ℝ) : 0 ≤ cut a b := by
  unfold cut
  positivity

/-- The cap F can differ from the cycle cap, provided the pivots stay
positive and the same polynomial tests are available. -/
theorem Slots.upper (p : Slots (room a) (room b) (gap a b) I J)
    (hy : 0 < y) (hr : 0 ≤ r) (hf : reuse y < F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (q : BoundaryTests y r F)
    (c : Cover (upperTest y r a F) b (tip a)) : EvenBound y r a b F I J := by
  have ht : 0 < y+3 := by positivity
  have sign := q.close (T := y+3) (i := fun _ => room a) (k := room)
    hy hr ht hf ha hb p.overlap continuous_const (by unfold room; fun_prop)
    (fun _ => le_rfl) (fun _ => le_rfl) c
  obtain ⟨_, _, hi, hj⟩ := p.lengths
  exact p.from_test hy ht ht hf (q.rank hy hr hf ha hb p.overlap) hi hj le_rfl le_rfl sign.1

/-- Split transfer. The actual complementary lengths select the correct
denominator branch, while the hypotheses are independent of those lengths. -/
theorem Slots.lower (p : Slots (room a) (room b) (gap a b) I J)
    (hy : 0 < y) (hr : 0 ≤ r) (hf : reuse y < F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (q : BoundaryTests y r F)
    (c₀ : Cover (leftTest y r a F) b (tip a))
    (c₁ : Cover (rightTest y r a F) b (tip a)) : EvenBound y r a b F I J := by
  have ht : (0:ℝ) < 1 := by norm_num
  have hs : (0:ℝ) < 12 := by norm_num
  have h := q.rank hy hr hf ha hb p.overlap
  obtain ⟨_, _, hi, hj⟩ := p.lengths
  rcases p.split with hl | hk
  · have hl' : ∀ t, room a - cut a t ≤ room a := fun t => sub_le_self _ (cut_nonneg a t)
    have sign := q.close (T := 1) (i := fun t => room a - cut a t) (k := room)
      hy hr hs hf ha hb p.overlap (by unfold cut gap; fun_prop)
      (by unfold room; fun_prop) hl' (fun _ => le_rfl) c₀
    exact p.from_test hy ht hs hf h hl hj (hl' b) le_rfl sign.1
  · have hk' : ∀ t, room t - cut a t ≤ room t := fun t => sub_le_self _ (cut_nonneg a t)
    have sign := q.close (T := 1) (i := fun _ => room a) (k := fun t => room t - cut a t)
      hy hr hs hf ha hb p.overlap continuous_const (by unfold room cut gap; fun_prop)
      (fun _ => le_rfl) hk' c₁
    exact p.from_test hy ht hs hf h hi hk le_rfl (hk' b) sign.1

end Covers

section Opposite

/-- Three positive leading principal minors, with entries in row order.
This definition is used even after a diagonal similarity or row scaling. -/
def Leading (p u v s q w h k t : ℝ) : Prop :=
  0 < p ∧ 0 < p*q-u*s ∧ 0 < (p*q-u*s)*t + v*(s*k-q*h) + w*(u*h-p*k)

/-- The three row clearings in the verifier are independent. -/
theorem Leading.unscale {a b c p u v s q w h k t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (g : Leading (a*p) (a*u) (a*v) (b*s) (b*q) (b*w) (c*h) (c*k) (c*t)) :
    Leading p u v s q w h k t := by
  obtain ⟨h₁, h₂, h₃⟩ := g
  refine ⟨pos_of_mul_pos_right h₁ ha.le, ?_, ?_⟩
  · apply pos_of_mul_pos_right _ (mul_pos ha hb).le
    linarith only [h₂]
  · apply pos_of_mul_pos_right _ (mul_pos (mul_pos ha hb) hc).le
    linarith only [h₃]

/-- Signed cross terms of a real symmetric three by three matrix. -/
def form (p q t u v w x y z : ℝ) : ℝ :=
  p*x^2 + q*y^2 + t*z^2 - 2*u*x*y - 2*v*x*z - 2*w*y*z

theorem form_identity (p q t u v w x y z : ℝ) :
    p*(p*q-u^2)*form p q t u v w x y z =
      (p*q-u^2)*(p*x-u*y-v*z)^2 + ((p*q-u^2)*y-(p*w+u*v)*z)^2 +
      p*((p*q-u^2)*t-q*v^2-p*w^2-2*u*v*w)*z^2 := by
  unfold form
  ring

theorem form_pos {p q t u v w : ℝ} (hp : 0 < p) (hm : 0 < p*q-u^2)
    (hd : 0 < (p*q-u^2)*t-q*v^2-p*w^2-2*u*v*w)
    (x y z : ℝ) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < form p q t u v w x y z := by
  apply pos_of_mul_pos_right _ (mul_pos hp hm).le
  rw [form_identity]
  by_cases hz : z = 0
  · subst z
    simp only [mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    by_cases hy : y = 0
    · subst y
      have hx := hne.resolve_right (by simp)
      simp only [mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
      exact mul_pos hm (sq_pos_of_ne_zero (mul_ne_zero hp.ne' hx))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hm.le (sq_nonneg _))
        (sq_pos_of_ne_zero (mul_ne_zero hm.ne' hy))
  · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hm.le (sq_nonneg _))
      (sq_nonneg _)) (mul_pos (mul_pos hp hd) (sq_pos_of_ne_zero hz))

/-- Quadratic form of the negative-parity majorant T₋. -/
def opposite (I J A R K H Y x y z : ℝ) : ℝ :=
  (R+J/2)*x^2 + (A+I/2)*y^2 + (Y+H*I+K*J)*z^2 +
    Real.sqrt (I*J)*x*y + 2*Real.sqrt (R*H*I)*x*z + 2*Real.sqrt (A*K*J)*y*z

/-- Positive similarity with diagonal entries sqrt(i), sqrt(k), sqrt(2)
removes all square roots. The comparison below also covers zero lengths. -/
def OppositeTest (F A R K H Y b d i k : ℝ) : Prop :=
  Leading (F-R-k/2) (-k/2) (-2*b)
    (-i/2) (F-A-i/2) (-2*d)
    (-b*i) (-d*k) (F-Y-H*i-K*k)

variable {F A R K H Y b d i k I J : ℝ}

theorem OppositeTest.strict (h : OppositeTest F A R K H Y b d i k)
    (hi : 0 ≤ i) (hk : 0 ≤ k) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h₁ : R*H = 2*b^2) (h₂ : A*K = 2*d^2) (x y z : ℝ)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    opposite i k A R K H Y x y z < F*(x^2+y^2+z^2) := by
  let u := Real.sqrt (i*k)/2
  let v := Real.sqrt (R*H*i)
  let w := Real.sqrt (A*K*k)
  have hu : u^2 = i*k/4 := by
    unfold u
    rw [div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hv : v^2 = 2*b^2*i := by
    unfold v
    rw [h₁, Real.sq_sqrt (by positivity)]
  have hw : w^2 = 2*d^2*k := by
    unfold w
    rw [h₂, Real.sq_sqrt (by positivity)]
  have huvw : 2*u*v*w = 2*b*d*i*k := by
    have hs : (2*u*v*w)^2 = (2*b*d*i*k)^2 := by
      rw [mul_pow, mul_pow, mul_pow, hu, hv, hw]
      ring
    have hn : 0 ≤ 2*u*v*w := by unfold u v w; positivity
    exact le_antisymm (le_of_sq_le_sq hs.le (by positivity)) (le_of_sq_le_sq hs.ge hn)
  obtain ⟨hp, hm, hdet⟩ := h
  have hminor : 0 < (F-R-k/2)*(F-A-i/2)-u^2 := by
    rw [hu]
    linarith only [hm]
  have hf : 0 < ((F-R-k/2)*(F-A-i/2)-u^2)*(F-Y-H*i-K*k) -
      (F-A-i/2)*v^2 - (F-R-k/2)*w^2 - 2*u*v*w := by
    rw [hu, hv, hw, huvw]
    linarith only [hdet]
  have e := form_pos hp hminor hf x y z hne
  unfold form u v w at e
  unfold opposite
  linarith only [e]

private lemma term_abs {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x y : ℝ) :
    s*x*y ≤ t*|x| * |y| := by
  calc
    _ ≤ |s*x*y| := le_abs_self _
    _ = s*|x| * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg hs]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hst
      (abs_nonneg _)) (abs_nonneg _)

theorem opposite_mono (hi : 0 ≤ I) (hj : 0 ≤ J) (hi' : I ≤ i) (hj' : J ≤ k)
    (h₁ : 0 ≤ R*H) (h₂ : 0 ≤ A*K) (hh : 0 ≤ H) (hk : 0 ≤ K)
    (Y x y z : ℝ) :
    opposite I J A R K H Y x y z ≤ opposite i k A R K H Y |x| |y| |z| := by
  have hu := term_abs (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
    (mul_le_mul hi' hj' hj (hi.trans hi'))) x y
  have hv := term_abs (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hi' h₁)) x z
  have hw := term_abs (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hj' h₂)) y z
  unfold opposite
  rw [sq_abs, sq_abs, sq_abs]
  linarith only [hu, hv, hw, mul_le_mul_of_nonneg_right hi' (sq_nonneg y),
    mul_le_mul_of_nonneg_right hj' (sq_nonneg x),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi' hh) (sq_nonneg z),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj' hk) (sq_nonneg z)]

/-- Strict comparison on the original lengths. -/
def OppositeBound (F A R K H Y I J : ℝ) : Prop :=
  ∀ x y z : ℝ, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 →
    opposite I J A R K H Y x y z < F*(x^2+y^2+z^2)

theorem OppositeTest.dominate (h : OppositeTest F A R K H Y b d i k)
    (hi : 0 ≤ I) (hj : 0 ≤ J) (hi' : I ≤ i) (hj' : J ≤ k)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hh : 0 ≤ H) (hk : 0 ≤ K)
    (h₁ : R*H = 2*b^2) (h₂ : A*K = 2*d^2) : OppositeBound F A R K H Y I J := by
  intro x y z hne
  have h₁' : 0 ≤ R*H := by rw [h₁]; positivity
  have h₂' : 0 ≤ A*K := by rw [h₂]; positivity
  have hn : |x| ≠ 0 ∨ |y| ≠ 0 ∨ |z| ≠ 0 := by simpa using hne
  have hs := h.strict (hi.trans hi') (hj.trans hj') hb hd h₁ h₂ |x| |y| |z| hn
  rw [sq_abs, sq_abs, sq_abs] at hs
  exact lt_of_le_of_lt (opposite_mono hi hj hi' hj' h₁' h₂' hh hk Y x y z) hs

end Opposite

section Minors

/-- The two test pairs at u ≤ 4/3 and the three at u ≥ 4/3. -/
def share (a b : ℝ) : ℝ := (27*((a+b)/2)^2 - 48)/48

def Pairs (a b : ℝ) (Q : ℝ → ℝ → Prop) : Prop :=
  ((a+b)/2 ≤ 4/3 → Q (room a - cut a b) (room b) ∧ Q (room a) (room b - cut a b)) ∧
  (4/3 ≤ (a+b)/2 →
    Q (room a - 2*share a b) (room b) ∧ Q (room a - share a b) (room b - share a b) ∧
    Q (room a) (room b - 2*share a b))

variable {a b y r F T I J : ℝ}

theorem Slots.choose (p : Slots (room a) (room b) (gap a b) I J)
    {Q : ℝ → ℝ → Prop} (h : Pairs a b Q) : ∃ i k, I ≤ i ∧ J ≤ k ∧ Q i k := by
  obtain ⟨_, _, hi, hj⟩ := p.lengths
  rcases le_total ((a+b)/2) (4/3) with hl | hh
  · obtain ⟨h₀, h₁⟩ := h.1 hl
    rcases p.split with hl' | hr'
    · exact ⟨_, _, hl', hj, h₀⟩
    · exact ⟨_, _, hi, hr', h₁⟩
  · obtain ⟨h₀, h₁, h₂⟩ := h.2 hh
    have hd : 3*share a b ≤ room a + room b - I - J := by
      unfold share
      linarith only [p.second_cut]
    by_cases hl : I ≤ room a - 2*share a b
    · exact ⟨_, _, hl, hj, h₀⟩
    by_cases hr : J ≤ room b - 2*share a b
    · exact ⟨_, _, hi, hr, h₂⟩
    exact ⟨_, _, by linarith only [hd, hr], by linarith only [hd, hl], h₁⟩

/-- The remaining mixed term Y. -/
def denomY (y r : ℝ) : ℝ := y*(1+r^2)^2 + 4*(1-r^2)^2

def other (y r a b : ℝ) : ℝ :=
  y*(r*(b+r)+(1+r*a))^2/(4*denomY y r)

/-- The coefficient of the off-diagonal after diagonal similarity. -/
def coupling (y t u x : ℝ) : ℝ := y*u*(t+u*x)/(4*width y t u)

theorem coupling_sq {t u : ℝ} (x : ℝ) :
    addition y t u x * base y t u = 2*coupling y t u x ^ 2 := by
  unfold addition base coupling
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The three rows of the cleared polynomial test. D,E,K are the two
pivot denominators and the denominator in Y. The two lengths are scaled
by 48. The rows have separate positive factors 192ET, 192DT, 192DEKT. -/
def clearedRows (D E K F T y r c g i k : ℝ) : Prop :=
  Leading
    (192*E*(T*F)-T*(2*E*(48*k)+48*y*c^2)) (-2*E*T*(48*k)) (-96*T*y*c)
    (-2*D*T*(48*i)) (192*D*(T*F)-T*(2*D*(48*i)+48*y*g^2)) (-96*T*y*r*g)
    (-D*K*T*y*c*(48*i)) (-E*K*T*y*r*g*(48*k))
    (192*E*D*K*(T*F)-y*T*(2*D*K*(48*i)+2*r^2*E*K*(48*k)+48*E*D*(r*c+g)^2))

private lemma row_check {D E K c g i k : ℝ}
    (hD : 0 < D) (hE : 0 < E) (hK : 0 < K) (hT : 0 < T)
    (h : clearedRows D E K F T y r c g i k) :
    OppositeTest F (y*g^2/(4*D)) (y*c^2/(4*E)) (y*r^2/(2*D)) (y/(2*E))
      (y*(r*c+g)^2/(4*K)) (y*c/(4*E)) (y*r*g/(4*D)) i k := by
  unfold OppositeTest
  apply Leading.unscale (by positivity : 0 < 192*E*T) (by positivity : 0 < 192*D*T)
    (by positivity : 0 < 192*E*D*K*T)
  unfold clearedRows at h
  convert h using 1 <;> field_simp <;> ring

/-- Polynomial signs for the appropriate pairs of lengths suffice for
the strict comparison on every nonzero real vector. -/
theorem Slots.opposite (p : Slots (room a) (room b) (gap a b) I J)
    (hy : 0 < y) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < T)
    (h : Pairs a b (clearedRows (width y 1 r) (width y r 1) (denomY y r)
      F T y r (b+r) (1+r*a))) :
    OppositeBound F (addition y 1 r a) (addition y r 1 b) (base y 1 r)
      (base y r 1) (other y r a b) I J := by
  obtain ⟨i, k, hi, hj, sign⟩ := p.choose h
  obtain ⟨hi0, hj0, _, _⟩ := p.lengths
  have hw := width_left hy r
  have hw' := width_right hy r
  have hK : 0 < denomY y r := by unfold denomY; positivity
  have hsign : OppositeTest F (addition y 1 r a) (addition y r 1 b)
      (base y 1 r) (base y r 1) (other y r a b)
      (coupling y r 1 b) (coupling y 1 r a) i k := by
    have h₁ := row_check hw hw' hK ht sign
    unfold addition base other coupling
    simpa only [one_mul, mul_one, one_pow, add_comm r b] using h₁
  exact hsign.dominate hi0 hj0 hi hj (by unfold coupling; positivity)
    (by unfold coupling; positivity) (by unfold base; positivity) (by unfold base; positivity)
    (coupling_sq b) (coupling_sq a)

end Minors

section RealChart

/-- The two-dimensional comparison on the real three-slot chart. The last
normal coordinate vanishes. On the first three slots the direction is
(2, -R-h, h-R), and the ratio of odd and even lengths is h / √(2+R²). -/
def RealTests (y F : ℝ) : Prop :=
  ∀ R h : ℝ, -1 ≤ R → R ≤ 2 → 0 ≤ h →
    let v := Real.sqrt (2+R^2)
    let a := (2-R)/v
    let b := (2+R)/v
    let r := h/v
    Binary F (room a) (addition y 1 r a) (base y 1 r) (mixed y r a b)

variable {y F a b r : ℝ}

/-- Increasing the cap, or decreasing the last diagonal, preserves a test. -/
theorem Binary.mono {P A K j j' F' : ℝ} (p : Binary F P A K j)
    (hf : F ≤ F') (hj : j' ≤ j) : Binary F' P A K j' := by
  intro x z
  linarith only [p x z, mul_le_mul_of_nonneg_right hj (sq_nonneg z),
    mul_le_mul_of_nonneg_right hf (show 0 ≤ x^2+z^2 by positivity)]

/-- Recover the two chart parameters from a point on the upper ellipse.
This avoids fixing either quantity by a numerical optimization. -/
theorem RealTests.tip_test (p : RealTests y F) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (h : (gap a b)^2 = room a * room b) (ht : a ≤ 3*b) :
    Binary F (room a) (addition y 1 r a) (base y 1 r) (mixed y r a b) := by
  have he : 8 - 3*a^2 - 3*b^2 + 2*a*b = 0 := by
    rw [← ellipse_identity, h, sub_self, mul_zero]
  have hb : 0 ≤ b := by linarith only [ha, ht]
  have hp : 0 < a+b := by
    by_contra! hneg
    have h₁ : a = 0 := by linarith only [ha, hb, hneg]
    have h₂ : b = 0 := by linarith only [ha, hb, hneg]
    rw [h₁, h₂] at he
    norm_num at he
  let R := 2*(b-a)/(a+b)
  have h₀ : R * (a+b) = 2*(b-a) := div_mul_cancel₀ _ hp.ne'
  have hR : -1 ≤ R := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [h₀, ht]
  have hR' : R ≤ 2 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [h₀, ha]
  let v := Real.sqrt (2+R^2)
  have hv : 0 < v := by unfold v; positivity
  have e : (v*(a+b))^2 = 4^2 := by
    rw [mul_pow, show v^2 = 2+R^2 by exact Real.sq_sqrt (by positivity)]
    linarith only [he, congrArg (fun t : ℝ => t^2) h₀]
  have ev : v*(a+b) = 4 :=
    le_antisymm (le_of_sq_le_sq e.le (by norm_num)) (le_of_sq_le_sq e.ge (by positivity))
  have e₁ : (2-R)/v = a := by
    rw [div_eq_iff hv.ne']
    apply mul_right_cancel₀ hp.ne'
    linarith only [h₀, congrArg (fun t : ℝ => a*t) ev]
  have e₂ : (2+R)/v = b := by
    rw [div_eq_iff hv.ne']
    apply mul_right_cancel₀ hp.ne'
    linarith only [h₀, congrArg (fun t : ℝ => b*t) ev]
  have z := p R (r*v) hR hR' (mul_nonneg hr hv.le)
  change Binary F (room ((2-R)/v)) (addition y 1 (r*v/v) ((2-R)/v))
      (base y 1 (r*v/v)) (mixed y (r*v/v) ((2-R)/v) ((2+R)/v)) at z
  rw [e₁, e₂, mul_div_cancel_right₀ _ hv.ne'] at z
  exact z

theorem RealTests.first (p : RealTests y F) (hy : 0 < y) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : (gap a b)^2 ≤ room a * room b) :
    Binary F (room a) (addition y 1 r a) (base y 1 r) (mixed y r a b) := by
  obtain ⟨hl, ht⟩ := ellipse_tip he
  have hc : a ≤ 3*tip a := by
    unfold tip
    linarith only [Real.sqrt_nonneg (24-8*a^2)]
  exact (p.tip_test hr ha ht hc).mono le_rfl (mixed_mono hy hr ha hb le_rfl hl)

theorem mixed_swap (hr : 0 < r) (y a b : ℝ) : mixed y r⁻¹ b a = mixed y r a b := by
  have hn : r ≠ 0 := hr.ne'
  unfold mixed kernel
  have h₁ : a+r⁻¹+r⁻¹*(1+r⁻¹*b) = (b+r+r*(1+r*a))/r^2 := by field_simp; ring
  have h₂ : a+r⁻¹-r⁻¹*(1+r⁻¹*b) = -(b+r-r*(1+r*a))/r^2 := by field_simp; ring
  have h₃ : (1+(r⁻¹)^2)^2 = (1+r^2)^2/r^4 := by field_simp; ring
  have h₄ : y*((1+r^2)^2/r^4)+16*(r⁻¹)^2 = (y*(1+r^2)^2+16*r^2)/r^4 := by
    field_simp
    ring
  rw [h₁, h₂, h₃, h₄, div_pow, div_pow, neg_sq, ← pow_mul, show 2*2 = (4:ℕ) by decide]
  simp only [← mul_div_assoc, div_div_div_cancel_right₀ (pow_ne_zero 4 hn)]

theorem addition_swap (hr : 0 < r) (y b : ℝ) :
    addition y 1 r⁻¹ b = addition y r 1 b ∧ base y 1 r⁻¹ = base y r 1 := by
  have hn : r ≠ 0 := hr.ne'
  have hD : width y 1 r⁻¹ = width y r 1 / r^2 := by
    unfold width
    field_simp
  have hc : (1+r⁻¹*b)^2 = (r+1*b)^2 / r^2 := by field_simp
  unfold addition base
  rw [hD, hc, inv_pow]
  simp only [← mul_div_assoc, ← one_div, one_pow, mul_one,
    div_div_div_cancel_right₀ (pow_ne_zero 2 hn), one_mul, and_self]

/-- The inverse ratio is not needed at zero. At r=0 the second
two-dimensional block already has the universal bound 3/2. -/
theorem swapped_zero (hy : 0 < y) (hF : reuse y < F) (a b : ℝ)
    (hb : 0 ≤ room b) :
    Binary F (room b) (addition y 0 1 b) (base y 0 1) (mixed y 0 a b) := by
  have hr : (3:ℝ)/2 < F :=
    lt_trans (lt_add_of_pos_right _ (by positivity : 0 < y/(4*(y+4)))) hF
  have e₁ : addition y 0 1 b = b^2/4 := by
    unfold addition width
    field_simp
    ring
  have e₂ : base y 0 1 = 1/2 := by
    unfold base width
    field_simp
    ring
  have e₃ : mixed y 0 a b = b^2/2 := by
    unfold mixed kernel
    field_simp
    ring
  rw [e₁, e₂, e₃]
  have hp : 0 < F-room b-b^2/4 := by
    unfold room
    linarith only [hr, sq_nonneg b]
  apply (binary_iff hp hb (by positivity) (by norm_num)).mpr
  unfold coeff room at *
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  linarith only [mul_pos (sub_pos.mpr hr) (show 0 < F-3/4 by linarith only [hr])]

/-- All required endpoint comparisons follow from the single real chart. -/
theorem RealTests.boundary (q : RealTests y F) (hy : 0 < y) (hr : 0 ≤ r)
    (hf : reuse y < F) : BoundaryTests y r F := by
  intro a b ha hb he
  refine ⟨q.first hy hr ha hb he.le, ?_⟩
  rcases hr.eq_or_lt with hr₀ | hp
  · rw [← hr₀]
    exact swapped_zero hy hf a b (rooms_nonneg he.le).2
  have hs : (gap b a)^2 ≤ room b * room a := by
    simpa only [gap, mul_comm] using he.le
  have htest := q.first hy (inv_nonneg.mpr hr) hb ha hs
  rw [(addition_swap hp y b).1, (addition_swap hp y b).2, mixed_swap hp] at htest
  exact htest

end RealChart

section Witnesses

/-- Determinant and first diagonal for a trial cap S/T. Set
N = 1+r², D = y*N+4, W = y*N²+16*r², and let g = 1+r*a.
The final diagonal includes the rational term f₀+y*f₁/W. -/
def lead (P D g y S T : ℝ) : ℝ := 4*D*(S-T*P) - T*y*g^2

def determinant (P r₂ D W g f₀ f₁ y S T : ℝ) : ℝ :=
  lead P D g y S T * ((S-T*f₀)*W-T*y*f₁) -
    2*T*y*r₂*P*(S-T*P)*W

/-- Both strict and weak lower tests, at any fixed trial cap. -/
def LowerTest (F S T L Δ : ℝ) : Prop :=
  0 < L → (Δ ≤ 0 → S/T ≤ F) ∧ (Δ < 0 → S/T < F)

variable {P D W g f₀ f₁ y S T r₂ A K j F : ℝ}

private lemma ray (p : Binary F P A K j) (v : ℝ) (hu : 0 ≤ A*K*P) :
    (v-F)*(A*K*P + (v-P-A)^2) ≤
      (v-P-A)*((v-P-A)*(v-j)-K*P*(v-P)) := by
  have h := p (Real.sqrt (A*K*P)) (v-P-A)
  rw [show 2*Real.sqrt (A*K*P)*Real.sqrt (A*K*P) =
    2*(Real.sqrt (A*K*P))^2 by ring, Real.sq_sqrt hu] at h
  linarith only [h]

private lemma lower_test (p : Binary F P A K j) (hD : 0 < D) (hW : 0 < W)
    (ht : 0 < T) (hP : 0 ≤ P) (ha : 0 ≤ A) (hk : 0 ≤ K)
    (eA : 4*D*A = y*g^2) (eK : 2*D*K = y*r₂) (ej : W*(j-f₀) = y*f₁)
    (S : ℝ) :
    LowerTest F S T (lead P D g y S T) (determinant P r₂ D W g f₀ f₁ y S T) := by
  let v := S/T
  have ev : T*v = S := mul_div_cancel₀ _ ht.ne'
  have eL : lead P D g y S T = 4*D*T*(v-P-A) := by
    unfold lead
    rw [mul_assoc T y, ← eA, ← ev]
    ring
  have eΔ : determinant P r₂ D W g f₀ f₁ y S T =
      4*D*W*T^2*((v-P-A)*(v-j)-K*P*(v-P)) := by
    unfold determinant
    rw [eL, show T*y*f₁ = T*(W*(j-f₀)) by rw [ej, mul_assoc],
      show 2*T*y*r₂ = 4*T*D*K by rw [show 2*T*y*r₂ = 2*T*(y*r₂) by ring, ← eK]; ring, ← ev]
    ring
  unfold LowerTest
  rw [eL, eΔ]
  intro h
  have h₁ := pos_of_mul_pos_right h (by positivity)
  have hu : 0 ≤ A*K*P := by positivity
  have h₂ : 0 < A*K*P + (v-P-A)^2 := add_pos_of_nonneg_of_pos hu (sq_pos_of_ne_zero h₁.ne')
  have h₃ := ray p v hu
  have h₄ : 0 < 4*D*W*T^2 := by positivity
  constructor
  · intro hd
    apply sub_nonpos.mp
    exact nonpos_of_mul_nonpos_left
      (h₃.trans (mul_nonpos_of_nonneg_of_nonpos h₁.le (nonpos_of_mul_nonpos_right hd h₄))) h₂
  · intro hd
    apply sub_neg.mp
    exact neg_of_mul_neg_left
      (lt_of_le_of_lt h₃ (mul_neg_of_pos_of_neg h₁ (neg_of_mul_neg_right hd h₄.le))) h₂.le

/-- Rational test for a chart point (a,b,r) = (x,z,k)·v, with v²=d.
Only d, not the square root used to obtain the point, occurs in this test. -/
def scaledTest (x z k d y F S T : ℝ) : Prop :=
  let P := (3 - x^2*d)/2
  let N := 1+k^2*d
  let D := y*N+4
  let W := y*N^2+16*(k^2*d)
  let g := 1+k*x*d
  let f₀ := (z+k+k*g)^2*d/(4*N^2)
  let f₁ := (z+k-k*g)^2*d/4
  LowerTest F S T (lead P D g y S T)
    (determinant P (k^2*d) D W g f₀ f₁ y S T)

/-- Scaled coordinates remove the square root from the entire binary
block while retaining both off-diagonal and diagonal information. -/
def scaledBlock (x z k d y F : ℝ) : Prop :=
  let N := 1+k^2*d
  let D := y*N+4
  let W := y*N^2+16*(k^2*d)
  let g := 1+k*x*d
  Binary F ((3-x^2*d)/2) (y*g^2/(4*D)) (y*(k^2*d)/(2*D))
    ((z+k+k*g)^2*d/(4*N^2) + y*((z+k-k*g)^2*d)/(4*W))

theorem RealTests.block {x z k d v : ℝ} (q : RealTests y F) (hy : 0 < y)
    (hv : 0 < v) (hd : v^2 = d) (hx : 0 ≤ x) (hz : 0 ≤ z) (hk : 0 ≤ k)
    (he : 0 ≤ 8-3*(x^2*d)-3*(z^2*d)+2*x*z*d) :
    0 ≤ (3-x^2*d)/2 ∧ scaledBlock x z k d y F := by
  have hel : gap (x*v) (z*v) ^ 2 ≤ room (x*v) * room (z*v) := by
    have h := ellipse_identity (x*v) (z*v)
    rw [mul_pow, mul_pow, hd, show 2*(x*v)*(z*v)=2*x*z*d by rw [← hd]; ring] at h
    linarith only [he, h]
  have h := q.first hy (by positivity : 0 ≤ k*v) (by positivity) (by positivity) hel
  have hP := (rooms_nonneg hel).1
  unfold room at hP h
  have hw : width y 1 (k*v) = y*(1+k^2*d)+4 := by
    unfold width
    rw [mul_pow, hd]
    ring
  have hker : kernel y (k*v) = y*(1+k^2*d)^2+16*(k^2*d) := by
    unfold kernel
    rw [mul_pow, hd]
  have had : 1+k*v*(x*v) = 1+k*x*d := by rw [← hd]; ring
  unfold addition base mixed at h
  rw [mul_pow, hd, hw, hker, had, mul_pow, hd] at h
  rw [mul_pow, hd] at hP
  rw [show z*v+k*v+k*v*(1+k*x*d) = (z+k+k*(1+k*x*d))*v by ring,
    show z*v+k*v-k*v*(1+k*x*d) = (z+k-k*(1+k*x*d))*v by ring, mul_pow, mul_pow, hd] at h
  exact ⟨hP, h⟩

theorem RealTests.scaled {x z k d v : ℝ} (q : RealTests y F) (hy : 0 < y)
    (hv : 0 < v) (hd : v^2 = d) (hx : 0 ≤ x) (hz : 0 ≤ z) (hk : 0 ≤ k)
    (he : 0 ≤ 8-3*(x^2*d)-3*(z^2*d)+2*x*z*d) (ht : 0 < T) (S : ℝ) :
    scaledTest x z k d y F S T := by
  obtain ⟨hP, h⟩ := q.block hy hv hd hx hz hk he
  unfold scaledBlock at h
  dsimp only at h
  have hd' : 0 < d := hd ▸ sq_pos_of_ne_zero hv.ne'
  let N := 1+k^2*d
  have hW : 0 < y*N^2+16*(k^2*d) := by unfold N; positivity
  have hD : 0 < y*N+4 := by unfold N; positivity
  apply lower_test (P := (3-x^2*d)/2) (g := 1+k*x*d) (r₂ := k^2*d) (y := y)
    (f₀ := (z+k+k*(1+k*x*d))^2*d/(4*N^2))
    (f₁ := (z+k-k*(1+k*x*d))^2*d/4) h hD hW ht hP (by positivity) (by positivity)
  · exact mul_div_cancel₀ _ (by positivity)
  · exact mul_div_cancel₀ _ (by positivity)
  · rw [add_sub_cancel_left, show 4*(y*N^2+16*(k^2*d)) = (y*N^2+16*(k^2*d))*4 by ring]
    field_simp
    ring

/-- The cycle meets the leading two by two bound for every y>0. -/
theorem RealTests.cycle (q : RealTests y F) (hy : 0 < y) :
    2*(y+2)/(y+3) ≤ F := by
  have h := q.scaled (x := 1) (z := 3) (k := 1) (d := 1/3)
    hy (by positivity : 0 < Real.sqrt (1/3)) (Real.sq_sqrt (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by positivity : 0 < y+3) (2*(y+2))
  unfold scaledTest at h
  refine (h ?_).1 ?_
  · unfold lead
    linarith only [hy, sq_nonneg y]
  · unfold determinant lead
    exact le_of_eq (by ring)

/-- The direction (2,-3,-1,0) strictly improves the reused digit at
every positive y. The two powers of y are retained at the singular end. -/
theorem RealTests.above_reuse (q : RealTests y F) (hy : 0 < y) :
    reuse y < F := by
  have h := q.scaled (x := 0) (z := 4) (k := 1) (d := 1/6)
    hy (by positivity : 0 < Real.sqrt (1/6)) (Real.sq_sqrt (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by positivity : 0 < 4*(y+4)) (7*y+24)
  have e : reuse y = (7*y+24)/(4*(y+4)) := by
    unfold reuse
    field_simp
    ring
  rw [e]
  unfold scaledTest at h
  refine (h ?_).2 ?_
  · unfold lead
    linarith only [sq_pos_of_ne_zero hy.ne']
  · unfold determinant lead
    have hl : 0 < y^2 * (6624+8565*y+1421*y^2) := by positivity
    linarith only [hl]

private lemma fourth_sign {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    -57899300-218333209*x+79680783*x^2+40868793*x^3+4084101*x^4 < 0 := by
  have h₂ : x^2 ≤ x := by simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left hx' hx
  have h₃ : x^3 ≤ x := by
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_left hx' (sq_nonneg x)).trans (by simpa using h₂)
  have h₄ : x^4 ≤ x := by
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ x^3)).trans (by simpa using h₃)
  linarith only [hx,h₂,h₃,h₄]

/-- A single second direction (2,-4,1,0) suffices for the part of the
affine lower curve that lies above reuse. -/
theorem RealTests.second_gate (q : RealTests y F) (h₁ : 1 ≤ y) (h₂ : y ≤ 2) :
    (30+y)/20 < F := by
  have hy : 0 < y := by linarith only [h₁]
  have h := q.scaled (x := 1) (z := 7) (k := 5) (d := 1/17)
    hy (by positivity : 0 < Real.sqrt (1/17)) (Real.sq_sqrt (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (0:ℝ) < 20) (30+y)
  unfold scaledTest at h
  refine (h ?_).2 ?_
  · unfold lead
    linarith only [sq_nonneg (y-1), h₁]
  · unfold determinant lead
    linarith only [fourth_sign (sub_nonneg.mpr h₁) (show y-1 ≤ 1 by linarith only [h₂])]

theorem RealTests.affine (q : RealTests y F) (hy : 0 < y) (h₂ : y ≤ 2) :
    (30+y)/20 < F := by
  rcases le_total y 1 with hl | hr
  · apply lt_of_le_of_lt _ (q.above_reuse hy)
    unfold reuse
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 4*(y+4))]
    linarith only [mul_le_mul_of_nonneg_left hl hy.le]
  · exact q.second_gate hr h₂

end Witnesses

section Cycle

/-- The rank-one cycle block after cancelling the common parameter
y/(3(y+3)). The second coordinate is multiplied by √2 at equality. -/
theorem cycle_binary {z : ℝ} (hz : 0 < z) (F : ℝ) :
    Binary F (4/3) z (3*z/8) (4/3+z) ↔ 4/3+2*z ≤ F := by
  have e : Real.sqrt (z*(3*z/8)*(4/3)) = Real.sqrt 2 * z / 2 := by
    have he : (Real.sqrt (z*(3*z/8)*(4/3)))^2 = (Real.sqrt 2 * z / 2)^2 := by
      rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      ring
    exact le_antisymm (le_of_sq_le_sq he.le (by positivity))
      (le_of_sq_le_sq he.ge (by positivity))
  have es := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold Binary
  rw [e]
  constructor
  · intro h
    have h₁ := h 1 (Real.sqrt 2)
    rw [es] at h₁
    linarith only [h₁, congrArg (fun v : ℝ => z*v) es]
  · intro h x w
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ x^2+w^2 by positivity),
      mul_nonneg hz.le (sq_nonneg (Real.sqrt 2*x-w)),
      congrArg (fun v : ℝ => z*v*x^2) es]

/-- Exact cycle trial on the chart R=h=1. No sign coverage or upper
hypothesis on the other directions is used in the equivalence. -/
theorem cycle_chart {y : ℝ} (hy : 0 < y) (F : ℝ) :
    scaledBlock 1 3 1 (1/3) y F ↔ 2*(y+2)/(y+3) ≤ F := by
  let z := y/(3*(y+3))
  have hz : 0 < z := by unfold z; positivity
  have hf : 4/3+2*z = 2*(y+2)/(y+3) := by unfold z; field_simp; ring
  rw [← hf, ← cycle_binary hz]
  unfold scaledBlock z
  dsimp only
  apply iff_of_eq
  congr 1 <;> field_simp <;> ring

/-- At the cubic root the mixed and endpoint prices agree, with
equality for the real cycle block. -/
theorem uniform_cycle {s : ℝ} (hs : 5 < s) (cubic : s^3-2*s^2-17*s+2 = 0) :
    let w := (4+s)/16
    let y := 4*w/(1/2-1/4)-6
    let F := y*(4*w/(1/4)-5)/8
    scaledBlock 1 3 1 (1/3) y F ∧
      ∀ f : ℝ, scaledBlock 1 3 1 (1/3) y f → F ≤ f := by
  dsimp only
  have e : 4*((4+s)/16)/(1/2-1/4)-6 = s-2 := by ring
  rw [e]
  have hy : 0 < s-2 := by linarith only [hs]
  have hf : (s-2)*(4*((4+s)/16)/(1/4)-5)/8 = 2*(s-2+2)/(s-2+3) := by
    rw [eq_div_iff (by linarith only [hs] : s-2+3 ≠ 0)]
    linarith only [cubic]
  rw [hf]
  exact ⟨(cycle_chart hy _).mpr le_rfl, fun f h => (cycle_chart hy f).mp h⟩

end Cycle

section Compression

/-- A strict comparison needed for the fractional projection argument.
Here u=y/8. The second and third denominators remain positive at u=0. -/
def compressionTrial (u : ℝ) : ℝ :=
  (3 + u/(1+u) + (u/(1+u))^2/3)/2

def compressionValue (u : ℝ) : ℝ :=
  let N := 3+u^2
  (3+u)^4/(12*N^2) + (9-u^2)^2/(12*(N^2+6*u)) + 4*u^3/(3*(3+2*u*N))

private lemma compression_clear {N T Z u : ℝ} (hn : 0 < N) (ht : 0 < T)
    (hz : 0 < Z) (hu : 0 < u) :
    72*N^2*T*Z*(1+u)^2*(((3+u)^4/(12*N^2)+(9-u^2)^2/(12*T)+4*u^3/(3*Z)) -
        compressionTrial u) =
    2*(1+u)^2*(3*(3+u)^4*T*Z+3*(9-u^2)^2*N^2*Z+48*u^3*N^2*T) -
      3*(36*(1+u)^2+12*u*(1+u)+4*u^2)*N^2*T*Z := by
  unfold compressionTrial
  field_simp
  ring

/-- A positive form of the degree-ten sign check. Writing the remainder
as (1-3u) times a polynomial with positive coefficients treats both
the upper end and arbitrarily small u>0 with one identity. -/
theorem compression_strict {u : ℝ} (hu : 0 < u) (hh : u ≤ 1/3) :
    compressionTrial u < compressionValue u := by
  let N := 3 + u^2
  let T := N^2 + 6*u
  let Z := 3 + 2*u*N
  have hn : 0 < N := by unfold N; positivity
  have ht : 0 < T := by unfold T; positivity
  have hz : 0 < Z := by unfold Z; positivity
  have hl : 0 ≤ 1-3*u := by linarith only [hh]
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 72*N^2*T*Z*(1+u)^2)
  change 0 < 72*N^2*T*Z*(1+u)^2*(((3+u)^4/(12*N^2)+(9-u^2)^2/(12*T)+4*u^3/(3*Z)) -
    compressionTrial u)
  rw [compression_clear hn ht hz hu]
  calc
    0 < u^3/19683*(26971880+38263752*u+(1-3*u)*(68687500+206062500*u+
          275939496*u^2+232604568*u^3+142989300*u^4+100183068*u^5+24908472*u^6+
          18038376*u^7+1207224*u^8+1259712*u^9)) := by positivity
    _ = _ := by
      unfold Z T N
      ring

/-- Use the chart point R=1, h=u and retain only its last diagonal. -/
theorem RealTests.compression {u F : ℝ} (q : RealTests (8*u) F)
    (hu : 0 < u) (hh : u ≤ 1/3) : compressionTrial u < F := by
  have h := (q.block (x := 1) (z := 3) (k := u) (d := 1/3)
    (by positivity) (by positivity : 0 < Real.sqrt (1/3)) (Real.sq_sqrt (by norm_num))
    (by norm_num) (by norm_num) hu.le (by norm_num)).2
  unfold scaledBlock at h
  have hz := h 0 1
  simp only [zero_pow (by decide : 2 ≠ 0), one_pow, mul_zero,
    zero_mul, zero_add, mul_one] at hz
  apply (compression_strict hu hh).trans_le
  refine le_trans (le_of_eq ?_) hz
  unfold compressionValue
  field_simp
  ring

/-- On the remaining compression range the cycle gives the stronger
strict lower bound. -/
theorem RealTests.compression_all {y F : ℝ} (q : RealTests y F)
    (hy : 0 < y) (hmax : y ≤ 16/5) : compressionTrial (y/8) < F := by
  let u := y/8
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 2/5 := by unfold u; linarith only [hmax]
  have ey : 8*u = y := by unfold u; ring
  rcases le_total u (1/3) with h | h
  · exact RealTests.compression (ey.symm ▸ q) hu h
  · apply lt_of_lt_of_le _ (q.cycle hy)
    rw [← ey]
    change compressionTrial (8*u/8) < _
    rw [show 8*u/8 = u by ring]
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 6*(3+8*u)*(1+u)^2)
    calc
      0 < 9*u-3+u^2*(9-8*u) := add_pos_of_nonneg_of_pos (by linarith only [h])
        (mul_pos (sq_pos_of_ne_zero hu.ne') (by linarith only [hu']))
      _ = _ := by
        unfold compressionTrial
        field_simp
        ring

end Compression

section OddAxis

/-- Denominator of the smaller square on the odd line. -/
def denomZ (y r : ℝ) : ℝ := (y+4)*(1+r^2)^2

def smaller (y r a b : ℝ) : ℝ :=
  y*(r*(b+r)-(1+r*a))^2/(4*denomZ y r)

/-- Scalar bound for both parity choices on the odd line. -/
def axis (y r a b : ℝ) : ℝ :=
  other y r a b + smaller y r a b + base y r 1 * room a + base y 1 r * room b

/-- The cleared polynomial used on the full ellipse. -/
def axisNum (y r a b S T : ℝ) : ℝ :=
  let D := width y 1 r
  let E := width y r 1
  let K := denomY y r
  let L := denomZ y r
  let c := b+r
  let g := 1+r*a
  4*S*D*E*K*L - y*T*((r*c+g)^2*D*E*L + (r*c-g)^2*D*E*K +
    (3-a^2)*D*K*L + r^2*(3-b^2)*E*K*L)

variable {y r a b F S T : ℝ}

private lemma axis_clear {D E K L : ℝ}
    (hD : 0 < D) (hE : 0 < E) (hK : 0 < K) (hL : 0 < L)
    (y r a b c g S T : ℝ) :
    4*S*D*E*K*L - y*T*((r*c+g)^2*D*E*L + (r*c-g)^2*D*E*K +
      (3-a^2)*D*K*L + r^2*(3-b^2)*E*K*L) =
    4*D*E*K*L*(S-T*(y*(r*c+g)^2/(4*K)+y*(r*c-g)^2/(4*L)+
      y/(2*E)*((3-a^2)/2)+y*r^2/(2*D)*((3-b^2)/2))) := by
  field_simp
  ring

theorem axis_strict (hy : 0 < y) (ht : 0 < T) (h : 0 < axisNum y r a b S T) :
    axis y r a b < S/T := by
  have hD := width_left hy r
  have hE := width_right hy r
  have hK : 0 < denomY y r := by unfold denomY; positivity
  have hL : 0 < denomZ y r := by unfold denomZ; positivity
  have hc : axisNum y r a b S T =
      4*width y 1 r*width y r 1*denomY y r*denomZ y r*(S-T*axis y r a b) := by
    unfold axisNum axis other smaller base room
    simpa only [one_pow, mul_one] using axis_clear hD hE hK hL y r a b (b+r) (1+r*a) S T
  rw [hc] at h
  have hs := pos_of_mul_pos_right h (by positivity)
  rw [lt_div_iff₀ ht, mul_comm]
  exact sub_pos.mp hs

end OddAxis

section OddTests

/-- Scalar sign and the row-scaled minor tests at the trial S/T.
The software supplies polynomial signs on the required part of the
ellipse. This interface keeps the scale T visible in both tests. -/
def OddTests (y r a b S T : ℝ) : Prop :=
  0 < axisNum y r a b S T ∧
  Pairs a b (clearedRows (width y 1 r) (width y r 1) (denomY y r)
      (S/T) T y r (b+r) (1+r*a))

def OddBound (y r a b F I J : ℝ) : Prop :=
  axis y r a b < F ∧
  OppositeBound F (addition y 1 r a) (addition y r 1 b) (base y 1 r)
      (base y r 1) (other y r a b) I J

variable {y r a b F S T I J : ℝ}

theorem Slots.odd_at (p : Slots (room a) (room b) (gap a b) I J)
    (hy : 0 < y) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 < T) (hf : S/T ≤ F) (h : OddTests y r a b S T) :
    OddBound y r a b F I J := by
  refine ⟨(axis_strict hy ht h.1).trans_le hf, ?_⟩
  intro x w z hn
  exact (p.opposite hy hr ha hb ht h.2 x w z hn).trans_le
    (mul_le_mul_of_nonneg_right hf (by positivity))

/-- The affine and cycle trial polynomials meet at y=2. Either
certificate can be used at the joining point. -/
def OddSigns (y r a b : ℝ) : Prop :=
  (y ≤ 2 ∧ OddTests y r a b (30+y) 20) ∨
  (2 ≤ y ∧ OddTests y r a b (2*(y+2)) (y+3))

theorem Slots.odd (p : Slots (room a) (room b) (gap a b) I J)
    (hy : 0 < y) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (q : RealTests y F) (h : OddSigns y r a b) :
    OddBound y r a b F I J := by
  rcases h with ⟨h₂, h₁⟩ | ⟨_, h₃⟩
  · exact p.odd_at hy hr ha hb (by norm_num) (q.affine hy h₂).le h₁
  · exact p.odd_at hy hr ha hb (by positivity) (q.cycle hy) h₃

end OddTests

section ComplexForms

/-- A Hermitian quadratic form on three complex coordinates. The first
three coefficients are diagonal entries, the others are upper entries. -/
def quad (p q t : ℝ) (u v w x y z : ℂ) : ℝ :=
  p*‖x‖^2 + q*‖y‖^2 + t*‖z‖^2 +
  2*(conj x*u*y).re + 2*(conj x*v*z).re + 2*(conj y*w*z).re

private lemma cross_bound {u : ℂ} {U : ℝ} (h : ‖u‖ ≤ U) (x y : ℂ) :
    (conj x*u*y).re ≤ U*‖x‖*‖y‖ := by
  apply le_trans (Complex.re_le_norm _)
  rw [norm_mul, norm_mul, Complex.norm_conj, mul_comm ‖x‖]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _)

variable {y r a b F I J A R K H Y p q t : ℝ} {u v w : ℂ}

/-- Any complex block bounded entrywise by the real T₊ has the same
upper comparison. This includes the sign choice with smaller diagonal. -/
theorem EvenBound.complex (h : EvenBound y r a b F I J)
    (hp : p ≤ I+addition y 1 r a) (hq : q ≤ J+addition y r 1 b)
    (ht : t ≤ mixed y r a b+base y 1 r*I+base y r 1*J)
    (hv : ‖v‖ ≤ Real.sqrt (addition y 1 r a*base y 1 r*I))
    (hw : ‖w‖ ≤ Real.sqrt (addition y r 1 b*base y r 1*J)) (x l z : ℂ) :
    quad p q t 0 v w x l z ≤ F*(‖x‖^2+‖l‖^2+‖z‖^2) := by
  apply le_trans _ (h ‖x‖ ‖l‖ ‖z‖)
  unfold quad even
  rw [mul_zero, zero_mul, Complex.zero_re]
  linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg ‖x‖),
    mul_le_mul_of_nonneg_right hq (sq_nonneg ‖l‖),
    mul_le_mul_of_nonneg_right ht (sq_nonneg ‖z‖), cross_bound hv x z, cross_bound hw l z]

/-- Strictness for a nonzero vector in either negative parity block. -/
theorem OppositeBound.complex (h : OppositeBound F A R K H Y I J)
    (hp : p ≤ R+J/2) (hq : q ≤ A+I/2) (ht : t ≤ Y+H*I+K*J)
    (hu : ‖u‖ ≤ Real.sqrt (I*J)/2)
    (hv : ‖v‖ ≤ Real.sqrt (R*H*I)) (hw : ‖w‖ ≤ Real.sqrt (A*K*J))
    (x l z : ℂ) (hn : x ≠ 0 ∨ l ≠ 0 ∨ z ≠ 0) :
    quad p q t u v w x l z < F*(‖x‖^2+‖l‖^2+‖z‖^2) := by
  apply lt_of_le_of_lt _ (h ‖x‖ ‖l‖ ‖z‖ (by simpa using hn))
  unfold quad opposite
  linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg ‖x‖),
    mul_le_mul_of_nonneg_right hq (sq_nonneg ‖l‖),
    mul_le_mul_of_nonneg_right ht (sq_nonneg ‖z‖),
    cross_bound hu x l, cross_bound hv x z, cross_bound hw l z]

end ComplexForms

section Equality

variable {ρ η d I J F A R K H j i k L M ν : ℝ}

/-- Equality in the ellipse constraint removes the freedom to choose
the two complementary projection lengths independently. -/
theorem Slots.boundary_sum (p : Slots ρ η d I J) (he : d^2 = ρ*η) :
    η*I + ρ*J = ρ*η := by
  obtain ⟨hi, hj, hi', hj'⟩ := p.lengths
  have h := p.joint (hj.trans hj') (hi.trans hi')
  rw [he] at h
  have eq : (η*I + ρ*J - ρ*η)^2 = 0 :=
    le_antisymm (by linarith only [h]) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp eq)

/-- The second rank-one trial is slack. If the cap is attained, only
the first complementary direction can remain. Also covers η=0. -/
theorem Slots.full_length (p : Slots ρ η d I J) (he : d^2 = ρ*η)
    (hM : 0 ≤ M) (hl : L*ρ ≤ ν) (hm : M*η < ν) (hh : ν ≤ L*I+M*J) :
    I = ρ ∧ J = 0 := by
  obtain ⟨hi, _, hi', hj'⟩ := p.lengths
  have hp : 0 < ρ := by
    by_contra! h
    have hz' := le_antisymm (hi'.trans h) hi
    rw [hz', mul_zero, zero_add] at hh
    exact (not_le.mpr hm) (hh.trans (mul_le_mul_of_nonneg_left hj' hM))
  have hI : I = ρ := by
    refine le_antisymm hi' ?_
    by_contra! h
    linarith only [mul_pos (sub_pos.mpr hm) (sub_pos.mpr h),
      mul_le_mul_of_nonneg_right hl hi, mul_le_mul_of_nonneg_left hh hp.le,
      congrArg (fun v : ℝ => M*v) (p.boundary_sum he)]
  have hJ : ρ*J = 0 := by linarith only [p.boundary_sum he, congrArg (fun v : ℝ => η*v) hI]
  exact ⟨hI, (mul_eq_zero.mp hJ).resolve_left hp.ne'⟩

/-- A nonzero tight vector has a nonzero last coordinate. Thus the
Schur comparison cannot be strict at any admissible pair of pivots. -/
theorem Slots.demand (p : Slots ρ η d I J)
    (ha : 0 ≤ A) (hr : 0 ≤ R) (hk : 0 ≤ K) (hh : 0 ≤ H)
    (hi : I ≤ i) (hj : J ≤ k) (hpi : 0 < F-i-A) (hpj : 0 < F-k-R)
    {x v z : ℝ} (hn : x ≠ 0 ∨ v ≠ 0 ∨ z ≠ 0)
    (ht : ReflectionBounds.even I J A R K H j x v z = F*(x^2+v^2+z^2)) :
    F-j ≤ coeff F A K i*I + coeff F R H k*J := by
  obtain ⟨hi0, hj0, _, _⟩ := p.lengths
  unfold ReflectionBounds.even at ht
  have hz : z ≠ 0 := by
    intro hc
    subst z
    have h₁ : 0 < F-I-A := by linarith only [hpi, hi]
    have h₂ : 0 < F-J-R := by linarith only [hpj, hj]
    rcases hn with hx | hv | h0
    · linarith only [ht, mul_pos h₁ (sq_pos_of_ne_zero hx), mul_nonneg h₂.le (sq_nonneg v)]
    · linarith only [ht, mul_pos h₂ (sq_pos_of_ne_zero hv), mul_nonneg h₁.le (sq_nonneg x)]
    · exact h0 rfl
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hz)
  linarith only [ht, arm ha hk hi0 hi hpi x z, arm hr hh hj0 hj hpj v z]

end Equality

section Contacts

/-- Either the original cap polynomial or the split version has been
certified on this vertical segment of the ellipse. -/
def EvenSigns (y r a b F : ℝ) : Prop :=
  Cover (upperTest y r a F) b (tip a) ∨
  (Cover (leftTest y r a F) b (tip a) ∧ Cover (rightTest y r a F) b (tip a))

/-- A contact of the real even majorant. -/
def Touch (y r a b F I J : ℝ) : Prop :=
  ∃ x v z : ℝ, (x ≠ 0 ∨ v ≠ 0 ∨ z ≠ 0) ∧
    even I J (addition y 1 r a) (addition y r 1 b) (base y 1 r)
      (base y r 1) (mixed y r a b) x v z = F*(x^2+v^2+z^2)

variable {y r a b F I J : ℝ}

private lemma zero_test {i k T s : ℝ}
    (p : Slots (room a) (room b) (gap a b) I J)
    (hy : 0 < y) (ht : 0 < T) (hs : 0 < s) (hf : reuse y < F)
    (bounds : RankBounds y r a b F)
    (hi : I ≤ i) (hj : J ≤ k) (hi' : i ≤ room a) (hj' : k ≤ room b)
    (sign : 0 ≤ test y r a b F T s i k) (h : Touch y r a b F I J) :
    test y r a b F T s i k = 0 := by
  have hD := width_left hy r
  have hE := width_right hy r
  have hp : 0 < F-room a-addition y 1 r a := by linarith only [pivot hy hD a, hf]
  have hq : 0 < F-room b-addition y r 1 b := by linarith only [pivot hy hE b, hf]
  have hpi : 0 < F-i-addition y 1 r a := by linarith only [hp, hi']
  have hpj : 0 < F-k-addition y r 1 b := by linarith only [hq, hj']
  have ha0 : 0 ≤ addition y 1 r a := by unfold addition; positivity
  have hb0 : 0 ≤ addition y r 1 b := by unfold addition; positivity
  have hk0 : 0 ≤ base y 1 r := by unfold base; positivity
  have hh0 : 0 ≤ base y r 1 := by unfold base; positivity
  obtain ⟨hra, hrb⟩ := rooms_nonneg p.overlap
  have hl := (mul_le_mul_of_nonneg_right (coeff_mono ha0 hk0 hi' hp) hra).trans bounds.1
  have hm := (mul_le_mul_of_nonneg_right (coeff_mono hb0 hh0 hj' hq) hrb).trans bounds.2
  obtain ⟨x, v, z, hn, hv⟩ := h
  have hd := p.demand ha0 hb0 hk0 hh0 hi hj hpi hpj hn hv
  refine le_antisymm ?_ sign
  by_contra! hx
  unfold test at hx
  rw [mixedNum_eq hy, chargeNum_eq hD hpi, chargeNum_eq hE hpj, poly_identity] at hx
  have hu := pivotNum_pos hy hD hs hf hi'
  have hv' := pivotNum_pos hy hE hs hf hj'
  have hW := common_pos hy ht r
  have hdet := pos_of_mul_pos_right hx
    (mul_nonneg (by positivity) (sq_pos_of_ne_zero hW.ne').le)
  exact not_le_of_gt (p.cap_strict (coeff_nonneg ha0 hk0 hpi) (coeff_nonneg hb0 hh0 hpj)
    (by linarith only [hl, hm]) hdet) hd

/-- Equality forces the upper ellipse root, including the split cover.
The two possible denominator estimates give the same contact condition. -/
theorem Slots.touch_tip (p : Slots (room a) (room b) (gap a b) I J)
    (hy : 0 < y) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (q : RealTests y F) (c : EvenSigns y r a b F) (h : Touch y r a b F I J) :
    b = tip a := by
  have hf := q.above_reuse hy
  have tests := q.boundary hy hr hf
  have bounds := tests.rank hy hr hf ha hb p.overlap
  obtain ⟨_, _, hi, hj⟩ := p.lengths
  rcases c with c | ⟨c₀, c₁⟩
  · have ht : 0 < y+3 := by positivity
    have sign := tests.close (T := y+3) (i := fun _ => room a) (k := room)
      hy hr ht hf ha hb p.overlap continuous_const (by unfold room; fun_prop)
      (fun _ => le_rfl) (fun _ => le_rfl) c
    exact sign.2 (zero_test p hy ht ht hf bounds hi hj le_rfl le_rfl sign.1 h)
  have ht : (0:ℝ) < 1 := by norm_num
  have hs : (0:ℝ) < 12 := by norm_num
  rcases p.split with hl | hk
  · have hl' : ∀ t, room a - cut a t ≤ room a := fun t => sub_le_self _ (cut_nonneg a t)
    have sign := tests.close (T := 1) (i := fun t => room a - cut a t) (k := room)
      hy hr hs hf ha hb p.overlap (by unfold cut gap; fun_prop)
      (by unfold room; fun_prop) hl' (fun _ => le_rfl) c₀
    exact sign.2 (zero_test p hy ht hs hf bounds hl hj (hl' b) le_rfl sign.1 h)
  · have hk' : ∀ t, room t - cut a t ≤ room t := fun t => sub_le_self _ (cut_nonneg a t)
    have sign := tests.close (T := 1) (i := fun _ => room a) (k := fun t => room t - cut a t)
      hy hr hs hf ha hb p.overlap continuous_const (by unfold room cut gap; fun_prop)
      (fun _ => le_rfl) hk' c₁
    exact sign.2 (zero_test p hy ht hs hf bounds hi hk le_rfl (hk' b) sign.1 h)

end Contacts

section Transfer

variable {y r a b F I J : ℝ}

/-- If the second boundary test has slack, an equality vector retains
the full first complementary length and none of the second. -/
theorem Slots.rigidity (p : Slots (room a) (room b) (gap a b) I J)
    (hy : 0 < y) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (q : RealTests y F) (c : EvenSigns y r a b F) (h : Touch y r a b F I J)
    (hs : coeff F (addition y r 1 b) (base y r 1) (room b) * room b < F-mixed y r a b) :
    I = room a ∧ J = 0 := by
  have hf := q.above_reuse hy
  have he : gap a b ^ 2 = room a * room b := by
    have eq := p.touch_tip hy hr ha hb q c h
    exact eq.symm ▸ (ellipse_tip p.overlap).2
  obtain ⟨x, v, z, hn, hv⟩ := h
  have hD := width_left hy r
  have hE := width_right hy r
  have hp : 0 < F-room a-addition y 1 r a := by linarith only [pivot hy hD a, hf]
  have hq : 0 < F-room b-addition y r 1 b := by linarith only [pivot hy hE b, hf]
  obtain ⟨_, _, hi, hj⟩ := p.lengths
  have hA : 0 ≤ addition y 1 r a := by unfold addition; positivity
  have hR : 0 ≤ addition y r 1 b := by unfold addition; positivity
  have hK : 0 ≤ base y 1 r := by unfold base; positivity
  have hH : 0 ≤ base y r 1 := by unfold base; positivity
  exact p.full_length he (coeff_nonneg hR hH hq)
    ((q.boundary hy hr hf).rank hy hr hf ha hb he.le).1 hs
    (p.demand hA hR hK hH hi hj hp hq hn hv)

/-- Comparison for all three majorants and localization of any
contact. A sign cover is used only for the even part. The two strict
comparisons use the odd-axis polynomial and the cleared minors. -/
theorem Slots.transfer (p : Slots (room a) (room b) (gap a b) I J)
    (hy : 0 < y) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (q : RealTests y F) (he : EvenSigns y r a b F) (ho : OddSigns y r a b) :
    EvenBound y r a b F I J ∧ OddBound y r a b F I J ∧
      (Touch y r a b F I J → b = tip a) := by
  refine ⟨?_, p.odd hy hr ha hb q ho, p.touch_tip hy hr ha hb q he⟩
  have hf := q.above_reuse hy
  have bounds := q.boundary hy hr hf
  rcases he with c | ⟨c₀, c₁⟩
  · exact p.upper hy hr hf ha hb bounds c
  · exact p.lower hy hr hf ha hb bounds c₀ c₁

end Transfer

section Slope

/-- The cycle used as the lower bound for control compression, in terms
of the total squared length k = 8/y. -/
def slopeCap (k : ℝ) : ℝ := 2*(8+2*k)/(8+3*k)

theorem RealTests.slope_cap {y F : ℝ} (q : RealTests y F) (hy : 0 < y) :
    slopeCap (8/y) ≤ F := by
  have h : slopeCap (8/y) = 2*(y+2)/(y+3) := by
    unfold slopeCap
    field_simp
    ring
  rw [h]
  exact q.cycle hy

/-- Upper estimate for the square of the opposite normalized moment. -/
def omegaCap (x X : ℝ) : ℝ :=
  (8+3*(x+X))/(8+2*(x+X))*X/(1+X)^2

variable {x X b w : ℝ}

theorem omega_small (hx : 0 ≤ x) (hX : 0 < X) : omegaCap x X ≤ 3/8 := by
  unfold omegaCap
  rw [div_le_iff₀ (by positivity : 0 < (1+X)^2)]
  calc
    _ ≤ 3/2*X := by
      apply mul_le_mul_of_nonneg_right _ hX.le
      rw [div_le_iff₀ (by positivity : 0 < 8+2*(x+X))]
      linarith only
    _ ≤ _ := by linarith only [sq_nonneg (1-X)]

theorem omega_line (hx : 0 ≤ x) (hX : 0 < X) (h : x ≤ 7/4) :
    omegaCap x X ≤ (21+X)/18*X/(1+X)^2 := by
  unfold omegaCap
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ hX.le
  rw [div_le_div_iff₀ (by positivity : 0 < 8+2*(x+X)) (by norm_num : (0:ℝ) < 18)]
  linarith only [h, sq_nonneg (X-1), mul_nonneg hx hX.le]

theorem slope_short (hx : 0 < x) (hX : 0 < X)
    (h : x < (X+Real.sqrt (3*x*X))/(1+X)) : x < 7/4 := by
  by_contra! hc
  have hp : 0 < x*(1+X)-X := by
    linarith only [hx, mul_pos (show 0 < x-1 by linarith only [hc]) hX]
  have hlt : x*(1+X)-X < Real.sqrt (3*x*X) := by
    rw [lt_div_iff₀ (by positivity : 0 < 1+X)] at h
    linarith only [h]
  have hs := pow_lt_pow_left₀ hlt hp.le (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt (by positivity)] at hs
  linarith only [hs, sq_nonneg (x-(x-1)*X), mul_nonneg (mul_pos hx hX).le
    (show 0 ≤ 4*x-7 by linarith only [hc])]

private lemma factor_line (hx : 0 < x) (h : x ≤ 7/4) :
    (x+2)*(1+x-1/(x+3/2)) ≤ 2/3+5*x := by
  have hr : 0 < 8/3+x/2-x^2 := by
    linarith only [mul_le_mul_of_nonneg_left h hx.le, h]
  have hv := mul_div_cancel₀ (1:ℝ) (by positivity : x+3/2 ≠ 0)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < x+3/2)
  linarith only [mul_pos hx hr, congrArg (fun t : ℝ => (x+2)*t) hv]

private lemma slope_square (hx : 0 < x) (hX : 0 < X) (h : x ≤ 7/4) :
    (2/3+5*x)*((21+X)/18*X/(1+X)^2) < x + (1+x)*(X/(1+X)) := by
  have hpos : 0 < x*(1-17*X/12)^2+2*X/9+(26/27-41*x/144)*X^2 := by
    have hu : 0 < 26/27-41*x/144 := by linarith only [h]
    positivity
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (1+X)^2)]
  have id' := div_mul_cancel₀ X (by positivity : 1+X ≠ 0)
  linarith only [hpos, congrArg (fun t : ℝ => (1+x)*(1+X)*t) id']

/-- The scalar obstruction to a vanishing or reversed slope. This needs
no lower bound on k = x+X other than positivity. -/
theorem slope_obstruction (hx : 0 < x) (hX : 0 < X) (h : x ≤ 7/4)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ omegaCap x X) :
    ((1+x)+b)/(1+x)*((1+x)-1/(1+x+b*w))*w < x/(1+x)+X/(1+X) := by
  have hw₀ := hw'.trans (omega_small hx.le hX)
  have hw₁ := hw'.trans (omega_line hx.le hX h)
  have he : 1+x+b*w ≤ x+3/2 := by linarith only [hw₀, mul_le_mul_of_nonneg_right hb' hw]
  have hh : 1 ≤ 1+x+b*w := by linarith only [hx, mul_nonneg hb hw]
  have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
    (by positivity : 0 < 1+x+b*w) he
  have h₂ : 0 ≤ 1+x-1/(1+x+b*w) := by
    have g : 1/(1+x+b*w) ≤ 1 := by
      rw [div_le_iff₀ (by positivity : 0 < 1+x+b*w)]
      simpa only [one_mul] using hh
    linarith only [g, hx]
  have h₃ := mul_le_mul (show 1+x+b ≤ x+2 by linarith only [hb'])
    (sub_le_sub_left h₁ (1+x)) h₂ (by positivity)
  have h₄ := (mul_le_mul (h₃.trans (factor_line hx h)) hw₁ hw (by positivity)).trans_lt
    (slope_square hx hX h)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 1+x)]
  linarith only [h₄, div_mul_cancel₀ x (by positivity : 1+x ≠ 0)]

/-- Moment denominator used before optimizing the signed multiplier. -/
def slopeL (x b P : ℝ) : ℝ :=
  let h := 1+x
  let D := h*b+P^2
  D*(h+b)/(h*(h*D-b))

/-- The positive case of the slope contradiction. Here w is the opposite
normalized moment. The estimate keeps the factor b/(h*b+P²), which would
be lost by merely substituting (h+b)/h² for the denominator slopeL. -/
private lemma slope_charge {P : ℝ} (hx : 0 < x) (hb : 0 < b)
    (hp : 0 < P) (hw : 0 < w) (hsmall : P < b*w)
    (hbal : (x/(1+x)+X/(1+X))*slopeL x b P ≤ (P/(1+x)+w)^2) :
    x/(1+x)+X/(1+X) < (1+x+b)/(1+x)*(1+x-1/(1+x+b*w^2))*w^2 := by
  let h := 1+x
  let D := h*b+P^2
  let R := h*D-b
  let m := x/(1+x)+X/(1+X)
  have hh : 0 < h := by unfold h; positivity
  have hD : 0 < D := by unfold D; positivity
  have hR : 0 < R := by
    unfold R D h
    linarith only [mul_pos hx hb, mul_pos (sq_pos_of_ne_zero hx.ne') hb,
      mul_pos hx (sq_pos_of_ne_zero hp.ne'), sq_nonneg P]
  have hsum : (P/h+w)^2 < ((h+b)*w/h)^2 := by
    apply pow_lt_pow_left₀ _ (by positivity) (by decide : 2 ≠ 0)
    rw [lt_div_iff₀ hh]
    linarith only [hsmall, div_mul_cancel₀ P hh.ne']
  change m * (D*(h+b)/(h*R)) ≤ (P/h+w)^2 at hbal
  have hg := lt_of_le_of_lt hbal hsum
  rw [← mul_div_assoc, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hg
  have hbound : m*h*D < R*(h+b)*w^2 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ h*(h+b))
    linarith only [hg]
  have hDb : D < b*(h+b*w^2) := by
    unfold D
    linarith only [pow_lt_pow_left₀ hsmall hp.le (by decide : 2 ≠ 0)]
  have hinv : 1/(h+b*w^2) < b/D := by
    rw [div_lt_div_iff₀ (by positivity) hD]
    simpa only [one_mul] using hDb
  have hratio : R/D < h-1/(h+b*w^2) := by
    rw [show R/D = h-b/D by unfold R; rw [sub_div, mul_div_cancel_right₀ _ hD.ne']]
    exact sub_lt_sub_left hinv h
  have hstep : m < (h+b)/h*(R/D)*w^2 := by
    rw [div_mul_div_comm, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    linarith only [hbound]
  exact hstep.trans (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left hratio (by positivity)) (sq_pos_of_ne_zero hw.ne'))

/-- The sign needed to differentiate the compressed objective.
C is the common normalizing factor, P the chosen unnormalized moment,
and w the opposite moment divided by 1+X. The final assumption follows
from the stationarity balance by dropping the other positive summand. -/
theorem slope_sign {P C m : ℝ}
    (hx : 0 < x) (hX : 0 < X) (hp : 0 < P) (hc : 0 < C)
    (hw : 0 < w) (hw' : w^2 ≤ omegaCap x X)
    (hb : -(1+x) < b) (hb' : b ≤ 1)
    (hlo : x ≤ C*P) (hhi : C*w ≤ (X+Real.sqrt (3*x*X))/(1+X))
    (hm : -(P/(1+x)) < m) (hm' : m < w)
    (hbal : (x/(1+x)+X/(1+X))*slopeL x b P ≤ (P/(1+x)+w)^2) :
    0 < P-b*m := by
  rcases le_or_gt b 0 with hn | hb₀
  · have he := mul_le_mul_of_nonpos_left hm.le hn
    have h₁ : b * -(P/(1+x)) < P := by
      have h₂ := mul_lt_mul_of_pos_right hb (by positivity : 0 < P/(1+x))
      linarith only [h₂, mul_div_cancel₀ P (by positivity : 1+x ≠ 0)]
    exact sub_pos.mpr (he.trans_lt h₁)
  by_contra! h
  have hsmall : P < b*w :=
    lt_of_le_of_lt (by linarith only [h]) (mul_lt_mul_of_pos_left hm' hb₀)
  have h₁ : P < w := by linarith only [hsmall, mul_le_mul_of_nonneg_right hb' hw.le]
  have hs := slope_short hx hX (hlo.trans_lt ((mul_lt_mul_of_pos_left h₁ hc).trans_le hhi))
  exact not_le_of_gt (slope_charge hx hb₀ hp hw hsmall hbal)
    (slope_obstruction hx hX hs.le hb₀.le hb' (sq_nonneg w) hw').le

end Slope

section Moments

/-- A positive projected moment before dividing by 1+x. The argument a
is the amplitude for this moment, in the normalization
0 ≤ a ≤ √3. -/
def projection (x X F a : ℝ) : ℝ :=
  (x+Real.sqrt (x*X)*a)/Real.sqrt (2*(x+X)*F)

variable {x X F a c b : ℝ}

private lemma projection_bound (hx : 0 < x) (hX : 0 < X)
    (hf : 0 < F) (hc : c^2 ≤ 3) :
    projection X x F c ^ 2 ≤ 2*X/F := by
  unfold projection
  rw [div_pow, Real.sq_sqrt (by positivity)]
  apply (div_le_div_iff₀ (by positivity) hf).mpr
  have hs : (X+Real.sqrt (X*x)*c)^2 ≤ 4*(X+x)*X := by
    have es := Real.sq_sqrt (by positivity : 0 ≤ X*x)
    linarith only [sq_nonneg (c*X-Real.sqrt (X*x)),
      mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ X*(X+x) by positivity),
      es, congrArg (fun v : ℝ => v*c^2) es]
  linarith only [mul_le_mul_of_nonneg_right hs hf.le]

theorem projection_omega (hx : 0 < x) (hX : 0 < X) (hc : c^2 ≤ 3)
    (hcap : slopeCap (x+X) ≤ F) :
    (projection X x F c / (1+X))^2 ≤ omegaCap x X := by
  have hf₀ : 0 < slopeCap (x+X) := by unfold slopeCap; positivity
  have hf := hf₀.trans_le hcap
  rw [div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply (projection_bound hx hX hf hc).trans
  apply (div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ 2*X) hf₀ hcap).trans
  apply le_of_eq
  unfold slopeCap
  field_simp
  ring

/-- Sign of the slope at a stationary compression. Inputs are the
projected amplitudes, the opposite positive denominator, the multiplier
interval, and the scalar balance of the two moments. -/
theorem projection_slope {m L : ℝ}
    (hx : 0 < x) (hX : 0 < X) (ha : 0 ≤ a) (hc : 0 ≤ c) (hc' : c^2 ≤ 3)
    (hcap : slopeCap (x+X) ≤ F)
    (hb : -(1+x) < b) (hb' : b ≤ 1) (hL : 0 ≤ L)
    (hm : -(projection x X F a / (1+x)) < m)
    (hm' : m < projection X x F c / (1+X))
    (hbal : (projection x X F a / (1+x) + projection X x F c / (1+X))^2 =
      (x/(1+x)+X/(1+X))*(slopeL x b (projection x X F a) + L)) :
    0 < projection x X F a-b*m := by
  let C := Real.sqrt (2*(x+X)*F)
  have hf := lt_of_lt_of_le (by unfold slopeCap; positivity : 0 < slopeCap (x+X)) hcap
  have hC : 0 < C := by unfold C; positivity
  have hlo : x ≤ C*projection x X F a := by
    change x ≤ C*((x+Real.sqrt (x*X)*a)/C)
    rw [mul_div_cancel₀ _ hC.ne']
    exact le_add_of_nonneg_right (by positivity)
  have hhi : C*(projection X x F c / (1+X)) ≤ (X+Real.sqrt (3*x*X))/(1+X) := by
    unfold projection
    rw [add_comm X x, ← mul_div_assoc, mul_div_cancel₀ _ hC.ne']
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply add_le_add le_rfl
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ X*x)]
  apply slope_sign hx hX (by unfold projection; positivity) hC
    (by unfold projection; positivity) (projection_omega hx hX hc' hcap) hb hb' hlo hhi hm hm'
  rw [hbal]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hL) (by positivity)

end Moments

end
end Cloning.ReflectionBounds
