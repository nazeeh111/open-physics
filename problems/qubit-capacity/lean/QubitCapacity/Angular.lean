import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-mode angular test at total Pauli probability 0.2214489

This file checks the finite data and strict angular inequalities from
`transition/main.tex`. The normalized real input has three equal odd-parity
amplitudes and a fourth at 111. Two symmetric and two skew-symmetric
matrices represent the two position and two momentum observables.

* `forms_real` relates the four real moment matrices to the integer calculation.
  `matrix_conditions` proves invertibility and positive definiteness.
* `two_mode_scalars` checks the scalars formed with the matrix inverse.
  `angular_margin` proves that the given exponent succeeds with both
  momenta and fails with only the first.
* `angular_iff_sine` proves the scalar sine reformulation. `limit_angles`
  recovers the ratio from the three limiting principal angles.
* `Fixed.finite_angle` checks the positive-width determinant calculation.
* `strip_margin` combines the four stated estimates from the separate
  strip calculation as explicit hypotheses.

The collective limit, Gaussian integral representation, construction of
the finite mark and inference about quantum capacity are manuscript
arguments. This file does not prove positivity of quantum capacity.
-/

namespace QubitCapacity.Angular

abbrev I := Fin 8
abbrev M (R : Type) := I → I → R
abbrev V (R : Type) := I → R
abbrev Pair (R : Type) := Fin 2 → Fin 2 → R

/-! ## The scaled three-bit channel and exact Gram forms -/

-- scale = 3 × 10^7 clears each one-bit map. The entries of every
-- observable are given in millionths.
def Q : ℤ := 2214489
def scale : ℤ := 30000000
def den : ℤ := scale^3
def unit : ℤ := 1000000

def u : V ℤ := ![0,1000000,1000000,0,1000000,0,0,92039]

/-- The five orbits in the even-to-odd parity block, written in binary
order 000, 001, …, 111. The sign gives the opposite block. -/
def obs (s a b c d e : ℤ) : M ℤ :=
  ![![0,a,a,0,a,0,0,b],
    ![s*a,0,0,s*c,0,s*c,s*d,0],
    ![s*a,0,0,s*c,0,s*d,s*c,0],
    ![0,c,c,0,d,0,0,e],
    ![s*a,0,0,s*d,0,s*c,s*c,0],
    ![0,c,d,0,c,0,0,e],
    ![0,d,c,0,c,0,0,e],
    ![s*b,0,0,s*e,0,s*e,s*e,0]]

def H : Fin 2 → M ℤ :=
  ![obs 1 168746 (-116857) 870772 (-162474) 1000000, obs 1 1000000 0 0 0 0]
def W : Fin 2 → M ℤ :=
  ![obs (-1) 289161 (-123235) (-1000000) 122006 920356,
    obs (-1) 451834 (-84932) 360335 (-821407) 1000000]

def flip (i : I) (h : ℕ) : I := ⟨(i.val ^^^ h) % 8, Nat.mod_lt _ (by decide)⟩
def same (i j : I) (h : ℕ) : Bool := (i.val &&& h) == (j.val &&& h)

def bit (h : ℕ) (A : M ℤ) : M ℤ := fun i j =>
  if same i j h then (scale-2*Q)*A i j + (2*Q)*A (flip i h) (flip j h)
  else (scale-4*Q)*A i j

def T (A : M ℤ) := bit 4 (bit 2 (bit 1 A))
def dot {R} [CommRing R] (x y : V R) := ∑ i, x i * y i
def pull (A : M ℤ) : V ℤ := fun i => dot (T A i) u
def rho := T (fun i j => u i*u j)
def out (A B : M ℤ) := 2*den*(∑ i, ∑ j, dot (rho j) (A i)*B i j)
def tangent (A B : M ℤ) := 2 * dot (pull A) (pull B)
def noise (A B : M ℤ) := out A B - tangent A B

def C : Pair ℤ := fun i j => out (H i) (W j)
def D : Pair ℤ := fun i j => tangent (H i) (W j)
def Nq : Pair ℤ := fun i j => noise (H i) (H j)
def Np : Pair ℤ := fun i j => noise (W i) (W j)
def normalization := unit^2 * den^2 * dot u u

def det {R} [CommRing R] (A : Pair R) := A 0 0*A 1 1 - A 0 1*A 1 0
def adj {R} [CommRing R] (A : Pair R) (x y : R) :=
  x*x*A 1 1 - 2*x*y*A 0 1 + y*y*A 0 0

/-- Common-denominator numerators of e, t and n. -/
def E := adj Np (D 0 0) (D 0 1)
def F := adj Np (D 0 0+C 0 0) (D 0 1+C 0 1)
def N := Nq 0 0 * det Np

def E₁ := D 0 0 * D 0 0
def F₁ := (D 0 0+C 0 0) * (D 0 0+C 0 0)
def N₁ := Nq 0 0 * Np 0 0

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem witness_exact :
    0 < normalization ∧ dot u u = 3008471177521 ∧
    (∀ i : Fin 2, ∀ a b : I, H i a b = H i b a ∧ W i a b = -W i b a) ∧
    (∀ i : Fin 2, dot (pull (H i)) u = 0 ∧ dot (pull (W i)) u = 0) ∧
    det C < 0 ∧ det D < 0 ∧
    Nq 0 1 = Nq 1 0 ∧ 0 < Nq 0 0 ∧ 0 < det Nq ∧
    Np 0 1 = Np 1 0 ∧ 0 < Np 0 0 ∧ 0 < det Np := by decide +kernel

/-- Cross-multiplied bounds for e/n and λ (16 decimal places), and
for the squares of the two arctangent inputs (24 places before squaring). -/
def arith (e n f l h L H z w : ℤ) : Prop :=
  0 < e ∧ e < n ∧ n < f ∧
  l*n < 10000000000000000*e ∧ 10000000000000000*e < h*n ∧
  L*(n+f) < 10000000000000000*(2*n) ∧ 10000000000000000*(2*n) < H*(n+f) ∧
  0 < n*(n+f)-2*n*e ∧
  z^2*e < 10^48*(n-e) ∧ 10^48*(n-e) < (z+1)^2*e ∧
  w^2*(n*(n+f)-2*n*e)^2 < 10^48*(2*n)^2*(n-e)*e ∧
  10^48*(2*n)^2*(n-e)*e < (w+1)^2*(n*(n+f)-2*n*e)^2

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem full_data : arith E N F 9990301891491713 9990301891491714 3050204378445641
    3050204378445642 31156898063505487247414 13655415468397243880400 := by
  unfold arith
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem reduced_data : arith E₁ N₁ F₁ 9990301891491706 9990301891491707 3061205493924693
    3061205493924694 31156898063516385011892 13726363916569316729737 := by
  unfold arith
  decide +kernel

noncomputable section
open Real

/-- The exponent in the two-mode test. -/
def s : ℝ := 886863/100000000
def q : ℝ := 2214489/10000000

def zStar (a : ℝ) := Real.sqrt (1/a-1)
def wStar (a l : ℝ) := l*zStar a / (1-l+(zStar a)^2)
def angular (a l : ℝ) := arctan (wStar a l) / (π/2-arctan (zStar a))

/-! ## Rational bounds on the principal arctangent -/

def lower (x : ℝ) := x-x^3/3+x^5/5-x^7/7+x^9/9-x^11/11+x^13/13-x^15/15
def upper (x : ℝ) := lower x+x^17/17
private def slope (x : ℝ) := 1-x^2+x^4-x^6+x^8-x^10+x^12-x^14

private theorem lower_deriv (x : ℝ) : HasDerivAt lower (slope x) x := by
  have h := (((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 3)).add
    ((hasDerivAt_pow 5 x).div_const 5)).sub ((hasDerivAt_pow 7 x).div_const 7)).add
    ((hasDerivAt_pow 9 x).div_const 9)).sub ((hasDerivAt_pow 11 x).div_const 11)
  have h' := (h.add ((hasDerivAt_pow 13 x).div_const 13)).sub ((hasDerivAt_pow 15 x).div_const 15)
  convert h' using 1
  norm_num [slope]

/-- Alternating arctangent bounds. Both remainders have nonnegative
derivative everywhere, so this works on the full nonnegative half-line. -/
theorem atan_bounds {x : ℝ} (hx : 0 ≤ x) : lower x ≤ arctan x ∧ arctan x ≤ upper x := by
  have lo : Monotone (fun y => arctan y - lower y) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun y => y^16/(1+y^2))
    · intro y
      convert (hasDerivAt_arctan y).sub (lower_deriv y) using 1
      unfold slope
      field_simp
      ring
    · intro y
      change 0 ≤ y^16/(1+y^2)
      positivity
  have hi : Monotone (fun y => upper y - arctan y) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun y => y^18/(1+y^2))
    · intro y
      convert ((lower_deriv y).add ((hasDerivAt_pow 17 y).div_const 17)).sub
        (hasDerivAt_arctan y) using 1
      norm_num [slope]
      field_simp
      ring
    · intro y
      change 0 ≤ y^18/(1+y^2)
      positivity
  have hl := lo hx
  have hh := hi hx
  norm_num [show lower 0 = 0 by norm_num [lower], show upper 0 = 0 by norm_num [upper, lower]] at hl hh
  exact ⟨hl, hh⟩

private theorem atan_interval {x a b u v : ℝ}
    (ha : 0 ≤ a) (h : a < x ∧ x < b) (hu : u < lower a) (hv : upper b < v) :
    u < arctan x ∧ arctan x < v :=
  ⟨hu.trans_le ((atan_bounds ha).1.trans (arctan_le_arctan h.1.le)),
    lt_of_le_of_lt ((arctan_le_arctan h.2.le).trans (atan_bounds ((ha.trans h.1.le).trans h.2.le)).2) hv⟩

theorem full_angle {a l : ℝ}
    (hz : 31156898063505487247414/10^24 < zStar a ∧ zStar a < 31156898063505487247415/10^24)
    (hw : 13655415468397243880400/10^24 < wStar a l ∧ wStar a l < 13655415468397243880401/10^24) :
    8868620257085137/10^18 < angular a l ∧ angular a l < 8868620257085138/10^18 := by
  have hz' : 311468220548529471065/10^22 < arctan (zStar a) ∧
      arctan (zStar a) < 311468220548529471086/10^22 := by
    apply atan_interval _ hz <;> norm_num [upper, lower]
  have hw' : 136545667865486513626/10^22 < arctan (wStar a l) ∧
      arctan (wStar a l) < 136545667865486513627/10^22 := by
    apply atan_interval _ hw <;> norm_num [upper, lower]
  have hd := sub_pos.mpr (arctan_lt_pi_div_two (zStar a))
  rw [angular, lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor
  · linarith only [pi_lt_d20, hz'.1, hw'.1]
  · linarith only [pi_gt_d20, hz'.2, hw'.2]

theorem reduced_angle {a l : ℝ}
    (hz : 31156898063516385011892/10^24 < zStar a ∧ zStar a < 31156898063516385011893/10^24)
    (hw : 13726363916569316729737/10^24 < wStar a l ∧ wStar a l < 13726363916569316729738/10^24) :
    89146925299020/10^16 < angular a l ∧ angular a l < 89146925299021/10^16 := by
  have hz' : 311468220548638343022/10^22 < arctan (zStar a) ∧
      arctan (zStar a) < 311468220548638343043/10^22 := by
    apply atan_interval _ hz <;> norm_num [upper, lower]
  have hw' : 137255019385734248487/10^22 < arctan (wStar a l) ∧
      arctan (wStar a l) < 137255019385734248488/10^22 := by
    apply atan_interval _ hw <;> norm_num [upper, lower]
  have hd := sub_pos.mpr (arctan_lt_pi_div_two (zStar a))
  rw [angular, lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor
  · linarith only [pi_lt_d20, hz'.1, hw'.1]
  · linarith only [pi_gt_d20, hz'.2, hw'.2]

/-! ## The two square roots in the interval computation -/

def A (e n : ℤ) : ℝ := (e:ℝ)/n
def L (n f : ℤ) : ℝ := 2*(n:ℝ)/((n:ℝ)+f)

structure Bracket (a l : ℝ) (a₀ a₁ l₀ l₁ z w : ℤ) : Prop where
  range_a : 0 < a ∧ a < 1
  range_l : 0 < l ∧ l < 1
  a_bounds : (a₀:ℝ)/10^16 < a ∧ a < (a₁:ℝ)/10^16
  l_bounds : (l₀:ℝ)/10^16 < l ∧ l < (l₁:ℝ)/10^16
  z_bounds : (z:ℝ)/10^24 < zStar a ∧ zStar a < ((z:ℝ)+1)/10^24
  w_bounds : (w:ℝ)/10^24 < wStar a l ∧ wStar a l < ((w:ℝ)+1)/10^24

private theorem by_squares {x b d r : ℝ}
    (hx : 0 ≤ x) (hb : 0 < b) (hr : 0 < r) (he : x^2 = d/r)
    (hl : b^2*r < 10^48*d) (hu : 10^48*d < (b+1)^2*r) :
    b/10^24 < x ∧ x < (b+1)/10^24 := by
  have h : (0:ℝ) < 10^48 := by norm_num
  have hh : ((10:ℝ)^24)^2 = 10^48 := by norm_num
  constructor
  · apply (sq_lt_sq₀ (by positivity) hx).mp
    rw [he, div_pow, hh, div_lt_div_iff₀ h hr]
    linarith only [hl]
  · apply (sq_lt_sq₀ hx (by positivity)).mp
    rw [he, div_pow, hh, div_lt_div_iff₀ hr h]
    linarith only [hu]

theorem enclose {e n f a₀ a₁ l₀ l₁ z w : ℤ}
    (h : arith e n f a₀ a₁ l₀ l₁ z w) (hz : 0 < z) (hw : 0 < w) :
    Bracket (A e n) (L n f) a₀ a₁ l₀ l₁ z w := by
  have hc :
      0 < (e:ℝ) ∧ (e:ℝ) < n ∧ (n:ℝ) < f ∧
      (a₀:ℝ)*n < 10000000000000000*e ∧ (10000000000000000:ℝ)*e < (a₁:ℝ)*n ∧
      (l₀:ℝ)*((n:ℝ)+f) < 10000000000000000*(2*(n:ℝ)) ∧
      10000000000000000*(2*(n:ℝ)) < (l₁:ℝ)*((n:ℝ)+f) ∧
      (0:ℝ) < (n:ℝ)*((n:ℝ)+f)-2*(n:ℝ)*e ∧
      (z:ℝ)^2*e < 10^48*((n:ℝ)-e) ∧ 10^48*((n:ℝ)-e) < ((z:ℝ)+1)^2*e ∧
      (w:ℝ)^2*((n:ℝ)*((n:ℝ)+f)-2*(n:ℝ)*e)^2 < 10^48*((2*(n:ℝ))^2*((n:ℝ)-e)*e) ∧
      10^48*((2*(n:ℝ))^2*((n:ℝ)-e)*e) < ((w:ℝ)+1)^2*((n:ℝ)*((n:ℝ)+f)-2*(n:ℝ)*e)^2 := by
    unfold arith at h
    simp only [mul_assoc] at h ⊢
    exact_mod_cast h
  obtain ⟨he,hen,hnf,ha,hb,hl,hu,hd,hz₀,hz₁,hw₀,hw₁⟩ := hc
  have hn := he.trans hen
  have hf := hn.trans hnf
  have hnf' := add_pos hn hf
  have hr : 0 < A e n ∧ A e n < 1 :=
    ⟨div_pos he hn, (div_lt_one hn).mpr hen⟩
  have hs : 0 < L n f ∧ L n f < 1 :=
    ⟨div_pos (by positivity) hnf', (div_lt_one hnf').mpr (by linarith only [hnf])⟩
  have hp : 0 < (n:ℝ)-e := sub_pos.mpr hen
  have hc' : 1/A e n - 1 = ((n:ℝ)-e)/e := by
    unfold A
    field_simp
  have hez : zStar (A e n)^2 = ((n:ℝ)-e)/e := by
    unfold zStar
    rw [hc', Real.sq_sqrt (div_pos hp he).le]
  have hpos : 0 < 1-L n f + zStar (A e n)^2 :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hs.2) (sq_nonneg _)
  have hew : wStar (A e n) (L n f)^2 =
      ((2*(n:ℝ))^2*((n:ℝ)-e)*e)/((n:ℝ)*((n:ℝ)+f)-2*(n:ℝ)*e)^2 := by
    have hd' : 1-L n f + zStar (A e n)^2 =
        ((n:ℝ)*((n:ℝ)+f)-2*(n:ℝ)*e)/(((n:ℝ)+f)*e) := by
      rw [hez,L]
      field_simp
      ring
    rw [wStar, hd', div_pow, mul_pow, hez, L]
    field_simp
    ring
  have hz' : 0 < (z:ℝ) := by exact_mod_cast hz
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  have h₁ : 0 ≤ zStar (A e n) := Real.sqrt_nonneg _
  have h₂ : 0 ≤ wStar (A e n) (L n f) := div_nonneg (mul_nonneg hs.1.le h₁) hpos.le
  refine ⟨hr, hs, ?_, ?_, by_squares h₁ hz' he hez hz₀ hz₁,
    by_squares h₂ hw' (sq_pos_of_pos hd) hew hw₀ hw₁⟩
  · rw [A, div_lt_div_iff₀ (by norm_num) hn, div_lt_div_iff₀ hn (by norm_num)]
    constructor <;> linarith only [ha,hb]
  · rw [L, div_lt_div_iff₀ (by norm_num) hnf', div_lt_div_iff₀ hnf' (by norm_num)]
    constructor <;> linarith only [hl,hu]

theorem limiting_strict :
    8868620257085137/10^18 < angular (A E N) (L N F) ∧
    angular (A E N) (L N F) < 8868620257085138/10^18 := by
  have h := enclose full_data (by decide) (by decide)
  apply full_angle
  · have hh := h.z_bounds
    norm_num at hh ⊢
    exact hh
  · have hh := h.w_bounds
    norm_num at hh ⊢
    exact hh

theorem one_momentum :
    89146925299020/10^16 < angular (A E₁ N₁) (L N₁ F₁) ∧
    angular (A E₁ N₁) (L N₁ F₁) < 89146925299021/10^16 := by
  have h := enclose reduced_data (by decide) (by decide)
  apply reduced_angle
  · have hh := h.z_bounds
    norm_num at hh ⊢
    exact hh
  · have hh := h.w_bounds
    norm_num at hh ⊢
    exact hh

/-- Sine ratio used in the scalar eigenvalue test. -/
def sineThreshold (a r : ℝ) := sin ((2-r)*arcsin (√a)) / sin (r*arcsin (√a))

theorem star_angle {a : ℝ} (ha : 0 < a) (hu : a < 1) :
    π/2 - arctan (zStar a) = arcsin (√a) := by
  have h : 0 ≤ 1/a - 1 := sub_nonneg.mpr (one_le_div ha |>.mpr hu.le)
  rw [arctan_eq_arccos (show 0 ≤ zStar a from sqrt_nonneg _)]
  rw [zStar, sq_sqrt h, add_sub_cancel, one_div, sqrt_inv, inv_inv, arccos]
  ring

private theorem double_angle (z : ℝ) :
    let θ := π/2 - arctan z
    sin (2*θ) = 2*z/(1+z^2) ∧ cos (2*θ) = (z^2-1)/(1+z^2) := by
  have hp : 0 < 1+z^2 := by positivity
  have hq := sqrt_pos.mpr hp
  dsimp only
  rw [sin_two_mul, cos_two_mul, sin_pi_div_two_sub, cos_pi_div_two_sub, sin_arctan, cos_arctan]
  constructor
  · rw [show 2*(1/√(1+z^2))*(z/√(1+z^2)) = 2*z/(√(1+z^2))^2 by ring, sq_sqrt hp.le]
  · rw [div_pow, sq_sqrt hp.le]
    field_simp
    ring

/-- Equivalent scalar test. Here a = e/n and v = t/n in the notation
of the paper. Both angles lie strictly in the principal tangent interval. -/
theorem angular_iff_sine {a v r : ℝ} (ha : 0 < a) (hu : a < 1)
    (hv : 1 < v) (hr : 0 < r) (hr' : r < 1) :
    angular a (2/(1+v)) < r ↔ sineThreshold a r < v := by
  let z := zStar a
  let θ := π/2-arctan z
  let d := (1+v)*(1+z^2)-2
  have hp : 0 < 1+v := by linarith only [hv]
  have hq : 0 < 1+z^2 := by positivity
  have hd : 0 < d := by
    unfold d
    nlinarith only [hv, mul_nonneg hp.le (sq_nonneg z)]
  have hθ : θ = arcsin (√a) := star_angle ha hu
  have hθ₀ : 0 < θ := sub_pos.mpr (arctan_lt_pi_div_two z)
  have hθ₁ : θ < π/2 := by
    rw [hθ, arcsin_lt_pi_div_two]
    exact (sqrt_lt' zero_lt_one).mpr (by simpa using hu)
  have h₀ : 0 < r*θ := mul_pos hr hθ₀
  have h₁ : r*θ < π/2 := (mul_lt_of_lt_one_left hθ₀ hr').trans hθ₁
  have hc : 0 < cos (r*θ) := cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans h₀, h₁⟩
  have hs : 0 < sin (r*θ) := sin_pos_of_pos_of_lt_pi h₀ (h₁.trans (half_lt_self Real.pi_pos))
  have hw : wStar a (2/(1+v)) = 2*z/d := by
    change (2/(1+v))*z/(1-2/(1+v)+z^2) = _
    rw [show 1-2/(1+v)+z^2=d/(1+v) by unfold d; field_simp; ring]
    field_simp
  have he : arctan (2*z/d) < r*θ ↔ 2*z/d < tan (r*θ) := by
    have h := arctan_strictMono.lt_iff_lt (a := 2*z/d) (b := tan (r*θ))
    rwa [arctan_tan ((neg_lt_zero.mpr pi_div_two_pos).trans h₀) h₁] at h
  unfold angular sineThreshold
  rw [hw, ← hθ]
  change arctan (2*z/d)/θ < r ↔ sin ((2-r)*θ)/sin (r*θ) < v
  rw [div_lt_iff₀ hθ₀, he, tan_eq_sin_div_cos, div_lt_div_iff₀ hd hc, div_lt_iff₀ hs,
    sub_mul, sin_sub]
  have ht : sin (2*θ) = 2*z/(1+z^2) ∧ cos (2*θ) = (z^2-1)/(1+z^2) := double_angle z
  rw [ht.1,ht.2]
  unfold d
  field_simp
  rw [div_lt_iff₀ hq]
  constructor <;> intro h <;> linarith only [h]

/-! ## Normalized real input, observables and moments -/

def normU : ℝ := √(dot u u : ℤ)
def b : V ℝ := fun i => (u i : ℝ)/normU
def obsR (X : M ℤ) : M ℝ := fun i j => (X i j : ℝ)/unit
def bitR (h : ℕ) (X : M ℝ) : M ℝ := fun i j =>
  if same i j h then (1-2*q/3)*X i j + (2*q/3)*X (flip i h) (flip j h)
  else (1-4*q/3)*X i j

def depol (X : M ℝ) := bitR 4 (bitR 2 (bitR 1 X))
def rhoR := depol (fun i j => b i*b j)
def pullR (X : M ℝ) : V ℝ := fun i => dot (depol X i) b

/-- Expansion by rows of twice Tr(rho XᵀY). -/
def output (X Y : M ℝ) := 2 * ∑ i, ∑ j, dot (rhoR j) (X i)*Y i j
def input (X Y : M ℝ) := 2 * dot (pullR X) (pullR Y)

def realC : Pair ℝ := fun i j => output (obsR (H i)) (obsR (W j))
def realD : Pair ℝ := fun i j => input (obsR (H i)) (obsR (W j))
def realNoise (X : Fin 2 → M ℤ) : Pair ℝ := fun i j =>
  output (obsR (X i)) (obsR (X j)) - input (obsR (X i)) (obsR (X j))

def rescale (X : Pair ℤ) : Pair ℝ := fun i j => (X i j : ℝ)/normalization

private theorem normU_sq : normU^2 = (dot u u : ℤ) := by
  have h : (0:ℝ) ≤ (dot u u:ℤ) := by
    rw [witness_exact.2.1]
    norm_num
  exact sq_sqrt h

private theorem normU_pos : 0 < normU := by
  unfold normU
  rw [witness_exact.2.1]
  positivity

private theorem norm_pos : 0 < (normalization : ℝ) := by exact_mod_cast witness_exact.1
private theorem den_pos : 0 < (den : ℝ) := by norm_num [den,scale]
private theorem unit_pos : 0 < (unit : ℝ) := by norm_num [unit]

private theorem dot_cast (x y : V ℤ) :
    ((dot x y:ℤ):ℝ) = ∑ i, (x i:ℝ)*(y i:ℝ) := by simp [dot]

private theorem sums_div {J : Type} [Fintype J] (f : J → ℝ) (r : ℝ) :
    (∑ i, f i/r) = (∑ i, f i)/r := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul]

private theorem dot_div (x y : V ℤ) (a c : ℝ) :
    dot (fun i => (x i:ℝ)/a) (fun i => (y i:ℝ)/c) =
      ((dot x y:ℤ):ℝ)/(a*c) := by
  rw [dot_cast]
  simp only [dot, div_mul_div_comm, sums_div]

theorem normalized : dot b b = 1 := by
  unfold b
  rw [dot_div, ← pow_two, normU_sq]
  exact div_self (by rw [witness_exact.2.1]; norm_num)

theorem observable_symmetry (i : Fin 2) (j k : I) :
    obsR (H i) j k = obsR (H i) k j ∧ obsR (W i) j k = -obsR (W i) k j := by
  obtain ⟨hh,hw⟩ := witness_exact.2.2.1 i j k
  unfold obsR
  rw [hh, hw, Int.cast_neg, neg_div]
  exact ⟨rfl,rfl⟩

private theorem bit_real (h : ℕ) (X : M ℤ) (a : ℝ) :
    bitR h (fun i j => (X i j:ℝ)/a) = fun i j => (bit h X i j:ℝ)/((scale:ℝ)*a) := by
  funext i j
  simp only [bitR, bit]
  split <;> push_cast <;> simp only [q,scale,Q,Int.cast_ofNat] <;> ring

theorem depol_real (X : M ℤ) (a : ℝ) :
    depol (fun i j => (X i j:ℝ)/a) = fun i j => (T X i j:ℝ)/((den:ℝ)*a) := by
  rw [depol, bit_real,bit_real,bit_real]
  rw [den, Int.cast_pow]
  simp only [T, pow_succ, pow_zero, one_mul, mul_assoc]

theorem rho_real : rhoR = fun i j => (rho i j:ℝ)/((den:ℝ)*normU^2) := by
  have h : (fun i j => b i*b j) = fun i j => ((u i*u j:ℤ):ℝ)/normU^2 := by
    funext i j
    rw [b, b, div_mul_div_comm, Int.cast_mul, pow_two]
  rw [rhoR,h,depol_real]
  rfl

theorem pull_real (X : M ℤ) :
    pullR (obsR X) = fun i => (pull X i:ℝ)/((den:ℝ)*(unit:ℝ)*normU) := by
  unfold pullR obsR b
  rw [depol_real]
  funext i
  exact dot_div (T X i) u _ _

theorem centered (i : Fin 2) :
    dot (pullR (obsR (H i))) b = 0 ∧ dot (pullR (obsR (W i))) b = 0 := by
  obtain ⟨hh,hw⟩ := witness_exact.2.2.2.1 i
  unfold b
  rw [pull_real, pull_real, dot_div, dot_div, hh, hw, Int.cast_zero, zero_div]
  exact ⟨rfl,rfl⟩

private theorem normalization_eq :
    (normalization:ℝ) = (unit:ℝ)^2*(den:ℝ)^2*normU^2 := by
  rw [normU_sq]
  simp only [normalization, Int.cast_mul, Int.cast_pow]

theorem output_real (X Y : M ℤ) :
    output (obsR X) (obsR Y) = (out X Y:ℝ)/normalization := by
  have h (i j : I) :
      dot (rhoR j) (obsR X i)*obsR Y i j =
        ((dot (rho j) (X i)*Y i j:ℤ):ℝ)/((den:ℝ)*normU^2*(unit:ℝ)^2) := by
    rw [rho_real]
    change dot (fun k => (rho j k:ℝ)/((den:ℝ)*normU^2))
        (fun k => (X i k:ℝ)/unit)*((Y i j:ℝ)/unit) = _
    rw [dot_div, div_mul_div_comm, Int.cast_mul]
    ring
  rw [output]
  simp only [h, sums_div]
  rw [out, Int.cast_mul, Int.cast_mul, Int.cast_ofNat, normalization_eq,
    Int.cast_sum]
  simp only [Int.cast_sum]
  have hd := den_pos
  have hn := normU_pos
  have hu := unit_pos
  field_simp
  ring

theorem input_real (X Y : M ℤ) :
    input (obsR X) (obsR Y) = (tangent X Y:ℝ)/normalization := by
  rw [input, pull_real, pull_real, dot_div, tangent, Int.cast_mul, Int.cast_ofNat, normalization_eq]
  ring

theorem forms_real :
    realC = rescale C ∧ realD = rescale D ∧
    realNoise H = rescale Nq ∧ realNoise W = rescale Np := by
  have h (X : Fin 2 → M ℤ) :
      realNoise X = rescale (fun i j => noise (X i) (X j)) := by
    funext i j
    rw [realNoise, output_real, input_real, rescale, noise, Int.cast_sub, sub_div]
  exact ⟨funext fun i => funext fun j => output_real (H i) (W j),
    funext fun i => funext fun j => input_real (H i) (W j), h H,h W⟩

open scoped Matrix
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
def mat (X : Pair ℝ) : Mat := Matrix.of X

theorem output_trace (X Y : M ℝ) :
    output X Y = 2 * Matrix.trace
      (Matrix.of rhoR * ((Matrix.of X)ᵀ * Matrix.of Y)) := by
  rw [output, Matrix.trace]
  apply congrArg (fun v : ℝ => 2*v)
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    dot, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp only [mul_assoc]

private theorem det_rescale (X : Pair ℤ) :
    det (rescale X) = ((det X:ℤ):ℝ)/(normalization:ℝ)^2 := by
  simp only [det, rescale, Int.cast_sub, Int.cast_mul]
  ring

private theorem nonsingular {X : Pair ℤ} (hx : det X < 0) : IsUnit (mat (rescale X)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  change det (rescale X) ≠ 0
  rw [det_rescale]
  exact (div_neg_of_neg_of_pos (by exact_mod_cast hx) (sq_pos_of_pos norm_pos)).ne

private theorem pd_of_minor (X : Pair ℝ) (hs : X 0 1 = X 1 0)
    (ha : 0 < X 0 0) (hd : 0 < det X) : (mat X).PosDef := by
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, mat, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> first | rfl | exact hs | exact hs.symm
  · intro x hx
    have h : 0 < (X 0 0*x 0+X 0 1*x 1)^2 + det X*(x 1)^2 := by
      by_cases hh : x 1 = 0
      · have h₀ : x 0 ≠ 0 := by
          intro h₀
          apply hx
          funext i
          fin_cases i <;> first | exact h₀ | exact hh
        rw [hh, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
        exact sq_pos_of_ne_zero (mul_ne_zero ha.ne' h₀)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (mul_pos hd (sq_pos_of_ne_zero hh))
    apply pos_of_mul_pos_right _ ha.le
    simp only [dotProduct, Matrix.mulVec, mat, Matrix.of_apply, Pi.star_apply,
      star_trivial, Fin.sum_univ_two]
    unfold det at h
    rw [← hs] at h ⊢
    linarith only [h]

private theorem pd_rescale {X : Pair ℤ} (hs : X 0 1 = X 1 0)
    (ha : 0 < X 0 0) (hd : 0 < det X) : (mat (rescale X)).PosDef := by
  apply pd_of_minor
  · simp only [rescale,hs]
  · exact div_pos (by exact_mod_cast ha) norm_pos
  · rw [det_rescale]
    exact div_pos (by exact_mod_cast hd) (sq_pos_of_pos norm_pos)

theorem matrix_conditions :
    IsUnit (mat realC) ∧ IsUnit (mat realD) ∧
    (mat (realNoise H)).PosDef ∧ (mat (realNoise W)).PosDef := by
  obtain ⟨_,_,_,_,hc,hd,hq,hq₀,hq₁,hp,hp₀,hp₁⟩ := witness_exact
  obtain ⟨hC,hD,hQ,hP⟩ := forms_real
  rw [hC,hD,hQ,hP]
  exact ⟨nonsingular hc, nonsingular hd, pd_rescale hq hq₀ hq₁, pd_rescale hp hp₀ hp₁⟩

def dual (X Y : Mat) := (X*Y⁻¹*Xᵀ) 0 0

private theorem dual_eq (X Y : Pair ℝ) (hs : Y 0 1 = Y 1 0) :
    dual (mat X) (mat Y) = adj Y (X 0 0) (X 0 1) / det Y := by
  rw [dual, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two, Ring.inverse_eq_inv]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, mat, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, det, adj, ← hs]
  ring

private theorem dual_rescale (X Y : Pair ℤ) (hs : Y 0 1 = Y 1 0)
    (hd : 0 < det Y) :
    dual (mat (rescale X)) (mat (rescale Y)) =
      ((adj Y (X 0 0) (X 0 1):ℤ):ℝ) / ((normalization:ℝ)*((det Y : ℤ):ℝ)) := by
  rw [dual_eq _ _ (by simp only [rescale,hs]), det_rescale]
  have hd' : 0 < ((det Y:ℤ):ℝ) := by exact_mod_cast hd
  have hn := norm_pos
  simp only [adj, rescale, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  field_simp
  ring

def nReal := realNoise H 0 0
def eReal := dual (mat realD) (mat (realNoise W))
def tReal := dual (mat realD + mat realC) (mat (realNoise W))

theorem scalar_forms :
    nReal = (N:ℝ)/((normalization:ℝ)*((det Np : ℤ):ℝ)) ∧
    eReal = (E:ℝ)/((normalization:ℝ)*((det Np : ℤ):ℝ)) ∧
    tReal = (F:ℝ)/((normalization:ℝ)*((det Np : ℤ):ℝ)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hp,_,hd⟩ := witness_exact
  obtain ⟨hC,hD,hQ,hP⟩ := forms_real
  rw [nReal,eReal,tReal,hC,hD,hQ,hP]
  have h : mat (rescale D) + mat (rescale C) = mat (rescale (D+C)) := by
    ext i j
    simp only [mat,rescale,Matrix.add_apply,Matrix.of_apply,Pi.add_apply,Int.cast_add,add_div]
  rw [h]
  refine ⟨?_, dual_rescale D Np hp hd, dual_rescale (D+C) Np hp hd⟩
  rw [N,Int.cast_mul]
  exact (mul_div_mul_right (Nq 0 0:ℝ) normalization (by exact_mod_cast hd.ne' : ((det Np : ℤ):ℝ) ≠ 0)).symm

private theorem cancel_scale (n e f : ℤ) (r : ℝ) (hr : 0 < r) :
    ((e:ℝ)/r)/((n:ℝ)/r) = A e n ∧
    (2*((n:ℝ)/r))/((n:ℝ)/r+(f:ℝ)/r) = L n f := by
  constructor
  · exact div_div_div_cancel_right₀ hr.ne' _ _
  · rw [← add_div, ← mul_div_assoc]
    exact div_div_div_cancel_right₀ hr.ne' _ _

theorem scalar_ratios :
    eReal/nReal = A E N ∧ 2*nReal/(nReal+tReal) = L N F := by
  obtain ⟨hn,he,hf⟩ := scalar_forms
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hd⟩ := witness_exact
  rw [hn,he,hf]
  exact cancel_scale N E F _ (mul_pos norm_pos (by exact_mod_cast hd))

def eOne := (realD 0 0)^2 / realNoise W 0 0
def tOne := (realD 0 0 + realC 0 0)^2 / realNoise W 0 0

theorem one_ratios :
    eOne/nReal = A E₁ N₁ ∧ 2*nReal/(nReal+tOne) = L N₁ F₁ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hp,_⟩ := witness_exact
  have hn := norm_pos
  have hp' : 0 < (Np 0 0:ℝ) := by exact_mod_cast hp
  let r := (normalization:ℝ)*(Np 0 0:ℝ)
  obtain ⟨hC,hD,hQ,hP⟩ := forms_real
  have hn₁ : nReal = (N₁:ℝ)/r := by
    rw [nReal,hQ,N₁,Int.cast_mul]
    exact (mul_div_mul_right (Nq 0 0:ℝ) normalization hp'.ne').symm
  have he₁ : eOne = (E₁:ℝ)/r := by
    rw [eOne,hD,hP]
    simp only [E₁, r, rescale, Int.cast_mul]
    field_simp
    ring
  have ht₁ : tOne = (F₁:ℝ)/r := by
    rw [tOne,hD,hC,hP]
    simp only [F₁, r, rescale, Int.cast_mul, Int.cast_add]
    rw [← add_div]
    field_simp
    ring
  rw [hn₁,he₁,ht₁]
  exact cancel_scale N₁ E₁ F₁ r (mul_pos hn hp')

/-- The three limiting angles in the Gaussian test reduce to the single
arctangent in the criterion. The strict branch condition is l < 1. -/
theorem limit_angles (a l : ℝ) (hl : l < 1) :
    let z := zStar a
    let α := 2*arctan z - π/2
    let β := π/2
    let γ := -(π/2) + arctan (z/(1-l))
    (π/2+2*γ-α)/(β-α) = angular a l := by
  let z := zStar a
  have hd : 0 < 1-l := sub_pos.mpr hl
  have he : z/(1-l)*(-z) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hd]
    nlinarith only [hd, sq_nonneg z]
  have ht : arctan (z/(1-l)) - arctan z = arctan (wStar a l) := by
    rw [sub_eq_add_neg, ← arctan_neg, arctan_add he]
    apply congrArg arctan
    change (z/(1-l)+ -z)/(1-z/(1-l)*(-z)) = l*z/(1-l+z^2)
    have hp : 0 < 1-l+z^2 := add_pos_of_pos_of_nonneg hd (sq_nonneg _)
    rw [div_eq_div_iff (sub_pos.mpr he).ne' hp.ne']
    field_simp
    ring
  dsimp only
  unfold angular
  rw [← ht]
  change (π/2+2*(-(π/2)+arctan (z/(1-l)))-(2*arctan z-π/2))/
    (π/2-(2*arctan z-π/2)) = _ / (π/2-arctan z)
  rw [show π/2-(2*arctan z-π/2) = 2*(π/2-arctan z) by ring,
    show π/2+2*(-(π/2)+arctan (z/(1-l)))-(2*arctan z-π/2) =
      2*(arctan (z/(1-l))-arctan z) by ring]
  exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)

/-- The rank-one Gaussian substitution removes the constant residual
from the polarized bracket precisely under its stated linear relation. -/
theorem polarized_bracket (a d b c k θ ψ : ℝ)
    (h : b*(a^2+d^2)-2*c*a+k = 0) (hθ : sin θ ≠ 0) (hψ : sin ψ ≠ 0) :
    let z := d*cos θ/sin θ-a
    let w := d*cos ψ/sin ψ-a
    (b*z*w+c*(z+w)+k)*sin θ*sin ψ =
      b*d^2*cos (θ+ψ)+(c-b*a)*d*sin (θ+ψ) := by
  dsimp only
  rw [cos_add, sin_add]
  field_simp
  linarith only [congrArg (fun x : ℝ => x*(sin θ*sin ψ)^2) h]

/-! ## Two momenta and the one-momentum control -/

/-- Inputs to the limiting angular test for the normalized observables. -/
theorem two_mode_scalars :
    0 < eReal ∧ eReal < nReal ∧ nReal < tReal ∧
    9990301891491713/10^16 < eReal/nReal ∧ eReal/nReal < 9990301891491714/10^16 ∧
    3050204378445641/10^16 < 2*nReal/(nReal+tReal) ∧
    2*nReal/(nReal+tReal) < 3050204378445642/10^16 := by
  have h := enclose full_data (by decide) (by decide)
  have he : 0 < E ∧ E < N ∧ N < F := ⟨full_data.1,full_data.2.1,full_data.2.2.1⟩
  have hd : 0 < det Np := witness_exact.2.2.2.2.2.2.2.2.2.2.2
  have hp := mul_pos norm_pos (show 0 < ((det Np : ℤ):ℝ) by exact_mod_cast hd)
  obtain ⟨hn, hx, hf⟩ := scalar_forms
  rw [scalar_ratios.1,scalar_ratios.2,hn,hx,hf]
  exact ⟨div_pos (by exact_mod_cast he.1) hp,
    div_lt_div_of_pos_right (by exact_mod_cast he.2.1) hp,
    div_lt_div_of_pos_right (by exact_mod_cast he.2.2) hp,
    by simpa only [Int.cast_ofNat] using h.a_bounds.1,
    by simpa only [Int.cast_ofNat] using h.a_bounds.2,
    by simpa only [Int.cast_ofNat] using h.l_bounds.1,
    by simpa only [Int.cast_ofNat] using h.l_bounds.2⟩

def threshold := angular (eReal/nReal) (2*nReal/(nReal+tReal))
def reducedThreshold := angular (eOne/nReal) (2*nReal/(nReal+tOne))

/-- Strict lower and upper bounds on the actual limiting two-mode ratio. -/
theorem threshold_bounds :
    8868620257085137/10^18 < threshold ∧ threshold < 8868620257085138/10^18 := by
  rw [threshold,scalar_ratios.1,scalar_ratios.2]
  exact limiting_strict

theorem reduced_bounds :
    89146925299020/10^16 < reducedThreshold ∧ reducedThreshold < 89146925299021/10^16 := by
  rw [reducedThreshold,one_ratios.1,one_ratios.2]
  exact one_momentum

/-- Strict gap of more than 9.7429 × 10⁻⁹ in the angular comparison.
With the first momentum alone the exponent is too small. -/
theorem angular_margin :
    97429/10^13 < s-threshold ∧ threshold < s ∧ s < reducedThreshold := by
  unfold s
  exact ⟨by linarith only [threshold_bounds.2], by linarith only [threshold_bounds.2],
    by linarith only [reduced_bounds.1]⟩

/-- The strict scalar inequality in the sine parametrization. -/
theorem sine_strict : sineThreshold (eReal/nReal) s < tReal/nReal := by
  obtain ⟨he,hen,hnt,_,_,_,_⟩ := two_mode_scalars
  have hn := he.trans hen
  apply (angular_iff_sine (div_pos he hn) ((div_lt_one hn).mpr hen)
    ((one_lt_div hn).mpr hnt) (by norm_num [s]) (by norm_num [s])).mp
  rw [show 2/(1+tReal/nReal) = 2*nReal/(nReal+tReal) by field_simp]
  exact angular_margin.2.1

/-- Independent exponent comparison from the four one-sided estimates
in the last table of the paper. Their contour and interpolation proofs are
external hypotheses, separate from the angular calculation. -/
theorem strip_margin {entropy omega amplitude bStar height : ℝ}
    (h₁ : -880290571411/10^15 < entropy+omega-log 2)
    (h₂ : 33482418244158/10^15 < amplitude)
    (h₃ : bStar-log 2 < 18250645253092/10^15)
    (h₄ : 2*height < 47833670946712/10^15) :
    229717101/10^15 < entropy+omega+2*amplitude-bStar-2*height := by
  linarith only [h₁,h₂,h₃,h₄]

private def meanNumerator (X : M ℤ) := ∑ i, ∑ j, rho i j * X j i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
private theorem means_zero :
    ∀ i : Fin 2, meanNumerator (H i) = 0 ∧ meanNumerator (W i) = 0 := by decide +kernel

private theorem mean_trace (X : M ℤ) :
    Matrix.trace (Matrix.of rhoR * Matrix.of (obsR X)) =
    (meanNumerator X : ℝ) / ((den:ℝ)*normU^2*unit) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    rho_real, obsR, meanNumerator, Int.cast_sum, Int.cast_mul, div_mul_div_comm, sums_div]

theorem output_centered (i : Fin 2) :
    Matrix.trace (Matrix.of rhoR * Matrix.of (obsR (H i))) = 0 ∧
    Matrix.trace (Matrix.of rhoR * Matrix.of (obsR (W i))) = 0 := by
  rw [mean_trace,mean_trace,(means_zero i).1,(means_zero i).2,Int.cast_zero,zero_div]
  exact ⟨rfl,rfl⟩

/-- Match the unreduced square-root parametrization in the two-mode criterion. -/
theorem criterion_parameters {n e t : ℝ} (he : 0 < e) (hn : e < n) (ht : n < t) :
    let r := √(n/e)
    let a := 1/r
    let k := 2*√(n*e)/(n+t)
    a^2 = e/n ∧ k/a = 2*n/(n+t) ∧ zStar (e/n) = √(r^2-1) := by
  have hn' := he.trans hn
  have ht' := hn'.trans ht
  have hs : √(n*e)*√(n/e) = n := by
    rw [← Real.sqrt_mul (mul_pos hn' he).le, show n*e*(n/e) = n^2 by field_simp; ring,
      Real.sqrt_sq hn'.le]
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [div_pow, Real.sq_sqrt (div_pos hn' he).le, one_pow, one_div, inv_div]
  · rw [one_div, div_inv_eq_mul, div_mul_eq_mul_div, mul_assoc, hs]
  · rw [zStar, Real.sq_sqrt (div_pos hn' he).le, one_div, inv_div]

/-- All finite scalar hypotheses for the normalized two-mode data. -/
theorem angular_criterion :
    let r := √(nReal/eReal)
    let a := 1/r
    let k := 2*√(nReal*eReal)/(nReal+tReal)
    let z := √(r^2-1)
    let l := k/a
    0 < eReal ∧ eReal < nReal ∧ 0 < l ∧ l < 1 ∧
    arctan (l*z/(1-l+z^2)) / (π/2-arctan z) < s := by
  obtain ⟨he,hn,ht,_,_,hl,hu⟩ := two_mode_scalars
  obtain ⟨_,hl',hz⟩ := criterion_parameters he hn ht
  dsimp only
  rw [hl',← hz]
  exact ⟨he,hn,by linarith only [hl],by linarith only [hu],angular_margin.2.1⟩

namespace Fixed

/-! ## Fixed Gaussian widths

These integer matrices follow the coordinates (η₁, η₂, y₁, y₂, x).
The widths are 1/R. Both width parameters and the two input parameters
of each determinant are specified in units of 1/R.
-/

abbrev J := Fin 5
abbrev Row := J → ℤ
abbrev TwoRows := Fin 2 → Row
abbrev Mat5 := Matrix J J ℤ

def R : ℤ := 1000000000000
def tr (X : Pair ℤ) : Pair ℤ := fun i j => X j i
def prod2 (X Y : Pair ℤ) : Pair ℤ := fun i j => X i 0 * Y 0 j + X i 1 * Y 1 j
def ad (X : Pair ℤ) : Pair ℤ := ![![X 1 1,-X 0 1],![-X 1 0,X 0 0]]
def shift (v : ℤ) : Pair ℤ := ![![0,0],![0,v]]

def d := det D
def q0 : Pair ℤ := Nq + shift (R*normalization)
def dQ := det q0
def p0 : Pair ℤ := fun i j =>
  R*normalization*prod2 (tr (ad D)) (prod2 Np (ad D)) i j + shift (d*d) i j

def eta : TwoRows := ![![1,0,0,0,0],![0,1,0,0,0]]
def y : TwoRows := ![![0,0,1,0,0],![0,0,0,1,0]]
def x : Row := ![0,0,0,0,1]
def xp : Row := ![-1,0,0,0,1]
def mid (phase : ℤ) : TwoRows := ![![-1,0,-2*phase,0,2],![0,0,0,-2*phase,0]]
def displacement (i : Fin 2) (j : J) :=
  prod2 C (ad D) i 0 * eta 0 j + prod2 C (ad D) i 1 * eta 1 j
def left : TwoRows := fun i j => 2*d*y i j - displacement i j
def right : TwoRows := fun i j => 2*d*y i j + displacement i j

def core (X : TwoRows) (G : Pair ℤ) (i j : J) :=
  X 0 i*(G 0 0*X 0 j + G 0 1*X 1 j) + X 1 i*(G 1 0*X 0 j + G 1 1*X 1 j)
def sq (X : TwoRows) (i j : J) := X 0 i*X 0 j + X 1 i*X 1 j

/-- A common factor 4 R det(D)^2 det(q0) clears the denominators for
all eight matrices. The half-midpoint is included in the first term. -/
def kernel (phase l r z w : ℤ) : Mat5 := Matrix.of fun i j =>
  2*R*d*d*normalization * core (mid phase) (ad q0) i j +
  2*dQ * core eta p0 i j + dQ*(l*sq left i j+r*sq right i j) +
  4*d*d*dQ*(z*x i*x j + w*xp i*xp j)

def laplace : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n+1, X => ∑ j : Fin (n+1), (-1:ℤ)^j.val*X 0 j*laplace n (X.submatrix Fin.succ j.succAbove)

theorem laplace_det (n : ℕ) (X : Matrix (Fin n) (Fin n) ℤ) : laplace n X = X.det := by
  induction n with
  | zero => simp [laplace]
  | succ n ih =>
    rw [laplace, Matrix.det_succ_row_zero]
    simp only [ih]

def kdet (phase l r z w : ℤ) := laplace 5 (kernel phase l r z w)

def c0 (r : ℤ) := kdet 1 r r 0 0
def b0 (r : ℤ) := kdet 1 r r R 0 - c0 r
def a0 (r : ℤ) := kdet 1 r r R R - 2*b0 r - c0 r

def a₁ := a0 1
def b₁ := b0 1
def c₁ := c0 1
def a₂ := a0 (R*R)
def b₂ := b0 (R*R)
def c₂ := c0 (R*R)
def K := kdet 1 (R*R) 1 0 1
def M := kdet 1 (R*R) 1 R 1 - K

def U := a₁*c₂ - a₂*c₁
def V := 2*(a₁*b₂ - a₂*b₁)
def T := 2*(b₁*c₂ - b₂*c₁)
def Y := T*V-U*U

def denA := a₁*U-b₁*V
def denB := b₂*V-a₂*U
def denG := M*U-K*V

def enclosed (j a r : ℤ) : Prop :=
  0 < r ∧ 0 < a ∧ j^2*r^2 < 10^48*a^2*Y ∧ 10^48*a^2*Y < (j+1)^2*r^2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
theorem finite_data :
    0 < dQ ∧ 0 < V ∧ 0 < U ∧ 0 < T ∧ 0 < Y ∧ 0 < K ∧
    0 < b₁ ∧ 0 < c₁ ∧ 0 < b₂ ∧ 0 < c₂ ∧
    a₁*T-2*b₁*U+c₁*V = 0 ∧ a₂*T-2*b₂*U+c₂*V = 0 ∧
    enclosed 62374346302552451105656 a₁ denA ∧
    enclosed 22381257760 a₂ denB ∧
    enclosed 44831387608848386563564 M denG := by
  unfold enclosed
  decide +kernel

/-- The common denominator cleared in all determinant evaluations. -/
def weightScale : ℝ := 4*(R:ℝ)*(d:ℝ)^2*(dQ:ℝ)

theorem scale_positive : 0 < weightScale := by
  have hd : (d:ℝ) < 0 := by exact_mod_cast witness_exact.2.2.2.2.2.1
  have hq : 0 < (dQ:ℝ) := by exact_mod_cast finite_data.1
  have hr : 0 < (R:ℝ) := by norm_num [R]
  unfold weightScale
  exact mul_pos (mul_pos (mul_pos (by norm_num) hr) (sq_pos_of_ne_zero hd.ne)) hq

/-- Divide out the common denominator. The first factor of 1/2 uses twice
the midpoint. The last two shifted receiver rows are multiplied by 2d. -/
theorem kernel_entry (phase l r z w : ℤ) (i j : J) :
    (kernel phase l r z w i j:ℝ)/weightScale =
      (normalization:ℝ)*(core (mid phase) (ad q0) i j:ℝ)/(2*(dQ:ℝ)) +
      (core eta p0 i j:ℝ)/(2*(R:ℝ)*(d:ℝ)^2) +
      ((l:ℝ)*(sq left i j:ℝ)+(r:ℝ)*(sq right i j:ℝ))/(4*(R:ℝ)*(d:ℝ)^2) +
      ((z:ℝ)*(x i:ℝ)*(x j:ℝ)+(w:ℝ)*(xp i:ℝ)*(xp j:ℝ))/(R:ℝ) := by
  have hd : (d:ℝ) ≠ 0 := by
    have h : (d:ℝ) < 0 := by exact_mod_cast witness_exact.2.2.2.2.2.1
    exact h.ne
  have hq : 0 < (dQ:ℝ) := by exact_mod_cast finite_data.1
  have hr : 0 < (R:ℝ) := by norm_num [R]
  simp only [kernel, Matrix.of_apply, weightScale, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
  field_simp
  ring

def realKernel (phase l r z w : ℤ) : Matrix J J ℝ :=
  weightScale⁻¹ • (kernel phase l r z w).map Int.cast

private theorem cast_det (X : Mat5) :
    (X.map (Int.cast : ℤ → ℝ)).det = (X.det:ℝ) := by
  have h : X.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix X := by
    ext i j
    rfl
  rw [h, ← RingHom.map_det]
  rfl

theorem kernel_det (phase l r z w : ℤ) :
    (realKernel phase l r z w).det = (kdet phase l r z w:ℝ)/weightScale^5 := by
  rw [realKernel, Matrix.det_smul, cast_det, kdet, laplace_det]
  simp only [J,Fintype.card_fin,inv_pow,div_eq_mul_inv,mul_comm]

/-! ## Relation of the scaled kernels to the normalized two-mode matrices -/

def unpack (X : Pair ℤ) : Mat := Matrix.of fun i j => (X i j:ℝ)
def pad (z : ℝ) : Mat := !![0,0;0,z]
def Yq : Mat := mat (realNoise H) + pad R
def Yp : Mat := ((mat realD)⁻¹)ᵀ * (mat (realNoise W) * (mat realD)⁻¹) + pad (1/R)

private theorem pad_int (z : ℤ) : unpack (shift z) = pad z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unpack, pad, shift]

private theorem unpack_mul (X B : Pair ℤ) :
    unpack (prod2 X B) = unpack X * unpack B := by
  ext i j
  simp [prod2, unpack, Matrix.mul_apply, Fin.sum_univ_two]

private theorem unpack_ad (X : Pair ℤ) :
    unpack (ad X) = (unpack X).adjugate := by
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unpack, ad]

private theorem rescale_unpacked (X : Pair ℤ) :
    mat (rescale X) = (normalization:ℝ)⁻¹ • unpack X := by
  ext i j
  simp [mat,rescale,unpack,div_eq_mul_inv,mul_comm]

private theorem rescale_inverse (X : Pair ℤ) :
    (mat (rescale X))⁻¹ = ((normalization:ℝ)/((det X : ℤ):ℝ)) • unpack (ad X) := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, unpack_ad]
  have hd : (mat (rescale X)).det = ((det X : ℤ):ℝ)/(normalization:ℝ)^2 := by
    rw [Matrix.det_fin_two]
    exact det_rescale X
  rw [hd, rescale_unpacked]
  have ha : ((normalization:ℝ)⁻¹ • unpack X).adjugate =
      (normalization:ℝ)⁻¹ • (unpack X).adjugate := by
    rw [Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [ha,smul_smul]
  congr 1
  have hp := norm_pos
  rw [inv_div,div_mul_eq_mul_div, pow_two, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]

theorem normalized_commutator :
    mat realC * (mat realD)⁻¹ = (d:ℝ)⁻¹ • unpack (prod2 C (ad D)) := by
  rw [forms_real.1,forms_real.2.1,rescale_inverse,rescale_unpacked,unpack_mul,
    Matrix.smul_mul, Matrix.mul_smul,smul_smul]
  rw [div_eq_mul_inv, inv_mul_cancel_left₀ norm_pos.ne']
  rfl

theorem position_inverse : Yq⁻¹ = ((normalization:ℝ)/(dQ:ℝ)) • unpack (ad q0) := by
  have hp := norm_pos
  have h : Yq = mat (rescale q0) := by
    rw [Yq,forms_real.2.2.1]
    ext i j
    simp only [mat,rescale,q0,Pi.add_apply,Matrix.add_apply,Matrix.of_apply,Int.cast_add]
    have hh : ((shift (R*normalization) i j:ℤ):ℝ) = pad (R*normalization:ℤ) i j :=
      congrArg (fun X : Mat => X i j) (pad_int _)
    rw [hh, Int.cast_mul,add_div]
    fin_cases i <;> fin_cases j <;> simp [pad,hp.ne']
  rw [h]
  exact rescale_inverse q0

theorem momentum_form : Yp = (1/((R:ℝ)*(d:ℝ)^2)) • unpack p0 := by
  have hr : 0 < (R:ℝ) := by norm_num [R]
  have hd : (d:ℝ) ≠ 0 := by
    have h : (d:ℝ) < 0 := by exact_mod_cast witness_exact.2.2.2.2.2.1
    exact h.ne
  have hn := norm_pos
  have hp : unpack p0 =
      ((R:ℝ)*normalization) • ((unpack (ad D))ᵀ * (unpack Np * unpack (ad D))) +
      pad ((d:ℝ)^2) := by
    rw [← unpack_mul, show (unpack (ad D))ᵀ = unpack (tr (ad D)) by rfl, ← unpack_mul]
    rw [show (d:ℝ)^2 = ((d*d:ℤ):ℝ) by rw [Int.cast_mul,pow_two], ← pad_int]
    ext i j
    simp only [unpack,p0,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Int.cast_add, Int.cast_mul]
  rw [Yp,forms_real.2.1, forms_real.2.2.2,rescale_inverse,rescale_unpacked,
    Matrix.transpose_smul, hp, smul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul,smul_smul,d]
  congr 1
  · congr 1
    unfold d at hd
    field_simp
    all_goals ring
  · ext i j
    unfold d at hd
    fin_cases i <;> fin_cases j <;> simp [pad]
    field_simp

/-! ## Recovering the two determinant brackets from their samples -/

abbrev Real5 := Matrix J J ℝ

private def update (A : Real5) (p q : J → ℝ) (z w : ℝ) :=
  (A.updateRow 0 (A 0 + (-w) • q)).updateRow 4 (A 4 + z • p + w • q)

/-- The two modified rows have proportional w terms. The term quadratic
in w therefore contains a determinant with repeated rows. -/
private theorem interpolation (A : Real5) (p q : J → ℝ) (z w : ℝ) :
    let f := fun u v => (update A p q u v).det
    f z w = (f 1 1 - f 1 0 - f 0 1 + f 0 0)*z*w +
      (f 1 0 - f 0 0)*z + (f 0 1 - f 0 0)*w + f 0 0 := by
  have sw (u v : J → ℝ) : (A.updateRow 0 u).updateRow 4 v =
      (A.updateRow 4 v).updateRow 0 u := by
    ext i j
    fin_cases i <;> rfl
  have dup : ((A.updateRow 4 q).updateRow 0 q).det = 0 := by
    apply Matrix.det_zero_of_row_eq (show (0:J) ≠ 4 by decide)
    rw [Matrix.updateRow_self, Matrix.updateRow_ne (by decide : (4:J) ≠ 0),
      Matrix.updateRow_self]
  simp only [update, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  simp only [sw]
  simp only [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, dup]
  ring

private def base5 (l r : ℤ) := (kernel 1 l r 0 0).map (Int.cast : ℤ → ℝ)
private def deltaRow (u : Row) (j : J) := ((4*d*d*dQ*R*u j:ℤ):ℝ)

/-- Determinant before division by the common scale. z and w have their
unscaled real values, so the node 1 corresponds to the integer R. -/
def bracket (l r : ℤ) (z w : ℝ) :=
  (update (base5 l r) (deltaRow x) (deltaRow xp) z w).det

theorem sample (l r z w : ℤ) :
    bracket l r ((z:ℝ)/R) ((w:ℝ)/R) = (kdet 1 l r z w:ℝ) := by
  have h :
      update (base5 l r) (deltaRow x) (deltaRow xp) ((z:ℝ)/R) ((w:ℝ)/R) =
      (kernel 1 l r z w).map (Int.cast : ℤ → ℝ) := by
    ext i j
    have hx : x i = if i = 4 then 1 else 0 := by fin_cases i <;> rfl
    have hp : xp i = (if i = 4 then 1 else 0) - (if i = 0 then 1 else 0) := by
      fin_cases i <;> rfl
    have hr : 0 < (R:ℝ) := by norm_num [R]
    simp only [update, base5, deltaRow, Matrix.updateRow_apply, Matrix.map_apply,
      kernel, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hx, hp, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_zero]
    split_ifs with h4 h0 h0
    · exact False.elim ((show (4:J) ≠ 0 by decide) (h4.symm.trans h0))
    · subst i
      norm_num
      field_simp
      ring
    · subst i
      norm_num
      field_simp
      ring
    · norm_num
  rw [bracket,h,kdet,laplace_det,cast_det]

private theorem interpolate_bracket (l r : ℤ) (z w : ℝ) :
    let f := bracket l r
    f z w = (f 1 1 - f 1 0 - f 0 1 + f 0 0)*z*w +
      (f 1 0 - f 0 0)*z + (f 0 1 - f 0 0)*w + f 0 0 :=
  interpolation (base5 l r) (deltaRow x) (deltaRow xp) z w

private theorem symmetric_bracket (r : ℤ)
    (hs : kdet 1 r r 0 R = kdet 1 r r R 0) (z w : ℝ) :
    bracket r r z w = (a0 r:ℝ)*z*w + (b0 r:ℝ)*(z+w) + (c0 r:ℝ) := by
  have hr : (R:ℝ) ≠ 0 := by norm_num [R]
  have h₀ := sample r r 0 0
  have h₁ := sample r r R 0
  have h₂ := sample r r 0 R
  have h₃ := sample r r R R
  simp only [Int.cast_zero,zero_div,div_self hr,hs] at h₀ h₁ h₂ h₃
  rw [interpolate_bracket]
  simp only [h₀,h₁,h₂,h₃,a0,b0,c0,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
private theorem symmetry_checks :
    kdet 1 1 1 0 R = kdet 1 1 1 R 0 ∧
    kdet 1 (R*R) (R*R) 0 R = kdet 1 (R*R) (R*R) R 0 := by decide +kernel

theorem determinant_brackets (z w : ℝ) :
    bracket 1 1 z w = (a₁:ℝ)*z*w + (b₁:ℝ)*(z+w) + (c₁:ℝ) ∧
    bracket (R*R) (R*R) z w = (a₂:ℝ)*z*w + (b₂:ℝ)*(z+w) + (c₂:ℝ) ∧
    bracket (R*R) 1 z (1/R) = (M:ℝ)*z+(K:ℝ) := by
  refine ⟨symmetric_bracket _ symmetry_checks.1 _ _, symmetric_bracket _ symmetry_checks.2 _ _, ?_⟩
  have h₀ := sample (R*R) 1 0 1
  have h₁ := sample (R*R) 1 R 1
  have hr : (R:ℝ) ≠ 0 := by norm_num [R]
  simp only [Int.cast_zero,zero_div,Int.cast_one,div_self hr] at h₀ h₁
  rw [M,K,Int.cast_sub,←h₀,←h₁]
  have h (x : ℝ) := interpolate_bracket (R*R) 1 x (1/R)
  rw [h z,h 1,h 0]
  ring

def center : ℝ := (U:ℝ)/V
def radius : ℝ := √(Y:ℝ)/V
def offset : ℝ := (K:ℝ)/M
def argument (a r : ℤ) := (a:ℝ)*√(Y:ℝ)/r
def α := arctan (argument a₁ denA)
def β := arctan (argument a₂ denB)
def γ := arctan (argument M denG)
def ratio := (2*γ-α)/(π-β-α)

private theorem fixed_Y : 0 < (Y:ℝ) := by
  exact_mod_cast finite_data.2.2.2.2.1

private theorem argument_bounds {j a r : ℤ} (hj : 0 < j) (hc : enclosed j a r) :
    (j:ℝ)/10^24 < argument a r ∧ argument a r < ((j:ℝ)+1)/10^24 := by
  obtain ⟨hr,ha,hl,hu⟩ := hc
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have he : (argument a r)^2 = ((a:ℝ)^2*Y)/(r:ℝ)^2 := by
    rw [argument, div_pow, mul_pow, sq_sqrt fixed_Y.le]
  have hp := fixed_Y
  apply by_squares (by unfold argument; positivity) (by exact_mod_cast hj)
    (sq_pos_of_pos hr') he
  · rw [← mul_assoc]
    exact_mod_cast hl
  · rw [← mul_assoc]
    exact_mod_cast hu

theorem parameters :
    0 < radius ∧ 0 < offset ∧ offset < center ∧
    0 < (a₁:ℝ)*center-b₁ ∧ 0 < (b₂:ℝ)-a₂*center ∧
    (a₁:ℝ)*(center^2+radius^2)-2*b₁*center+c₁ = 0 ∧
    (a₂:ℝ)*(center^2+radius^2)-2*b₂*center+c₂ = 0 := by
  obtain ⟨_,hv,_,_,_,hk,_,_,_,_,h₁,h₂,hA,hB,hG⟩ := finite_data
  have hv' : 0 < (V:ℝ) := by exact_mod_cast hv
  have hm : 0 < (M:ℝ) := by exact_mod_cast hG.2.1
  have hy := fixed_Y
  have h : center^2+radius^2=(T:ℝ)/V := by
    rw [center, radius, div_pow,div_pow,sq_sqrt hy.le,Y,Int.cast_sub,Int.cast_mul,Int.cast_mul]
    field_simp
    ring
  rw [h]
  have hA' : 0 < (a₁:ℝ)*U-(b₁:ℝ)*V := by exact_mod_cast hA.1
  have hB' : 0 < (b₂:ℝ)*V-(a₂:ℝ)*U := by exact_mod_cast hB.1
  have hG' : 0 < (M:ℝ)*U-(K:ℝ)*V := by exact_mod_cast hG.1
  refine ⟨div_pos (sqrt_pos.mpr hy) hv', div_pos (by exact_mod_cast hk) hm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [offset, center, div_lt_div_iff₀ hm hv']
    linarith only [hG']
  · rw [center, sub_pos, ← mul_div_assoc, lt_div_iff₀ hv']
    linarith only [hA']
  · rw [center, sub_pos, ← mul_div_assoc, div_lt_iff₀ hv']
    linarith only [hB']
  · have hx : (a₁:ℝ)*T-2*b₁*U+(c₁:ℝ)*V=0 := by exact_mod_cast h₁
    rw [center]
    field_simp
    linarith only [hx]
  · have hx : (a₂:ℝ)*T-2*b₂*U+(c₂:ℝ)*V=0 := by exact_mod_cast h₂
    rw [center]
    field_simp
    linarith only [hx]

theorem angle_formulas :
    α = arctan ((a₁:ℝ)*radius/((a₁:ℝ)*center-b₁)) ∧
    β = arctan ((a₂:ℝ)*radius/((b₂:ℝ)-a₂*center)) ∧
    γ = arctan (radius/(center-offset)) := by
  obtain ⟨_,hv,_,_,_,_,_,_,_,_,_,_,_,_,hG⟩ := finite_data
  have hv' : (V:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast hG.2.1.ne'
  have h₁ : (a₁:ℝ)*center-b₁ = (denA:ℝ)/V := by
    simp only [center,denA,Int.cast_mul,Int.cast_sub]
    rw [sub_div, mul_div_cancel_right₀ _ hv', mul_div_assoc]
  have h₂ : (b₂:ℝ)-a₂*center = (denB:ℝ)/V := by
    simp only [center,denB,Int.cast_mul,Int.cast_sub]
    rw [sub_div, mul_div_cancel_right₀ _ hv', mul_div_assoc]
  have h₃ : center-offset = (denG:ℝ)/((M:ℝ)*V) := by
    simp only [center,offset,denG,Int.cast_mul,Int.cast_sub]
    field_simp
    ring
  rw [h₁,h₂,h₃]
  refine ⟨congrArg arctan ?_,congrArg arctan ?_,congrArg arctan ?_⟩
  · rw [argument, radius, ← mul_div_assoc, div_div_div_cancel_right₀ hv']
  · rw [argument, radius, ← mul_div_assoc, div_div_div_cancel_right₀ hv']
  · rw [argument, radius, div_div_eq_mul_div, mul_comm (M:ℝ) (V:ℝ), ← mul_assoc,
      div_mul_cancel₀ _ hv', mul_comm (M:ℝ)]

theorem angle_bounds :
    (622936442449097988573/10^22 < α ∧ α < 622936442449097988576/10^22) ∧
    (223812577/10^22 < β ∧ β < 223812578/10^22) ∧
    (448013889386372336237/10^22 < γ ∧ γ < 448013889386372336238/10^22) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hA,hB,hG⟩ := finite_data
  refine ⟨?_,?_,?_⟩
  · apply atan_interval _ (argument_bounds (by decide) hA) <;> norm_num [upper, lower]
  · apply atan_interval _ (argument_bounds (by decide) hB) <;> norm_num [upper, lower]
  · apply atan_interval _ (argument_bounds (by decide) hG) <;> norm_num [upper, lower]

/-- The positive-width numerator and denominator are strictly positive.
The ratio enclosure uses the actual (principal) arctangents. -/
theorem finite_angle :
    0 < 2*γ-α ∧ 0 < π-β-α ∧
    8868620276721631/10^18 < ratio ∧ ratio < 8868620276721632/10^18 ∧ ratio < s := by
  obtain ⟨⟨al,ah⟩,⟨bl,bh⟩,⟨gl,gh⟩⟩ := angle_bounds
  have h : 0 < π-β-α := by linarith only [Real.pi_gt_d20,ah,bh]
  have hlo : 8868620276721631/10^18 < ratio := by
    rw [ratio, lt_div_iff₀ h]
    linarith only [Real.pi_lt_d20,ah,bl,gl]
  have hhi : ratio < 8868620276721632/10^18 := by
    rw [ratio, div_lt_iff₀ h]
    linarith only [Real.pi_gt_d20,al,bh,gh]
  exact ⟨by linarith only [ah,gl],h,hlo,hhi,hhi.trans (by norm_num [s])⟩

/-- The three principal Gaussian angles obey all the strict inequalities
required before taking a finite linear combination. -/
theorem finite_conditions :
    let A := -(π/2)+α
    let B := π/2-β
    let E := -(π/2)+γ
    A < B ∧ 0 < π/2+2*E-A ∧ π/2+2*E-A < s*(B-A) ∧ 2*E-B < π/2 := by
  obtain ⟨hp,hd,_,_,h⟩ := finite_angle
  obtain ⟨_,hb,hg⟩ := angle_bounds
  rw [ratio, div_lt_iff₀ hd] at h
  dsimp only
  exact ⟨by linarith only [hd],by linarith only [hp],by linarith only [h],
    by linarith only [hb.2,hg.2,Real.pi_gt_d20]⟩

end Fixed

end
end QubitCapacity.Angular
