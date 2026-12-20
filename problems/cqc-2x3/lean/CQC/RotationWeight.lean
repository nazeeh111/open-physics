import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
Hyperbolic estimates for the normalized Fourier transforms of the three
weights. The integral evaluation is external to these lemmas.
-/
noncomputable section
namespace CQC.Rotation
open Real Set
set_option maxHeartbeats 500000

private theorem from_zero {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (h0 : f 0 = 0) (hg : ∀ t, 0 ≤ t → 0 ≤ g t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).hasDerivWithinAt) (fun t ht => hg t (interior_subset ht))
  have h := hm (show (0:ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 from hx) hx
  rwa [h0] at h

theorem hyperbolic_first {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x*cosh x := by
  apply sub_nonneg.mp
  apply from_zero (f:=fun t => t*cosh t - sinh t)
    (g:=fun t => 1*cosh t + t*sinh t - cosh t) _ _ _ hx
  · intro t
    exact ((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)
  · simp
  · intro t ht
    change 0 ≤ 1*cosh t+t*sinh t-cosh t
    linarith [mul_nonneg ht (sinh_nonneg_iff.mpr ht)]

theorem hyperbolic_second {x : ℝ} (hx : 0 ≤ x) : 1+x^2/2 ≤ cosh x := by
  apply sub_nonneg.mp
  apply from_zero (f:=fun t => cosh t - (1+t^2/2))
    (g:=fun t => sinh t - t) _ _ _ hx
  · intro t
    convert (hasDerivAt_cosh t).sub
      ((((hasDerivAt_id' t).pow 2).div_const 2).const_add 1) using 1
    norm_num
  · simp
  · intro t ht
    exact sub_nonneg.mpr (self_le_sinh_iff.mpr ht)

theorem hyperbolic_third {x : ℝ} (hx : 0 ≤ x) : x+x^3/6 ≤ sinh x := by
  apply sub_nonneg.mp
  apply from_zero (f:=fun t => sinh t - (t+t^3/6))
    (g:=fun t => cosh t - (1+t^2/2)) _ _ _ hx
  · intro t
    convert (hasDerivAt_sinh t).sub
      ((hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 3).div_const 6)) using 1
    norm_num
    ring
  · simp
  · intro t ht
    exact sub_nonneg.mpr (hyperbolic_second ht)

theorem tangent_lower {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (x^3/3-x)*cosh x + sinh x := by
  apply from_zero (f:=fun t => (t^3/3-t)*cosh t + sinh t)
    (g:=fun t => (t^2-1)*cosh t+(t^3/3-t)*sinh t + cosh t) _ _ _ hx
  · intro t
    convert (((((hasDerivAt_id' t).pow 3).div_const 3).sub
      (hasDerivAt_id' t)).mul (hasDerivAt_cosh t)).add (hasDerivAt_sinh t) using 1
    norm_num
  · simp
  · intro t ht
    have hs := sinh_nonneg_iff.mpr ht
    have a := mul_le_mul_of_nonneg_left (hyperbolic_first ht) ht
    have b := mul_nonneg (pow_nonneg ht 3) hs
    linarith

theorem diagonal_shift {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ cosh x * sinh x ^ 2 + x*sinh x - 2*x^2*cosh x := by
  have hu : 0 ≤ x+x^3/6 := by positivity
  have h := mul_self_le_mul_self hu (hyperbolic_third hx)
  have b := mul_le_mul_of_nonneg_left h (cosh_pos x).le
  have c := mul_nonneg hx (tangent_lower hx)
  have d := mul_nonneg (sq_nonneg (x^3)) (cosh_pos x).le
  linarith

def slope (x : ℝ) : ℝ := (sinh x*cosh x-x)/(x*sinh x^2)

theorem slope_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt slope
      (-sinh x*(cosh x*sinh x^2+x*sinh x-2*x^2*cosh x)/(x*sinh x^2)^2) x := by
  have h := (sinh_pos_iff.mpr hx)
  have den : x*sinh x^2 ≠ 0 := by positivity
  unfold slope
  convert (((hasDerivAt_sinh x).mul (hasDerivAt_cosh x)).sub
    (hasDerivAt_id' x)).div ((hasDerivAt_id' x).mul ((hasDerivAt_sinh x).pow 2)) den using 1
  norm_num
  congr 1
  linear_combination x*sinh x^2 * (cosh_sq_sub_sinh_sq x)

theorem slope_order : AntitoneOn slope (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun _ h => (slope_deriv h).continuousAt.continuousWithinAt
  · exact fun _ h => (slope_deriv (interior_subset h)).differentiableAt.differentiableWithinAt
  · intro t h
    have ht : 0 < t := interior_subset h
    rw [(slope_deriv ht).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sinh_pos_iff.mpr ht).le) (diagonal_shift ht.le)) (sq_nonneg _)

def densityFT (x : ℝ) : ℝ := if x = 0 then 1 else x/sinh x

theorem density_even (x : ℝ) : densityFT (-x) = densityFT x := by
  simp [densityFT, sinh_neg]

theorem density_sech {x : ℝ} (hx : 0 ≤ x) :
    1 / cosh x ≤ densityFT x := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [densityFT]
  · rw [densityFT, if_neg h.ne', div_le_div_iff₀ (cosh_pos x) (sinh_pos_iff.mpr h)]
    simpa using hyperbolic_first hx

theorem higher_sech {x : ℝ} (hx : 0 < x) :
    1 / cosh x ≤ 3*(sinh x*cosh x-x)/(2*sinh x^3) := by
  have b : 0 ≤ 3*sinh x+sinh x^3-3*x*cosh x := by
    apply from_zero (f:=fun t => 3*sinh t+sinh t^3-3*t*cosh t)
      (g:=fun t => 3*cosh t+3*sinh t^2*cosh t - (3*cosh t+3*t*sinh t)) _ _ _ hx.le
    · intro t
      convert (((hasDerivAt_sinh t).const_mul 3).add ((hasDerivAt_sinh t).pow 3)).sub
        (((hasDerivAt_id' t).const_mul 3).mul (hasDerivAt_cosh t)) using 1
      norm_num
    · simp
    · intro t ht
      have hu := self_le_sinh_iff.mpr ht
      have hs := sinh_nonneg_iff.mpr ht
      have hm := le_mul_of_one_le_right hs (one_le_cosh t)
      have hn := mul_le_mul_of_nonneg_left (hu.trans hm) hs
      change 0 ≤ 3*cosh t+3*sinh t^2*cosh t - (3*cosh t+3*t*sinh t)
      linarith
  have hs := sinh_pos_iff.mpr hx
  rw [div_le_div_iff₀ (cosh_pos x) (by positivity : 0 < 2*sinh x^3)]
  linear_combination b - 3*sinh x * (cosh_sq_sub_sinh_sq x)

theorem density_shift_strict {x y : ℝ} (hy : 0 < y) (h : y < x) :
    densityFT x * densityFT y ≤ (densityFT (x+y)+densityFT (x-y))/2 := by
  have hx := hy.trans h
  have hs := sinh_pos_iff.mpr hx
  have ht := sinh_pos_iff.mpr hy
  have h₁ : 0 < x+y := by positivity
  have h₂ : 0 < x-y := sub_pos.mpr h
  have h₃ := sinh_pos_iff.mpr h₁
  have h₄ := sinh_pos_iff.mpr h₂
  have ha := slope_order (show y ∈ Ioi 0 from hy) (show x ∈ Ioi 0 from hx) h.le
  unfold slope at ha
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at ha
  simp only [densityFT,if_neg hx.ne',if_neg hy.ne',if_neg h₁.ne',if_neg h₂.ne']
  have he : ((x+y)/sinh (x+y)+(x-y)/sinh (x-y))/2 =
      ((x+y)*sinh (x-y)+(x-y)*sinh (x+y))/(2*sinh (x+y)*sinh (x-y)) := by
    field_simp
    ring_nf
    exact Or.inl trivial
  rw [he, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity), sinh_add, sinh_sub]
  linear_combination 2 * ha + 2*x*y*sinh x^2 * (cosh_sq_sub_sinh_sq y) -
    2*x*y*sinh y^2 * (cosh_sq_sub_sinh_sq x)

theorem density_shift_self {x : ℝ} (hx : 0 < x) :
    densityFT x * densityFT x ≤ (densityFT (x+x)+densityFT (x-x))/2 := by
  have hs := sinh_pos_iff.mpr hx
  have hc := cosh_pos x
  have hp : 0 < 2*x := by positivity
  have h0 : densityFT 0 = 1 := by simp [densityFT]
  rw [← two_mul, sub_self, h0]
  simp only [densityFT, if_neg hx.ne', if_neg hp.ne', sinh_two_mul]
  have he : (2*x/(2*sinh x*cosh x)+1)/2 = (x+sinh x*cosh x)/(2*sinh x*cosh x) := by
    field_simp
    ring
  rw [he, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_nonneg hs.le (diagonal_shift hx.le)]

theorem density_shift {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    densityFT x * densityFT y ≤ (densityFT (x+y)+densityFT (x-y))/2 := by
  have h0 : densityFT 0 = 1 := by simp [densityFT]
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [zero_add,zero_sub,density_even]
    rw [h0]
    linarith
  rcases hy.eq_or_lt with g|g
  · subst y
    rw [add_zero,sub_zero]
    rw [h0]
    linarith
  rcases lt_trichotomy y x with l|l|l
  · exact density_shift_strict g l
  · subst y
    exact density_shift_self h
  · rw [mul_comm, add_comm x y, ← density_even (x-y), neg_sub]
    exact density_shift_strict h l


def secondFT (x : ℝ) : ℝ :=
  if x = 0 then 1 else 3*(sinh x*cosh x-x)/(2*sinh x^3)

def tilted (x u r w : ℝ) : ℝ :=
  (1-r)*densityFT x + r*secondFT x +
    w*((densityFT (x+u)+densityFT (x-u))/2-densityFT x*densityFT u)

theorem tilted_lower {x u r w : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hr : 0 ≤ r) (ht : r ≤ 1) (hw : 0 ≤ w) :
    1 / cosh x ≤ tilted x u r w := by
  have a := mul_nonneg hw (sub_nonneg.mpr (density_shift hx hu))
  have b : 1 / cosh x ≤ secondFT x := by
    rcases hx.eq_or_lt with h|h
    · subst x
      simp [secondFT]
    · rw [secondFT, if_neg h.ne']
      exact higher_sech h
  have c := mul_le_mul_of_nonneg_left (density_sech hx) (sub_nonneg.mpr ht)
  have d := mul_le_mul_of_nonneg_left b hr
  unfold tilted
  linarith

theorem entry_bound {x u r w : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hr : 0 ≤ r) (ht : r ≤ 1) (hw : 0 ≤ w) :
    1+cosh x^2-2*cosh x*tilted x u r w ≤ sinh x^2 := by
  have a := (div_le_iff₀ (cosh_pos x)).mp (tilted_lower hx hu hr ht hw)
  linarith [cosh_sq_sub_sinh_sq x]

theorem parameter_range {d : ℝ} (ha : 0 ≤ d) (hb : d ≤ 1) :
    0 ≤ 4*d/(3+d) ∧ 4*d/(3+d) ≤ 1 := by
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    linarith

end CQC.Rotation
