import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The real majorant in "A sharp analytic bound for shifted Wilson traces
and a test for residual entropy". This file formalizes the real derivative,
the inverse-aspect improvement, the resulting cusp bound and a final
scalar implication. It does not formalize the complex maximum principle,
Poisson estimates, thermodynamic limits, or the Wilson realization.
-/

namespace ShearCusp
open Real

noncomputable def slit (a r : ℝ) :=
  r - √(r^2-a^2) + a * arctan (√(r^2-a^2) / a)

theorem slit_derivative (a r : ℝ) (ha : 0 < a) (hr : a < r) :
    HasDerivAt (slit a) (1 - √(r^2-a^2)/r) r := by
  have hrp : 0 < r := ha.trans hr
  have hb : 0 < r^2 - a^2 := by nlinarith
  have hw : 0 < √(r^2-a^2) := sqrt_pos.2 hb
  have hs := Real.sq_sqrt hb.le
  have hw' : HasDerivAt (fun t : ℝ => √(t^2-a^2)) (r/√(r^2-a^2)) r := by
    have hd := (((hasDerivAt_id' r).pow 2).sub_const (a^2)).sqrt hb.ne'
    convert hd using 1
    ring
  have h := ((hasDerivAt_id' r).sub hw').add (((hw'.div_const a).arctan).const_mul a)
  have he : 1 + (√(r^2-a^2)/a)^2 = r^2/a^2 := by
    rw [div_pow, hs]
    field_simp
  convert h using 1
  rw [he]
  field_simp
  linear_combination -(r^2 * √(r^2-a^2) * a) * hs

noncomputable def raised (a r : ℝ) := slit a r + a^2/(2*r)

theorem raised_derivative (a r : ℝ) (ha : 0 < a) (hr : a < r) :
    HasDerivAt (raised a) ((r-√(r^2-a^2))^2/(2*r^2)) r := by
  have hrp := ha.trans hr
  have hb : 0 < r^2-a^2 := by nlinarith
  have hs := Real.sq_sqrt hb.le
  have hd := (slit_derivative a r ha hr).add
    ((hasDerivAt_const r (a^2)).div ((hasDerivAt_id' r).const_mul 2)
      (show 2*r ≠ 0 by positivity))
  convert hd using 1
  field_simp
  linear_combination (4*r^3) * hs

theorem raised_increasing (a : ℝ) (ha : 0 < a) :
    MonotoneOn (raised a) (Set.Ioi a) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi a)
    (f' := fun r => (r-√(r^2-a^2))^2/(2*r^2))
  · exact fun r hr => (raised_derivative a r ha hr).continuousAt.continuousWithinAt
  · exact fun r hr => (raised_derivative a r ha (interior_subset hr)).hasDerivWithinAt
  · intro r _
    positivity

theorem raised_coarse (a r : ℝ) (ha : 0 < a) (hr : a < r) :
    raised a r ≤ a*(π/2) + (3*a^2/2)/r := by
  have hrp := ha.trans hr
  have hb : 0 < r^2-a^2 := by nlinarith
  have hs := Real.sq_sqrt hb.le
  have hw := Real.sqrt_nonneg (r^2-a^2)
  have h1 : √(r^2-a^2) ≤ r := by nlinarith [sq_nonneg a]
  have h2 : r-√(r^2-a^2) ≤ a^2/r := by
    rw [le_div_iff₀ hrp]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left
    (Real.arctan_lt_pi_div_two (√(r^2-a^2)/a)).le ha.le
  unfold raised slit
  rw [show (3*a^2/2)/r = a^2/r + a^2/(2*r) by ring]
  linarith

theorem slit_upper (a r : ℝ) (ha : 0 < a) (hr : a < r) :
    slit a r ≤ a*(π/2) - a^2/(2*r) := by
  rw [le_sub_iff_add_le]
  change raised a r ≤ _
  by_contra! h
  let d := raised a r - a*(π/2)
  have hd : 0 < d := sub_pos.mpr h
  let t := max r ((3*a^2/2)/d+1)
  have hrt : r ≤ t := le_max_left _ _
  have ht := hr.trans_le hrt
  have h1 := raised_increasing a ha hr ht hrt
  have h2 := raised_coarse a t ha ht
  have h3 : (3*a^2/2)/t < d := by
    rw [div_lt_iff₀ (ha.trans ht), mul_comm d t]
    apply (div_lt_iff₀ hd).mp
    exact lt_of_lt_of_le (by linarith : (3*a^2/2)/d < (3*a^2/2)/d+1)
      (le_max_right _ _)
  unfold d at h3
  linarith

theorem aspect_loss (r : ℝ) (hr : 2 / π < r) :
    slit (2/π) r ≤ 1 - 2/(π^2*r) := by
  have hp : 0 < π := Real.pi_pos
  have hrp : 0 < r := lt_trans (by positivity) hr
  convert slit_upper (2/π) r (by positivity) hr using 1
  field_simp
  ring

/-- The finite rational transformation from an inverse-aspect loss
to a downward cusp. Here κ=2/π² for the analytic application. -/
theorem cusp (y κ : ℝ) (hy : -1 ≤ y) (hκ : κ ≤ 1) :
    2*(1+y)/(2+y) * (1-κ*|y|/(2+y)) ≤ 1+y/2-κ*|y|/2 := by
  have hp : 0 < 2+y := by linarith
  have he : 0 ≤ 2+y-κ*|y| := by
    have h1 : |y| ≤ 2+y := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg y]
  field_simp
  rw [div_le_div_iff₀ (mul_pos hp hp) (by norm_num : (0:ℝ)<2)]
  nlinarith only [mul_nonneg (sq_nonneg y) he]

/-- The logarithmically divergent obstruction when the excess vanishes. -/
theorem no_positive_density (b C : ℝ) (h : 0 ≤ b)
    (hbad : ∀ v : ℝ, 1 < v → 2*b*v ≤ C) : b=0 := by
  by_contra! hb
  have hb' : 0 < 2*b := mul_pos (by norm_num) (lt_of_le_of_ne h (Ne.symm hb))
  let v := max 2 (C/(2*b)+1)
  have hv : 1 < v := lt_of_lt_of_le (by norm_num : (1:ℝ)<2) (le_max_left _ _)
  have hv' : C/(2*b)<v := lt_of_lt_of_le
    (by linarith : C/(2*b)<C/(2*b)+1) (le_max_right _ _)
  have hu := (div_lt_iff₀ hb').mp hv'
  linarith [hbad v hv]

#print axioms slit_derivative
#print axioms raised_derivative
#print axioms raised_increasing
#print axioms raised_coarse
#print axioms slit_upper
#print axioms aspect_loss
#print axioms cusp
#print axioms no_positive_density

end ShearCusp
