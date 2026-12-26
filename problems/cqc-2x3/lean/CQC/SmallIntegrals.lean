import CQC.SmallPolynomial
import CQC.SmallRemainder

/-! Integration of the fixed-parameter estimate. The two slope
coefficients and the mixed coefficient depend only on the center. -/
noncomputable section
namespace CQC.Small
open CQC.MomentLift CQC.Hidden MeasureTheory Set
open Kernel

def m (x z : ℝ) := ∫ t : UnitParam, Kernel.slope (t.val^2) (z^2) x ∂law
def n (x z : ℝ) := ∫ t : UnitParam, slopeV (t.val^2) x z ∂law
def cross (x z : ℝ) := ∫ t : UnitParam, mixed (t.val^2) x z ∂law

variable {x z u v : ℝ}

theorem mean_value {b : ℝ} (hb : 0 ≤ b) (hd : b+u^2 < 1) :
    Mean (fun s => value s b u) (f (b+u^2)) := by
  have hi : ContinuousOn (fun s => value s b u) (Icc (0:ℝ) 1) :=
    continuousOn_const.div (by fun_prop) (fun _ hs => (den hs hb hd).ne')
  refine ⟨(Mean.mk hi).1,?_⟩
  have ha := Real.sq_sqrt (add_nonneg hb (sq_nonneg u))
  rw [unit_integral (fun a => value (a^2) b u)]
  have he := integral_H (ha.trans_lt hd)
  rw [ha] at he
  exact he

theorem mean_net (hd : u^2+v^2 < 1) :
    Mean (fun s => net s u v) (M (17/20) u v) := by
  have hv : 0+v^2 < 1 := by linarith only [hd,sq_nonneg u]
  apply ((mean_value (sq_nonneg v) (by rwa [add_comm] : v^2+u^2 < 1)).sub
    ((mean_value le_rfl hv).scale (17/20))).replace
  · intro s; rfl
  rw [add_comm (v^2) (u^2),zero_add,M]

theorem cont_slope {b : ℝ} (hb : 0 ≤ b) (hd : b+x^2 < 1) :
    ContinuousOn (fun s => Kernel.slope s b x) (Icc (0:ℝ) 1) := by
  have a : ContinuousOn (fun s => value s b x) (Icc (0:ℝ) 1) :=
    continuousOn_const.div (by fun_prop) (fun _ hs => (den hs hb hd).ne')
  exact ContinuousOn.mul (by fun_prop) (a.pow 2)

theorem mean_m (hd : x^2+z^2 < 1) :
    Mean (fun s => Kernel.slope s (z^2) x) (m x z) :=
  Mean.mk (cont_slope (sq_nonneg z) (by rwa [add_comm]))

theorem mean_n (hd : x^2+z^2 < 1) :
    Mean (fun s => slopeV s x z) (n x z) :=
  Mean.mk ((cont_slope (sq_nonneg x) hd).sub
    (continuousOn_const.mul (cont_slope le_rfl (by linarith only [hd,sq_nonneg x] : 0+z^2 < 1))))

theorem mean_cross (hd : x^2+z^2 < 1) :
    Mean (fun s => mixed s x z) (cross x z) :=
  Mean.mk (ContinuousOn.div (by fun_prop) (by fun_prop)
    (fun _ hs => (pow_pos (den hs (sq_nonneg x) hd) 3).ne'))

theorem integrated (hx : 0 ≤ x) (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : x^2+z^2 < 1) (he : u^2+v^2 < 1) :
    M (17/20) x z + m x z*(u-x) + n x z*(v-z) +
      P u*(u-x)^2 + 1/20*(v-z)^2 + cross x z*min 0 ((u-x)*(v-z)) ≤
    M (17/20) u v := by
  have ha := (((((mean_net hd).add ((mean_m hd).times (u-x))).add
    ((mean_n hd).times (v-z))).add ((layer_average u 10).times ((u-x)^2))).add
    ((mean_one.scale (3/20)).times ((v-z)^2))).add
    ((mean_cross hd).times (min 0 ((u-x)*(v-z))))
  rw [show (1/20:ℝ)=3/20*(1/3) by norm_num]
  apply ha.mono (mean_net he)
  intro s hs
  have hl := layer_lower hs (by linarith only [he,sq_nonneg v] : u^2 < 1) 10
  have hl' : layer u s 10 ≤ s*value s 0 u := by
    simpa only [value,zero_add,← mul_div_assoc,mul_one] using hl
  exact le_trans (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hl' (sq_nonneg _))) le_rfl) le_rfl)
    (difference hs hx hz hu hv hd he)

end CQC.Small
