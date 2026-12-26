import CQC.CoverSurface

/-! On the unit circle away from the axes, motion inward decreases the
tilted entropy. The argument never differentiates at radius one. -/

noncomputable section
namespace CQC.Cover.Support
open Set Filter Topology MeasureTheory

open CQC.MomentLift

theorem A_inc {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y < 1) : A x ≤ A y := by
  have g : StrictMonoOn A (Icc 0 y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro v hv
      exact (hasDeriv_A hv.1 (hv.2.trans_lt hy)).continuousAt.continuousWithinAt
    · intro v hv
      have ht : v ∈ Icc (0:ℝ) y := interior_subset hv
      have hh := ht.2.trans_lt hy
      rw [(hasDeriv_A ht.1 hh).deriv]
      exact div_pos zero_lt_one (by nlinarith [ht.1])
  exact g.monotoneOn ⟨hx,h⟩ ⟨hx.trans h,le_rfl⟩ h

theorem A_large (c : ℝ) : ∃ t, 0 < t ∧ t < 1 ∧ c < A t := by
  let e := Real.exp (-(2*(|c|+1)))
  have h : 0 < e := Real.exp_pos _
  have h' : e < 1 := Real.exp_lt_one_iff.mpr (by linarith [abs_nonneg c])
  refine ⟨1-e,by linarith,by linarith,?_⟩
  have h1 := Real.log_nonneg (by linarith : (1:ℝ) ≤ 1+(1-e))
  have h2 : Real.log e = -(2*(|c|+1)) := Real.log_exp _
  rw [A,sub_sub_cancel]
  linarith only [le_abs_self c,h1,h2]

def ray (p q a b t : ℝ) := g t - g (a*t) - g (b*t) - p*(a*t) - q*(b*t)
def raySlope (p q a b t : ℝ) := A t - A (a*t)*a - A (b*t)*b - p*a - q*b

theorem continuous_ray (p q a b : ℝ) : Continuous (ray p q a b) := by
  unfold ray
  have hg := continuous_g
  fun_prop (disch := first | assumption | exact continuous_g)

theorem ray_deriv {a b t : ℝ} (ha : a^2 ≤ 1) (hb : b^2 ≤ 1) (p q : ℝ)
    (ht : 0 < t) (h1 : t < 1) : HasDerivAt (ray p q a b) (raySlope p q a b t) t := by
  have e : t^2 < 1 := by nlinarith
  have h (z : ℝ) (hz : z^2 ≤ 1) : (z*t)^2 < 1 := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg t) hz).trans_lt e
  have hc (z : ℝ) : HasDerivAt (fun u => z*u) z t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul z
  exact ((((Hidden.deriv_g e).sub ((Hidden.deriv_g (h a ha)).comp t (hc a))).sub
    ((Hidden.deriv_g (h b hb)).comp t (hc b))).sub ((hc a).const_mul p)).sub
    ((hc b).const_mul q)

theorem surface_ray {a b : ℝ} (he : a^2+b^2 = 1) (p q t : ℝ) :
    surface (a*t) (b*t)-p*(a*t)-q*(b*t) = ray p q a b t := by
  have h : (a*t)^2+(b*t)^2 = t^2 := by
    rw [mul_pow,mul_pow,← add_mul,he,one_mul]
  rw [surface,h,Real.sqrt_sq_eq_abs,g_abs]
  rfl

theorem Low.inside {p q a b : ℝ} (h : Low p q a b)
    (ha : 0 < a) (hb : 0 < b) : a^2+b^2 < 1 := by
  rcases h.1.lt_or_eq with hl|he
  · exact hl
  have ha1 : a < 1 := by nlinarith
  have hb1 : b < 1 := by nlinarith
  obtain ⟨t,ht,ht',hg⟩ := A_large (A a*a+A b*b+p*a+q*b)
  obtain ⟨u,hu,hr⟩ := exists_hasDerivAt_eq_slope _ _ ht'
    (continuous_ray p q a b).continuousOn
    (fun _ h => ray_deriv (by nlinarith [sq_nonneg b] : a^2 ≤ 1)
      (by nlinarith [sq_nonneg a] : b^2 ≤ 1) p q (ht.trans h.1) h.2)
  have up := ht.trans hu.1
  have ul : u < 1 := hu.2
  have h2 := A_inc (mul_pos ha up).le (mul_le_of_le_one_right ha.le ul.le) ha1
  have h3 := A_inc (mul_pos hb up).le (mul_le_of_le_one_right hb.le ul.le) hb1
  have h4 : 0 < raySlope p q a b u := by
    unfold raySlope
    linarith only [hg,A_inc ht.le hu.1.le ul,mul_le_mul_of_nonneg_right h2 ha.le,
      mul_le_mul_of_nonneg_right h3 hb.le]
  rw [hr] at h4
  have m := h.2 (a*t) (b*t) (by
    rw [mul_pow,mul_pow,← add_mul,he,one_mul];nlinarith)
  rw [surface_ray he] at m
  have f : surface a b-p*a-q*b = ray p q a b 1 := by simpa using surface_ray he p q 1
  rw [f] at m
  have hk := (lt_div_iff₀ (sub_pos.mpr ht')).mp h4
  linarith only [hk,m]

end CQC.Cover.Support
