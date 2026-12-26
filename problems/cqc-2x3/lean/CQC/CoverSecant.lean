import CQC.CoverDepth

/-! From a positive integral in the finite cover to ordered partial derivatives.
The converse curvature implication uses the radial bound for the earlier paper. -/

noncomputable section
namespace CQC.Cover.Support
open Set Filter Topology MeasureTheory

open CQC.Cover.Log CQC.Cover.Plane

theorem slope_gap {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (hd : x^2+z^2 < 1) :
    slope (x^2+z^2) z - slope (x^2+z^2) x =
      ((z-x)*(x*z))*signIntegral (x^2) (z^2) (x^2+z^2+x*z) := by
  have ax : x < 1 := by nlinarith [sq_nonneg z]
  have az : z < 1 := by nlinarith [sq_nonneg x]
  have hs : 0 < x^2+z^2 := by positivity
  have h1 := (density_int hs hd).const_mul (z-x)
  have h2 := (integrand_int hz.le az).sub (integrand_int hx.le ax)
  have i : (∫ p in (0:ℝ)..1, (z-x)*density (x^2+z^2) p -
      (integrand z p - integrand x p)) =
      ∫ p in (0:ℝ)..1, ((z-x)*(x*z))*kernel (x^2) (z^2) (x^2+z^2+x*z) (p^2) := by
    apply intervalIntegral.integral_congr
    intro p hp
    rw [uIcc_of_le zero_le_one] at hp
    have dx := den_pos hx.le ax hp
    have dz := den_pos hz.le az hp
    have ds := lower_den hs hd hp
    have e := kernel_identity x z (p^2) ds.ne' dx.ne' dz.ne'
    have c : z/(1-z^2*p^2) - x/(1-x^2*p^2) =
        (z-x)*((1+x*z*p^2)/((1-x^2*p^2)*(1-z^2*p^2))) := by
      field_simp
      ring
    dsimp only [density,integrand]
    rw [mul_assoc,← e,c,mul_sub (z-x)]
  rw [intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_sub (integrand_int hz.le az) (integrand_int hx.le ax),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,density_value hs hd,
    integral_atanh hz.le az,integral_atanh hx.le ax] at i
  unfold slope signIntegral
  rw [← i]
  change _ = (z-x)*H (x^2+z^2) - (A z - A x)
  ring

theorem slope_strict {x z : ℝ} (hx : 0 < x) (hz : x < z) (hd : x^2+z^2 < 1)
    (hp : Geometry.positive x z) : slope (x^2+z^2) x < slope (x^2+z^2) z := by
  rw [← sub_pos,slope_gap hx (hx.trans hz) hd]
  exact mul_pos (mul_pos (sub_pos.mpr hz) (mul_pos hx (hx.trans hz))) hp

theorem depth_of_order {x z : ℝ} (hx : 0 < x) (hz : x < z) (hd : x^2+z^2 < 1)
    (hp : slope (x^2+z^2) x ≤ slope (x^2+z^2) z) : 1/2 < depth (x^2+z^2) := by
  let s := x^2+z^2
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨h,g⟩ := root_range hs hd
  have he : (A z - A x)/(z-x) ≤ A (Real.sqrt s)/Real.sqrt s := by
    rw [div_le_iff₀ (sub_pos.mpr hz)]
    change _ ≤ H (x^2+z^2) * (z-x)
    unfold slope at hp
    linarith only [hp]
  have ht : Real.sqrt s ^ 2 = z^2+0^2+x^2 := by rw [Real.sq_sqrt hs.le];unfold s;ring
  have hc := entropy_curvature hx hz h g ht he
  have h' : 2*k (Real.sqrt s) > Real.sqrt s ^ 2 := by
    have hz0 := hx.trans hz
    have cz : 0 < (Real.sqrt s)^2 * x^2 * z^2 := by positivity
    apply sub_pos.mp
    refine pos_of_mul_pos_left ?_ cz.le
    rw [ht] at hc ⊢
    linarith only [hc]
  change _ < depth s
  rw [← Real.sq_sqrt hs.le,depth_sq h.le, lt_div_iff₀ (sq_pos_of_pos h)]
  linarith only [h']

end CQC.Cover.Support
