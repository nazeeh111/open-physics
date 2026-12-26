import CQC.CoverKernel

/-! A single-crossing comparison of integral means. It transports a lower
curvature bound from a corner to every larger squared radius. -/

noncomputable section
namespace CQC.Cover.Support
open Set Filter Topology MeasureTheory

def density (s p : ℝ) := 1/(1-s*p^2)
def centered (s d p : ℝ) := (p^2-d)/(1-s*p^2)

theorem lower_den {s p : ℝ} (hs : 0 < s) (h1 : s < 1) (hp : p ∈ Icc (0:ℝ) 1) :
    0 < 1-s*p^2 := by
  have h := mul_le_of_le_one_right hs.le (Plane.square_mem hp).2
  linarith only [h,h1]

theorem density_int {s : ℝ} (hs : 0 < s) (h1 : s < 1) :
    IntervalIntegrable (density s) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  unfold density
  exact continuousOn_const.div (by fun_prop) (fun _ hp => (lower_den hs h1 hp).ne')

theorem density_value {s : ℝ} (hs : 0 < s) (h1 : s < 1) :
    (∫ p in (0:ℝ)..1, density s p) = H s := by
  obtain ⟨h,g⟩ := root_range hs h1
  have e : density s = fun t => Log.integrand (Real.sqrt s) t / Real.sqrt s := by
    funext t
    simp only [density,Log.integrand,Real.sq_sqrt hs.le]
    rw [div_right_comm,div_self h.ne']
  rw [e,intervalIntegral.integral_div,Log.integral_atanh h.le g]
  rfl

theorem centered_int {s : ℝ} (hs : 0 < s) (h1 : s < 1) (d : ℝ) :
    IntervalIntegrable (centered s d) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  unfold centered
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ hp => (lower_den hs h1 hp).ne')

theorem centered_value {s : ℝ} (hs : 0 < s) (h1 : s < 1) (d : ℝ) :
    (∫ p in (0:ℝ)..1, centered s d p) = (depth s - d)*H s := by
  calc
    _ = ∫ p in (0:ℝ)..1, ((1/s-d)*density s p - 1/s) := by
      apply intervalIntegral.integral_congr
      intro p hp
      rw [uIcc_of_le zero_le_one] at hp
      have hn := lower_den hs h1 hp
      unfold centered density
      field_simp
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub ((density_int hs h1).const_mul _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul,density_value hs h1,
        intervalIntegral.integral_const]
      simp only [sub_zero, one_smul]
      have h := depth_id hs h1
      field_simp
      linarith only [h]

theorem depth_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    depth s ≤ depth t := by
  have ht0 := hs.trans_le hst
  have hs1 := hst.trans_lt ht
  let d := depth s
  have b : 0 < 1-t*d := by
    have h : d < 1 := (depth_range hs hs1).2
    exact sub_pos.mpr ((mul_lt_of_lt_one_right ht0 h).trans ht)
  have h := intervalIntegral.integral_mono_on zero_le_one
    ((centered_int hs hs1 d).const_mul (1-s*d))
    ((centered_int ht0 ht d).const_mul (1-t*d)) (by
      intro p hp
      have hds := lower_den hs hs1 hp
      have hdt := lower_den ht0 ht hp
      dsimp [centered]
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hds hdt]
      linarith only [mul_nonneg (sub_nonneg.mpr hst) (sq_nonneg (p^2-d))])
  simp only [intervalIntegral.integral_const_mul,centered_value hs hs1,centered_value ht0 ht,
    show depth s - d = 0 from sub_self _, zero_mul,mul_zero] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right h b)
    (H_pos ht0 ht))

end CQC.Cover.Support
