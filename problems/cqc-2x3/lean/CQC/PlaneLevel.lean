import CQC.PlaneInverse
import CQC.PlaneSector

/-! For a prescribed first slope, the second coordinate is uniquely
determined by the first. Between two ordered solutions we stay on this
level curve in the open disk. The slope order need not hold throughout. -/
noncomputable section
namespace CQC.Cover.Plane
open Set CQC.Hidden CQC.MomentLift

def demand (p x : ℝ) := (p + A x) / x

def height (p x : ℝ) := Real.sqrt (radiusOf (demand p x) - x^2)

theorem demand_at {x : ℝ} (hx : 0 < x) (z : ℝ) :
    demand (grad x z) x = f (x^2+z^2) := by
  rw [demand,grad,sub_add_cancel,mul_div_cancel_left₀ _ hx.ne']

theorem height_at {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (hd : x^2+z^2 < 1) :
    height (grad x z) x = z := by
  rw [height, demand_at hx,recover_radius (by positivity) hd,add_sub_cancel_left,Real.sqrt_sq hz.le]

theorem secant_value {x z : ℝ} (hx : 0 < x) (hz : x < z) (ht : z^2 < 1) :
    ∃ c ∈ Ioo x z, A z - A x = (z-x)*(1/(1-c^2)) := by
  have ht' (t : ℝ) (he : t ∈ Icc x z) : t^2 < 1 := by
    nlinarith only [hx,he.1,he.2,ht]
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope A (fun t => 1/(1-t^2)) hz
    (fun t h => (signed_deriv (ht' t h)).continuousAt.continuousWithinAt)
    (fun t h => signed_deriv (ht' t (Ioo_subset_Icc_self h)))
  exact ⟨c,hc,by rw [he,mul_div_cancel₀ _ (sub_pos.mpr hz).ne']⟩

theorem ordered_excess {x z : ℝ} (hs : Sector x z) :
    1/(1-x^2) < demand (grad x z) x := by
  have hx := hs.lo
  have hz := hs.lt
  have hd := hs.disk
  obtain ⟨c,hc,he⟩ := secant_value hx hz (by linarith only [hd,sq_nonneg x])
  have h1 : 1/(1-x^2) ≤ 1/(1-c^2) := by
    apply one_div_le_one_div_of_le
    · nlinarith [hc.1,hc.2,sq_nonneg x]
    nlinarith [hc.1]
  have ho := hs.order
  rw [grad,grad,add_comm (z^2)] at ho
  rw [demand_at hx]
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hz).le
  linarith only [he,ho,mul_le_mul_of_nonneg_left h1 (sub_pos.mpr hz).le]

theorem demand_mono {t u p : ℝ} (ht : 0 < t) (htu : t ≤ u) (hu : u^2 < 1)
    (hp : 1/(1-u^2) < demand p u) : demand p u ≤ demand p t := by
  rcases htu.eq_or_lt with rfl|h
  · exact le_rfl
  obtain ⟨c,hc,he⟩ := secant_value ht h hu
  have h1 : 1/(1-c^2) ≤ 1/(1-u^2) :=
    one_div_le_one_div_of_le (sub_pos.mpr hu) (by nlinarith [hc.1,hc.2])
  have h2 : u*demand p u = p + A u := mul_div_cancel₀ _ (ht.trans h).ne'
  change demand p u ≤ (p + A t) / t
  rw [le_div_iff₀ ht]
  linarith only [he,h2,mul_le_mul_of_nonneg_left (h1.trans hp.le) (sub_pos.mpr h).le]

theorem same_height {x z u v t : ℝ} (hl : Sector x z) (hr : Sector u v)
    (he : grad x z = grad u v) (ht : t ∈ Icc x u) :
    0 < t ∧ t < height (grad x z) t ∧ t^2+height (grad x z) t ^ 2 < 1 ∧
    grad t (height (grad x z) t) = grad x z := by
  have hx := hl.lo
  have hu := hr.lo
  have hv := hr.lt
  have htp := hx.trans_le ht.1
  have hu1 : u^2 < 1 := by linarith only [hr.disk,sq_nonneg v]
  have htu : t^2 ≤ u^2 := by nlinarith only [htp,ht.2]
  have ht1 : t^2 < 1 := htu.trans_lt hu1
  have d := ordered_excess hr
  have lo := demand_mono htp ht.2 hu1 d
  have dt := lt_of_le_of_lt (one_div_le_one_div_of_le (sub_pos.mpr hu1)
    (sub_le_sub_left htu 1)) (d.trans_le lo)
  have hi := demand_mono hx ht.1 ht1 dt
  rw [← he,demand_at hx] at hi
  rw [demand_at hu,← he] at lo
  have hp : 0 < u^2+v^2 := by positivity
  have ord : u^2+v^2 ≤ x^2+z^2 := by
    apply le_of_not_gt
    intro hh
    exact (not_le.mpr (f_strict (by positivity) hh hr.disk)) (lo.trans hi)
  obtain ⟨a,b,c⟩ := inverse_sample hp hl.disk ord lo hi
  have b1 : t^2 < radiusOf (demand (grad x z) t) - t^2 := by
    nlinarith only [htu,a,hu,hv]
  have r : height (grad x z) t ^ 2 = radiusOf (demand (grad x z) t) - t^2 :=
    Real.sq_sqrt ((sq_nonneg t).trans b1.le)
  have e : t^2+height (grad x z) t ^ 2 = radiusOf (demand (grad x z) t) := by
    linarith only [r]
  have hp' : 0 ≤ height (grad x z) t := Real.sqrt_nonneg _
  refine ⟨htp,by nlinarith only [hp',htp,r,b1],by rw [e]; exact b.trans_lt hl.disk,?_⟩
  rw [grad,e,c,demand,mul_div_cancel₀ _ htp.ne',add_sub_cancel_right]

end CQC.Cover.Plane
