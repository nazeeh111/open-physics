import CQC.PlaneStationary
import CQC.PlaneRim

/-! Global support on the closed disk, including equal biases and
signed conditional coordinates. -/
noncomputable section
namespace CQC.Cover.Plane
open Set Filter Topology CQC.MomentLift CQC.Hidden

def tangent (x z u v : ℝ) := phi x z + grad x z * (u-x) + grad z x * (v-z)

theorem support_sector {x z u v : ℝ} (hs : Sector x z) (hd : u^2+v^2 ≤ 1) :
    tangent x z u v ≤ phi u v := by
  obtain ⟨a,b,hab,hmin⟩ := cost_exists (grad x z) (grad z x)
  have hp := grad_pos hs.lo (hs.lo.trans hs.lt) hs.disk
  obtain ⟨hh,h1,h2⟩ := interior_minimum hp hs.order hab hmin
  obtain ⟨rfl,rfl⟩ := unique_stationary hs hh h1.symm h2.symm
  have h := hmin u v hd
  unfold cost at h
  unfold tangent
  linarith only [h]

theorem tangent_cont {x z : ℝ} (hx : 0 < x) (hd : x^2+z^2 < 1) (u v : ℝ) :
    ContinuousAt (fun t => tangent x t u v) z := by
  have h1 : z^2 < 1 := by linarith only [hd,sq_nonneg x]
  have ha : ContinuousAt A z := (signed_deriv h1).continuousAt
  have hf : ContinuousAt (fun t => f (x^2+t^2)) z :=
    (cont_f (by positivity) hd).comp (f := fun t => x^2+t^2) (by fun_prop)
  have he := energy_all
  have hg := g_all
  simp only [tangent,phi,grad,add_comm (_^2) (x^2)]
  fun_prop

theorem support_sorted {x z u v : ℝ} (hx : 0 < x) (hz : x ≤ z) (he : x^2+z^2 < 1)
    (hs : Geometry.positive x z) (hd : u^2+v^2 ≤ 1) :
    tangent x z u v ≤ phi u v := by
  have hc := tangent_cont hx he u v
  have hm : ∀ᶠ t in 𝓝[>] z, x^2+t^2 < 1 := by
    have h : Continuous (fun t : ℝ => x^2+t^2) := by fun_prop
    exact (h.continuousWithinAt (x := z) (s := Ioi z)).eventually (Iio_mem_nhds he)
  refine le_of_tendsto (hc.continuousWithinAt :
    ContinuousWithinAt (fun t => tangent x t u v) (Ioi z) z) ?_
  filter_upwards [hm,eventually_mem_nhdsWithin] with t ht hzt
  exact support_sector (sector_of_test hx (hz.trans_lt hzt) ht
    (supporting_region hx.le (hx.le.trans hz) le_rfl (le_of_lt hzt) ht hs)) hd

theorem positive_swap {x z : ℝ} (hs : Geometry.positive x z) : Geometry.positive z x := by
  have e : signIntegral (z^2) (x^2) (z^2+x^2+z*x) =
      signIntegral (x^2) (z^2) (x^2+z^2+x*z) := by
    unfold signIntegral
    apply intervalIntegral.integral_congr
    intro p _
    unfold kernel denom
    rw [add_comm (z^2),mul_comm z x]
    ring
  rw [Geometry.positive,e]
  exact hs

theorem support {x z u v : ℝ} (hx : 0 < x) (hz : 0 < z) (he : x^2+z^2 < 1)
    (hs : Geometry.positive x z) (hd : u^2+v^2 ≤ 1) :
    tangent x z u v ≤ phi u v := by
  rcases le_total x z with h|h
  · exact support_sorted hx h he hs hd
  have hv := support_sorted (u := v) (v := u) hz h (by rwa [add_comm])
    (positive_swap hs) (by rwa [add_comm])
  unfold tangent phi at hv ⊢
  rw [add_comm (z^2),add_comm (v^2)] at hv
  linarith only [hv]

end CQC.Cover.Plane
