import CQC.EdgeTangent
import CQC.VerticalCertified
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Two integral representations of the same normalized cost. Identify
the slopes from their supporting inequalities, using uniqueness at an
interior point. In particular no derivatives are taken through an
infinite series at the boundary. -/

noncomputable section
namespace CQC.Cover.Vertical.Rim
open Set Filter Topology

variable {s t : ℝ}

theorem same_cost (hs : 0 < s) (ht : 0 < t) (hd : s+t < 1) :
    Edge.coef s t = K s t := by
  apply mul_left_cancel₀ (mul_pos hs ht).ne'
  rw [Edge.factor hs ht.le hd,integrate_K hs.le ht.le hd]
  change _ - c*s*(CQC.Hidden.f t-1) = _
  ring

theorem base_eq (hs : 0 < s) (ht : 0 < t) (hd : s+t < 1) :
    Edge.base s t = s*K s t := by
  rw [← Edge.coef_eq hs,same_cost hs ht hd]

private theorem touches {g : ℝ → ℝ} {x l d : ℝ} (hg : HasDerivAt g d x)
    (hs : ∀ᶠ y in 𝓝 x, g x+(y-x)*l ≤ g y) : d = l := by
  have hm : IsLocalMin (fun y => g y-y*l) x := by
    filter_upwards [hs] with y hy
    change g x-x*l ≤ g y-y*l
    linarith only [hy]
  have he := hm.hasDerivAt_eq_zero (hg.sub ((hasDerivAt_id' x).mul_const l))
  simpa only [one_mul,sub_eq_zero] using he

theorem left_derivative (p : Edge.High s t) (ht : 0 < t) :
    Edge.variation s t 1 0 = D s t := by
  have h := (Edge.along_base (S := fun x => x) (T := fun _ => t) (r := s)
    (fun x => hasDerivAt_id' x) (fun x => hasDerivAt_const x t) p).1
  refine touches (g := fun z => Edge.base z t) h ?_
  filter_upwards [Ioo_mem_nhds p.pos (show s < 1-t by linarith only [p.2.2])] with u hu
  have hd : u+t < 1 := by linarith only [hu.2]
  rw [base_eq p.pos ht p.2.2,base_eq hu.1 ht hd]
  have e := horizontal_lower p.pos.le ht.le hu.1.le p.2.2 hd 0
  simp only [partialSum,Finset.range_zero,Finset.sum_empty,mul_zero] at e
  linarith only [e]

theorem right_derivative (p : Edge.High s t) (ht : 0 < t) :
    Edge.base s t+t*Edge.variation s t 0 1 = s*W s t := by
  have h := (Edge.along_base (S := fun _ => s) (T := fun x => x) (r := t)
    (fun x => hasDerivAt_const x s) (fun x => hasDerivAt_id' x) p).1
  have k := (hasDerivAt_id' t).mul h
  rw [one_mul] at k
  apply touches (g := fun v => v*Edge.base s v) k
  filter_upwards [Ioo_mem_nhds ht (show t < 1-s by linarith only [p.2.2])] with v hv
  have hd : s+v < 1 := by linarith only [hv.2]
  change t*Edge.base s t+(v-t)*(s*W s t) ≤ v*Edge.base s v
  rw [base_eq p.pos ht p.2.2,base_eq p.pos hv.1 hd]
  have e := mul_le_mul_of_nonneg_left (support p.pos.le ht.le hv.1.le p.2.2 hd) p.pos.le
  linarith only [e]

theorem left_eq (p : Edge.High s t) (ht : 0 < t) :
    Edge.leftSlope s t*(s*(K s t)^2) = D s t-K s t := by
  have h := Edge.velocity_eq p 1 0
  rw [Edge.velocity,left_derivative p ht,mul_zero,sub_zero,mul_one,one_mul] at h
  have e := (div_eq_iff (sq_pos_of_pos p.pos_base).ne').mp h
  rw [base_eq p.pos ht p.2.2] at e
  apply mul_left_cancel₀ p.pos.ne'
  linarith only [e]

theorem right_eq (p : Edge.High s t) (ht : 0 < t) :
    Edge.rightSlope s t*(t*(K s t)^2) = W s t-K s t := by
  have h := Edge.velocity_eq p 0 1
  rw [Edge.velocity,zero_mul,mul_zero,mul_one] at h
  have e := (div_eq_iff (sq_pos_of_pos p.pos_base).ne').mp h
  rw [base_eq p.pos ht p.2.2] at e
  have k := right_derivative p ht
  rw [base_eq p.pos ht p.2.2] at k
  apply mul_left_cancel₀ (sq_pos_of_pos p.pos).ne'
  linarith only [congrArg (fun u : ℝ => t*u) e,congrArg (fun u : ℝ => s*u) k]

end CQC.Cover.Vertical.Rim
