import CQC.PlaneProjection
import CQC.PlaneHessian

/-! Average an affine supporting inequality with a quadratic remainder.
Each order controls its own measured variance. The two slopes and all
unmeasured conditional means disappear after averaging. -/
noncomputable section
namespace CQC.Cover.Plane
open Finset

def Supports (x z : ℝ) : Prop :=
  ∃ a b : ℝ, ∀ u v : ℝ, u^2+v^2 ≤ 1 →
    phi x z + a*(u-x) + b*(v-z) + 2/100000000000000*mixed x z (u-x) (v-z) ≤ phi u v

theorem phi_swap (x z : ℝ) : phi z x = phi x z := by
  rw [phi,phi,add_comm (z^2)]
  ring

theorem phi_neg (x z : ℝ) : phi (-x) z = phi x z := by
  rw [Physical.Bloch.phi_eq,Physical.Bloch.phi_eq,neg_sq]

theorem Supports.swap {x z : ℝ} (h : Supports x z) : Supports z x := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨b,a,?_⟩
  intro u v hd
  rw [phi_swap x,phi_swap v,mixed]
  have e := h v u (by rwa [add_comm])
  rw [mixed] at e
  linarith only [e]

theorem Supports.reflect {x z : ℝ} (h : Supports x z) : Supports (-x) z := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨-a,b,?_⟩
  intro u v hd
  have e := h (-u) v (by rwa [neg_sq])
  rw [phi_neg,mixed] at e
  rw [phi_neg,mixed]
  linarith only [e]

theorem Supports.unsort {x z : ℝ} (h : Supports (min |x| |z|) (max |x| |z|)) :
    Supports x z := by
  have h0 : Supports |x| |z| := by
    rcases le_total |x| |z| with e|e
    · rwa [min_eq_left e,max_eq_right e] at h
    rw [min_eq_right e,max_eq_left e] at h
    exact h.swap
  have hs {u v : ℝ} (h : Supports |u| v) : Supports u v := by
    rcases le_total 0 u with e|e
    · rwa [abs_of_nonneg e] at h
    rw [abs_of_nonpos e] at h
    simpa only [neg_neg] using h.reflect
  exact (hs (hs h0).swap).swap

theorem Supports.average {x z : ℝ} (h : Supports x z)
    {ι : Type*} [Fintype ι] (w u v : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hu : ∑ i, w i*u i = x) (hv : ∑ i, w i*v i = z)
    (hd : ∀ i, (u i)^2+(v i)^2 ≤ 1) :
    2/100000000000000*z^2*((∑ i, w i*(u i)^2)-x^2) ≤
      (∑ i, w i*phi (u i) (v i)) - phi x z := by
  obtain ⟨a,b,h⟩ := h
  let d := 2/100000000000000*z^2
  let c := phi x z - a*x - b*z + d*x^2
  let e := a-2*d*x
  have hi (i : ι) : c + e*u i + b*v i + d*(u i)^2 ≤ phi (u i) (v i) := by
    have hf := h _ _ (hd i)
    unfold mixed at hf
    unfold c e d
    linarith only [hf,sq_nonneg (x*(v i-z))]
  have hh : (∑ i, w i*(c+e*u i+b*v i+d*(u i)^2)) ≤ ∑ i, w i*phi (u i) (v i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (hw i)
  simp only [mul_add,mul_left_comm (w _) e,mul_left_comm (w _) b,
    mul_left_comm (w _) d,sum_add_distrib,← sum_mul,← mul_sum,hw1,hu,hv] at hh
  unfold c e d at hh
  linarith only [hh]

end CQC.Cover.Plane

namespace CQC.Cover.Physical.Bloch
open CQC.Cover.Plane CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem one_order {Q R : Setting} {M : Mat AB} (hp : unbiased Q.first R.first)
    (hs : State M) (h : Supports (mean (bornTable Q M)) (mean (bornTable R M))) :
    2/100000000000000 * mean (bornTable R M)^2 * variance (bornTable Q M) ≤
    Real.log 2 * defect Q R M := by
  rw [mean_form,mean_form] at h
  rw [mean_form,variance_form]
  exact (h.average (weights Q.second M) (scores Q.first Q.second M)
    (scores R.first Q.second M) (ensemble hp Q.second hs).pos (weights_sum _ hs)
    (pol_sum _ _ hs) (pol_sum _ _ hs) (circle hp Q.second hs)).trans (plain hp hs)

theorem both_orders {Q R : Setting} {M : Mat AB} (hp : unbiased Q.first R.first)
    (hs : State M) (h : Supports (smallMean Q R M) (largeMean Q R M)) :
    1/100000000000000 * reserve Q R M ≤ Real.log 2 * defect Q R M := by
  have a : Supports (mean (bornTable Q M)) (mean (bornTable R M)) := Supports.unsort h
  have e := one_order hp hs a
  have d := one_order (unbiased_reverse hp) hs a.swap
  have hsw : defect R Q M = defect Q R M := by rw [defect,defect,add_comm]
  rw [hsw] at d
  rw [reserve]
  linarith only [d,e]

end CQC.Cover.Physical.Bloch
