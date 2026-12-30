import CQC.OrbitPade
import CQC.OrbitScale
import CQC.OrbitFrame

/-! Select the endpoint test and pay for the radial and transverse
parts of the qubit entropy metric. -/
noncomputable section
namespace CQC.Orbit
open CQC.MomentLift
set_option maxHeartbeats 2100000

def coef (d : ℝ) := if d ≤ 1/2 then (2-d)/(7-8*d) else d

theorem choice {d : ℝ} (hd : 0 < d) :
    0 < coef d ∧ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ coef d * pad t d = d := by
  unfold coef
  split
  next he =>
    have h : 0 < 7-8*d := by linarith only [he]
    have j : 0 < 2-d := by linarith only [he]
    refine ⟨div_pos j h, 2*(1-2*d)/(2-d), div_nonneg ?_ j.le, (div_le_iff₀ j).mpr ?_, ?_⟩
    · linarith only [he]
    · linarith only [hd]
    · unfold pad
      field_simp
      ring
  next =>
    refine ⟨hd,0,le_rfl,zero_le_one,?_⟩
    rw [pad];ring

theorem tangent_rate {r d : ℝ} (hr : 0 ≤ r) (hs : r < 1) (hd : 0 < d) (he : d ≤ 1) :
    1+d ≤ 2*(1-r+r*coef d)*H r := by
  have hh := basic_lower hr hs
  have hh0 := zero_le_one.trans hh.1
  unfold coef
  split
  next hsmall =>
    have ha : 0 < 7-8*d := by linarith only [hsmall]
    have hb : 0 < 2-d := by linarith only [hsmall]
    have hg := mul_nonneg hr (div_pos hb ha).le
    rcases le_total r (1/4) with h|h
    · have p := mul_le_mul_of_nonneg_left hh.1
        (show 0 ≤ 2*(1-r+r*((2-d)/(7-8*d))) by linarith only [hg,h])
      linarith only [p,h,hsmall,hg]
    have t := tangential_positive h hs.le d
    unfold tangential at t
    have hr2 : 0 < 15-9*r^2 := by nlinarith only [hr,hs]
    have q := mul_le_mul_of_nonneg_left (radial_lower hr hs)
      (show 0 ≤ 2*((1-r)*(7-8*d)+r*(2-d)) from
        mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (sub_nonneg.mpr hs.le) ha.le)
          (mul_nonneg hr hb.le)))
    have ident : (1-r+r*((2-d)/(7-8*d)))*(7-8*d) = (1-r)*(7-8*d)+r*(2-d) := by
      field_simp
    apply le_of_mul_le_mul_right _ ha
    apply le_of_mul_le_mul_right _ hr2
    have y := congrArg (fun v : ℝ => v*H r*(15-9*r^2)) ident
    dsimp only at y
    linarith only [t,q,y]
  next hlarge =>
    have t := mul_le_mul_of_nonneg_right (plane_rate (r := r) (le_of_not_ge hlarge) he) hh0
    have z := mul_le_mul_of_nonneg_left hh.2 (show 0 ≤ 1+d by positivity)
    linarith only [z,t]

theorem View.boundary {ι : Type*} [Fintype ι] {w c s f : ι → ℝ} {d : ℝ}
    (m : View w c s d) (hd : 0 < d) (hf : avg w f = 0) :
    d * first w c f ^ 2 + coef d * first w s f ^ 2 ≤ d * shifted w c f := by
  obtain ⟨_,t,ht,hu,eq⟩ := choice hd
  let b := coef d * first w s f / d
  have h₁ : d*b = coef d * first w s f := by
    dsimp [b]
    rw [← mul_div_assoc, mul_comm d, mul_div_cancel_right₀ _ hd.ne']
  have h₂ : b * pad t d = first w s f := by
    apply mul_left_cancel₀ hd.ne'
    rw [← mul_assoc,h₁,mul_right_comm,eq]
  have e := mul_le_mul_of_nonneg_left (m.endpoint ht hu hf b) hd.le
  have u := congrArg (fun v : ℝ => v * first w s f) h₁
  have v := congrArg (fun v : ℝ => d*b*v) h₂
  dsimp only at u v
  linarith only [e,u,v]

end CQC.Orbit
#print axioms CQC.Orbit.choice
#print axioms CQC.Orbit.tangent_rate
#print axioms CQC.Orbit.View.boundary
