import CQC.OrbitTangent

/-! The differential of the radial energy is the indicated inner
product. Restriction to a chord allows an arbitrary endpoint. -/
noncomputable section
namespace CQC.Orbit
open CQC.Hidden CQC.Entropy
open scoped RealInnerProductSpace
set_option maxHeartbeats 2400000

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {w : ι → ℝ} {n : ι → E} {d : ℝ} {e v x y : E}

def relative (x y : E) := input x - input y - ⟪x-y,y⟫ * f (‖y‖^2)

omit [Fintype ι] in
theorem chord_law (w : ι → ℝ) (n : ι → E) (e v : E) (a : ℝ) :
    probabilities w n (a • e + v) =
    faced w (fun i => ⟪n i,e⟫) (fun i => ⟪n i,unitVec v⟫) ‖v‖ a := by
  funext i
  rw [probabilities,factor,faced,mass,inner_add_right,real_inner_smul_right,
    ← real_inner_smul_right _ (unitVec v),unitVec_mul]
  ring

theorem chord_relative (he : ‖e‖ = 1) (ho : ⟪e,v⟫ = 0) (a b : ℝ) :
    relative (a • e + v) (b • e + v) =
      qubit ‖v‖ a - qubit ‖v‖ b - (a-b)*b*f (b^2+‖v‖^2) := by
  have h : a • e + v - (b • e + v) = (a-b) • e := by rw [sub_smul]; abel
  rw [relative,h,inner_add_right,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,he,ho]
  simp only [input,qubit,norm_chord he ho]
  ring

theorem Measurement.divergence (m : Measurement w n d) (hd : 0 ≤ d) (he : d ≤ 1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1 ∨ x = y) :
    (1+d)*classicalD (probabilities w n x) (probabilities w n y) ≤ 2*d*relative x y := by
  by_cases h : x = y
  · simp [h,classicalD,relative]
  have hr := hy.resolve_right h
  obtain ⟨e,v,a,b,hu,ho,ha,hb⟩ := decompose h
  have ha' : a^2+‖v‖^2 ≤ 1 := by
    rw [← norm_chord hu ho,← ha]
    nlinarith only [hx,norm_nonneg x]
  have hb' : b^2+‖v‖^2 < 1 := by
    rw [← norm_chord hu ho,← hb]
    nlinarith only [hr,norm_nonneg y]
  rw [ha,hb,chord_law,chord_law,chord_relative hu ho]
  exact (m.view hd hu (unit_perp ho) (unit_short v)).support hd he ha' hb'

end CQC.Orbit
#print axioms CQC.Orbit.chord_law
#print axioms CQC.Orbit.chord_relative
#print axioms CQC.Orbit.Measurement.divergence
