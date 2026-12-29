import CQC.OrbitVectors

/-! Choose coordinates on a chord between two points in a real ball.
The auxiliary direction may vanish if the chord crosses the center. -/
noncomputable section
namespace CQC.Orbit
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {e v x y : E}

theorem unit_short (v : E) : ‖unitVec v‖ ≤ 1 := by
  rw [unitVec_norm]
  split <;> simp

theorem scale_unit (v : E) : ‖v‖^2*‖unitVec v‖^2 = ‖v‖^2 := by
  rw [unitVec_norm]
  split
  next h => simp [h]
  next => simp

theorem unit_perp (h : ⟪e,v⟫ = 0) : ⟪e,unitVec v⟫ = 0 := by
  rw [unitVec,real_inner_smul_right,h,mul_zero]

theorem decompose (h : x ≠ y) :
    ∃ (e v : E) (a b : ℝ), ‖e‖ = 1 ∧ ⟪e,v⟫ = 0 ∧
      x = a • e + v ∧ y = b • e + v := by
  let e := unitVec (y-x)
  have he : ‖e‖ = 1 := by
    unfold e
    rw [unitVec_norm,if_neg (sub_ne_zero.mpr (Ne.symm h))]
  let a := ⟪e,x⟫
  let v := x - a • e
  refine ⟨e,v,a,a+‖y-x‖,he,?_,?_,?_⟩
  · unfold v a
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
    ring
  · unfold v
    abel
  · rw [add_smul,show ‖y-x‖ • e = y-x from unitVec_mul _]
    unfold v
    abel

theorem norm_chord (he : ‖e‖ = 1) (ho : ⟪e,v⟫ = 0) (t : ℝ) :
    ‖t • e + v‖^2 = t^2 + ‖v‖^2 := by
  simpa only [one_smul,one_pow,one_mul] using norm_two he ho t 1

theorem chord_mix {a b p q : ℝ} (hp : p+q = 1) (e v : E) :
    p • (a • e + v) + q • (b • e + v) = (p*a+q*b) • e + v := by
  simp only [smul_add,smul_smul,add_smul]
  have z : p • v + q • v = v := by rw [← add_smul,hp,one_smul]
  calc
    _ = ((p*a) • e + (q*b) • e) + (p • v + q • v) := by abel
    _ = _ := by rw [z]

end CQC.Orbit
#print axioms CQC.Orbit.unit_short
#print axioms CQC.Orbit.scale_unit
#print axioms CQC.Orbit.unit_perp
#print axioms CQC.Orbit.decompose
#print axioms CQC.Orbit.norm_chord
#print axioms CQC.Orbit.chord_mix
