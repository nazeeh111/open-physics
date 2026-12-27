import CQC.DiskSweep

/-! Clearing the square of the smaller denominator in the model. In the
bounded system either coordinate can be used as denominator. Keeping
this factor outside the estimators avoids forming an interval reciprocal. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Sweep
open CQC.Cover.Vertical

def rescale (S : Shape) (c : ℝ) : Shape :=
  ⟨S.X,S.Z,c*S.h,c*S.q,c*S.p₁,fun a => c*S.pi a⟩

variable (S : Shape) (c x y : ℝ)

theorem delta_rescale : (rescale S c).delta = c*S.delta := by
  simp only [Shape.delta,rescale]
  ring

theorem target_rescale : (rescale S c).T x = c*S.T x := by
  rw [Shape.T,delta_rescale,Shape.T]
  dsimp only [rescale]
  ring

theorem rhs_rescale : (rescale S c).B x = c*S.B x := by
  rw [Shape.B,target_rescale,Shape.B]
  dsimp only [rescale]
  ring

theorem energy_rescale : (rescale S c).E x y = c*S.E x y := by
  rw [Shape.E,rhs_rescale,target_rescale,Shape.E]
  dsimp only [rescale,vertical]
  ring

def cleared (t : Plan) (x z : ℝ) : Shape :=
  ⟨x,z,z^2*t.h,z*t.p₂,z*t.p₁,fun a => t.P₂+t.P₃*a+t.P₄*a^2⟩

theorem cleared_eq (t : Plan) (x : ℝ) {z : ℝ} (hz : 0 < z) :
    rescale (t.model x z) (z^2) = cleared t x z := by
  have h (a : ℝ) : z^2*(a/z) = z*a := by field_simp; ring
  simp only [rescale,Plan.model,cleared,h,mul_div_cancel₀ _ (sq_pos_of_pos hz).ne']

theorem cleared_ok (t : Plan) (x : ℝ) {z : ℝ} (hz : 0 < z) (u y : ℝ)
    (h : 0 ≤ (cleared t x z).E u y) : 0 ≤ (t.model x z).E u y := by
  rw [← cleared_eq _ _ hz,energy_rescale] at h
  exact nonneg_of_mul_nonneg_right h (sq_pos_of_pos hz)

theorem reverse_eq (x z k a m n p q r : ℝ) (hx : 0 < x) (t : MomentBlock.Data ℝ)
    (hk : t.h = k) :
    (create t x (reverseScores x z k a m n p q r)).model z x =
      (⟨z,x,k,a,z*(a+k*W (z^2) (x^2)),fun b => p+q*b+r*b^2⟩ : Shape) := by
  have hf (b : ℝ) : (x^2*p+x^2*q*b+x^2*r*b^2)/x^2 = p+q*b+r*b^2 := by
    field_simp
    ring
  simp only [Plan.model,create,reverseScores,hk,hf,mul_div_cancel_left₀ _ hx.ne']

theorem reverse_zero (x z k a : ℝ) (f : ℝ → ℝ) :
    (⟨z,x,k,a,z*(a+k*W (z^2) (x^2)),f⟩ : Shape).delta = 0 := by
  dsimp only [Shape.delta]
  ring

theorem first_zero (p : Params) (x z : ℝ) (m : Atom) :
    (cleared (firstTrial p x z m) x z).delta = 0 := by
  dsimp only [Shape.delta,cleared,firstTrial,create,firstScores,firstMoment,columns]
  ring

end CQC.Cover.Boxes.Recorded.Sweep
