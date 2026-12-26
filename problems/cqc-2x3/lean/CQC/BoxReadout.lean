import CQC.SmallScoreSize
import CQC.SmallGamma

/-! Qutrit data for the comparison rectangles. Such data need not
come from a joint qubit–qutrit state. They consist only of two
diagonal algebras, their real score functions, and a qutrit state. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Testing
open scoped Matrix ComplexOrder

structure Readout where
  basis : Frame B
  score : B → ℝ

namespace Readout

def atScore (D : Readout) (p : ℝ → ℝ) := likelihood D.basis (fun i => p (D.score i))

def op (D : Readout) := D.atScore id

def ofSetting (Q : Setting) (M : Mat AB) : Readout := ⟨Q.second,center Q M⟩

theorem measured (Q : Setting) (M : Mat AB) (p : ℝ → ℝ) :
    (ofSetting Q M).atScore p = mapped Q M p := rfl

theorem original (Q : Setting) (M : Mat AB) :
    (ofSetting Q M).op = centeredScore Q M := mapped_id _ _

theorem adjoint (D : Readout) : D.op.IsHermitian := likelihood_selfadjoint _ _

theorem measured_square (Q : Setting) {M : Mat AB} (hs : State M) :
    square (redB M) (ofSetting Q M).op = variance (bornTable Q M) := by
  rw [original,square,score_variance Q hs]

end Readout

structure Legal (C : Mat B) (D F : Readout) (x z : ℝ) : Prop where
  state : C.PosSemidef
  mass : trace C = 1
  frames : unbiased D.basis F.basis
  mean1 : expect C D.op = 0
  mean2 : expect C F.op = 0
  size1 : ∀ i, |D.score i+x| ≤ 1
  size2 : ∀ i, |F.score i+z| ≤ 1

theorem Legal.swap {C : Mat B} {D F : Readout} {x z : ℝ} (h : Legal C D F x z) :
    Legal C F D z x :=
  ⟨h.state,h.mass,unbiased_reverse h.frames,h.mean2,h.mean1,h.size2,h.size1⟩

theorem measured_legal {Q R : Setting} (hp : paired Q R) {M : Mat AB} (hs : State M) :
    Legal (redB M) (Readout.ofSetting Q M) (Readout.ofSetting R M)
      (mean (bornTable Q M)) (mean (bornTable R M)) := by
  refine ⟨redB_psd hs.1,(redB_trace M).trans hs.2,hp.2,?_,?_,?_,?_⟩
  · rw [Readout.original,score_centered _ hs]
  · rw [Readout.original,score_centered _ hs]
  · intro i
    simp only [Readout.ofSetting,center,sub_add_cancel]
    exact abs_score _ _ hs.1 _
  intro i
  simp only [Readout.ofSetting,center,sub_add_cancel]
  exact abs_score _ _ hs.1 _

def budget (C : Mat B) (D F : Readout) (x z : ℝ) :=
  x^2*square C F.op+z^2*square C D.op

theorem measured_budget (Q R : Setting) {M : Mat AB} (hs : State M) :
    budget (redB M) (Readout.ofSetting Q M) (Readout.ofSetting R M)
      (mean (bornTable Q M)) (mean (bornTable R M)) = reserve Q R M := by
  rw [budget,Readout.measured_square R hs,Readout.measured_square Q hs,reserve]

end CQC.Cover.Boxes
