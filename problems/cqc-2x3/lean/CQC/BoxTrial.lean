import CQC.BoxReadout
import CQC.PriceMoments

/-! One order of a rectangle comparison. The support and moment
tests are independent of a joint density operator. Only the scores,
two diagonal algebras and the qutrit marginal enter the return. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Cover.Boundary
open CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

structure Proposal where
  h : ℝ
  P : ℝ → ℝ
  p : ℝ → ℝ
  Y : ℝ → ℝ
  Z : Fin 3 → Mat B
  j : Fin 3 → ℝ
  l : Fin 3 → ℝ
  W₀ : Fin 3 → Fin 3 → ℝ
  W₁ : Fin 3 → Fin 3 → ℝ

namespace Proposal

variable (t : Proposal)

structure Valid (x z : ℝ) : Prop where
  positive : 0 < t.h
  support : Supports (79/100) t.h x z t.P t.p
  hermitian : ∀ i, (t.Z i).IsHermitian
  moments : Price.Moments t.W₀ t.W₁ t.j t.l

def J := Price.linear t.Z t.j
def L := Price.linear t.Z t.l
def W := Price.sym t.Z t.W₀
def O (D : Readout) := Price.oddMatrix t.Z t.W₁ D.op t.j

def trial (D F : Readout) (x z : ℝ) :=
  adjusted D.op F.op (F.atScore t.Y) (D.atScore t.p) t.J t.L (t.O D) (79/100) t.h x z

def initial (C : Mat B) (D F : Readout) (z : ℝ) :=
  t.h*square C F.op - 2*expect C (F.op*F.atScore t.Y) + expect C (D.atScore t.P) -
    t.h*(79/100)*(expect C t.W + z*expect C (t.O D))

def net (C : Mat B) (D F : Readout) (x z : ℝ) :=
  t.initial C D F z - pricing C (t.trial D F x z)/t.h

theorem trial_star {x z : ℝ} (hv : t.Valid x z) (D F : Readout) :
    (t.trial D F x z).IsHermitian :=
  adjusted_star D.adjoint F.adjoint (likelihood_selfadjoint _ _) (likelihood_selfadjoint _ _)
    (Price.linear_star hv.hermitian _) (Price.linear_star hv.hermitian _)
    (Price.odd_star hv.hermitian _ D.adjoint _) _ _ _ _

theorem physical {Q R : Setting} {M : Mat AB} (hp : unbiased Q.first R.first) (hi : Interior M)
    (hv : t.Valid (mean (bornTable Q M)) (mean (bornTable R M))) :
    t.net (redB M) (Readout.ofSetting Q M) (Readout.ofSetting R M)
      (mean (bornTable Q M)) (mean (bornTable R M)) ≤
      t.h*(2*Real.log 2 * defect Q R M) := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  have he := Price.moments_physical R hs.1 hv.hermitian hv.moments (centeredScore Q M)
  have ho := Price.odd_star hv.hermitian t.W₁ (centered_star Q M) t.j
  have ha := relaxed_trial hp hi hv.positive t.Y (Price.linear_star hv.hermitian t.j)
    (Price.linear_star hv.hermitian t.l) ho he hv.support
  simp only [net,initial,trial,square,score_variance R hs,O,Readout.original,
    Readout.measured]
  exact ha

end Proposal
end CQC.Cover.Boxes
