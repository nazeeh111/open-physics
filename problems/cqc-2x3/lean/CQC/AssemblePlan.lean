import CQC.AssembleMoments
import CQC.AssembleScores
import CQC.VerticalCost
import CQC.BoxTrial

/-! One order of an explicit polynomial comparison. The moment
data are expressed in the three fixed directions, before scaling
the two score operators back to their physical values. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

structure Plan where
  h : ℝ
  p₁ : ℝ
  p₂ : ℝ
  P₂ : ℝ
  P₃ : ℝ
  P₄ : ℝ
  μ : ℝ
  ν : ℝ
  j : Vec3
  l : Vec3
  W₀ : Sym3
  W₁ : Sym3

namespace Plan
variable (t : Plan)

def proposal (U V : Mat B) : Proposal where
  h := t.h
  p := quadraticScore t.p₁ t.p₂
  P := quarticScore t.P₂ t.P₃ t.P₄
  Y := quadraticScore t.μ t.ν
  Z := Layout.triple U V
  j := t.j
  l := t.l
  W₀ := t.W₀
  W₁ := t.W₁

def model (x z : ℝ) : Vertical.Shape where
  X := x
  Z := z
  h := t.h
  q := t.p₂/z
  p₁ := t.p₁/z
  pi u := (t.P₂+t.P₃*u+t.P₄*u^2)/z^2

variable {x z : ℝ}

theorem model_P (x : ℝ) (hz : 0 < z) :
    (t.model x z).P = quarticScore t.P₂ t.P₃ t.P₄ := by
  funext u
  dsimp only [model,Vertical.Shape.P,quarticScore]
  field_simp
  ring

theorem model_p (x : ℝ) (hz : 0 < z) :
    (t.model x z).p = quadraticScore t.p₁ t.p₂ := by
  funext u
  dsimp only [model,Vertical.Shape.p,quadraticScore]
  field_simp
  ring

structure Valid (x z : ℝ) : Prop where
  positive : 0 < t.h
  moments : Price.Moments t.W₀ t.W₁ t.j t.l
  sparse : t.W₁ 2 2 = 0
  support : ∀ u y : ℝ, u^2+z^2*y^2 < 1 → 0 ≤ (t.model x z).E u y

variable {t}

theorem Valid.apply (h : t.Valid x z) {U V : Mat B} (hu : U.IsHermitian)
    (hv : V.IsHermitian) (hz : 0 < z) (hd : x^2+z^2 < 1) :
    (t.proposal U V).Valid x z := by
  refine ⟨h.positive,?_,Layout.triple_star hu hv,h.moments⟩
  have he := (t.model x z).sufficient hz hd h.support
  rw [t.model_P x hz,t.model_p x hz] at he
  exact he

variable (t)

def trialRow (L : Layout) (a b x z : ℝ) : Row :=
  let S := Layout.scale L a b
  t.h • S 1 - (t.μ • S 1 + t.ν • S 3) - (t.p₁ • S 0 + t.p₂ • S 2) +
    (t.h*(79/100)*x) • ((-z*d z) • S 0 + d z • Layout.liftRow L t.j +
      e z • Layout.liftRow L t.l) +
    (t.h*(79/100)/2) • Layout.oddRow L t.W₁ t.j a

def initialForm (L : Layout) (a b z : ℝ) : Coeff :=
  let S := Layout.scale L a b
  t.h • squareForm (S 1) -
    (2:ℝ) • (t.μ • squareForm (S 1) + t.ν • crossForm (S 1) (S 3)) +
    (t.P₂ • squareForm (S 0) + t.P₃ • crossForm (S 0) (S 2) + t.P₄ • squareForm (S 2)) -
    (t.h*(79/100)) • (Layout.liftForm L t.W₀ + z • Layout.oddForm L t.W₁ t.j a)

variable {L : Layout} {Z : Fin 7 → Mat B} {U V : Mat B}
variable {D F : Readout} {a b : ℝ}

theorem trial_row (m : Layout.Reads L Z U V) (ha : a • U = D.op) (hb : b • V = F.op)
    (hs : t.W₁ 2 2 = 0) (x z : ℝ) :
    Price.linear Z (t.trialRow L a b x z) = (t.proposal U V).trial D F x z := by
  have h := m.scale a b
  rw [ha,hb] at h
  simp only [trialRow,lin_plus,lin_sub,lin_scale,h.first,h.second,h.first_sq,h.second_sq,
    m.lift,m.odd _ _ _ hs,ha]
  simp only [Proposal.trial,Proposal.J,Proposal.L,Proposal.O,proposal,adjusted,offset,
    Readout.quadratic]

theorem initial_form (m : Layout.Reads L Z U V) (ha : a • U = D.op) (hb : b • V = F.op)
    (C : Mat B) (z : ℝ) :
    Price.pairSum (Price.second C) Z (t.initialForm L a b z) =
    (t.proposal U V).initial C D F z := by
  have h := m.scale a b
  rw [ha,hb] at h
  simp only [initialForm,pair_minus,pair_plus,pair_scale,pair_square _ _ (Price.second_form C),
    pair_cross _ _ _ (Price.second_form C),h.first,h.second,h.first_sq,h.second_sq,
    m.cost,m.oddCost,ha,Price.second_diag]
  simp only [Proposal.initial,Proposal.W,Proposal.O,proposal,quadratic_expect,quartic_expect]

end Plan
end CQC.Cover.Boxes
