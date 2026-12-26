import CQC.AssembleScaled
import CQC.AssembleBounded

/-! Scalar certificate for the one-order system. The equality of
seven-dimensional rows and of coefficient matrices is tested before
any qutrit operators enter the statement. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

structure TailPlan where
  u : Plan
  w : ℝ
  β : ℝ
  ξ : ℝ
  τ : ℝ
  A : Coeff
  H : Row
  atom : Atom

namespace TailPlan
variable (r : TailPlan) (x z : ℝ)

def system : Certificate 1 where
  E := r.A + Layout.expenseForm coord z r.β r.ξ r.τ - (1/1000000:ℝ) • reserveForm
  F := Layout.refundForm coord z r.β r.ξ
  N := r.atom.N
  D := r.atom.D
  m := ![r.H]
  h := ![r.u.h]
  k := 0
  pivot := 1

structure Valid : Prop where
  reverse : r.u.Valid z x
  weight : 0 ≤ r.w
  total : r.w+r.u.h ≤ 200
  mixed : 0 ≤ r.atom.θ
  beta : 0 ≤ r.β
  localizing : 0 ≤ r.τ
  budget : Budget x z r.w r.atom.θ r.β r.ξ
  initial : r.u.initialForm (Layout.flip coord) 1 x x -
    (r.w*(107/500)*x^2) • squareForm (coord 0) = x^2 • r.A
  column : r.u.trialRow (Layout.flip coord) 1 x z x = x • r.H
  tests : (r.system z).Valid

theorem ordinary (C U V : Mat B) :
    Price.arithmetic C (features U V) (r.system z).E =
      Price.arithmetic C (features U V) r.A + expense C U V z r.β r.ξ r.τ -
      (square C U+square C V)/1000000 := by
  have h := Layout.base U V
  simp only [Price.arithmetic,system,pair_minus,pair_plus,pair_scale,h.expense,reserve_eval]
  ring

variable {x z r}

theorem Valid.one (hr : r.Valid x z) (hx : 0 < x) (hz : 0 < z) (hd : x^2+z^2 < 1)
    {C : Mat B} {D F : Readout} (h : Legal C D F x z)
    (hc : 0 ≤ r.atom.value C (normal D x) F.op) : One C D F x z := by
  have hu := hr.reverse.apply F.adjoint (normal_star D x) hx (by rwa [add_comm])
  have hz1 : z^2 ≤ 1 := by linarith only [hd,sq_nonneg x]
  exact tail h hx hz.le hz1 _ hu hr.weight hr.total
    (tail_initial C r.u r.w hx hr.initial)
    (reverse_column r.u hr.reverse.sparse hx hr.column) (r.system z) hr.tests rfl rfl
    hr.mixed hr.beta hr.localizing hr.budget rfl (r.ordinary z C _ _)
    ((Layout.base _ _).refund C z r.β r.ξ) hc

theorem Valid.atPoint (hr : r.Valid x z) (hx : 0 < x) (hz : 0 < z) (hd : x^2+z^2 < 1)
    (hc : ∀ (C : Mat B) (D F : Readout), Legal C D F x z →
      0 ≤ r.atom.value C (normal D x) F.op) : At x z := by
  intro C D F h
  exact Or.inr (hr.one hx hz hd h (hc C D F h))

end TailPlan
end CQC.Cover.Boxes
