import CQC.AssembleLocal
import CQC.AssemblePlan
import CQC.ScaleSum

/-! The bounded comparison in scalar coordinates. The two real
matrices, their border rows and the scalar trials are constructed
here, so no matrix expansion is required from the caller. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing
open scoped Matrix ComplexOrder

def reserveForm := squareForm (coord 0) + squareForm (coord 1)

theorem reserve_eval (C U V : Mat B) :
    Price.pairSum (Price.second C) (features U V) reserveForm = square C U + square C V := by
  have h := Layout.base U V
  simp only [reserveForm,pair_plus,pair_square _ _ (Price.second_form C),h.first,h.second,
    Price.second_diag]

structure Bounded where
  t : Plan
  u : Plan
  a : ℝ
  f : ℝ
  d : ℝ
  e : ℝ
  N : Coeff
  D : Coeff

namespace Bounded
variable (r : Bounded) (x z : ℝ)

def system : Certificate 2 where
  E := r.t.initialForm coord 1 1 z + r.u.initialForm (Layout.flip coord) 1 1 x -
    (1/100000000:ℝ) • reserveForm -
    (r.a • Layout.bandCost coord x + r.f • Layout.bandCost (Layout.flip coord) z +
     r.d • Layout.spentForm coord x z + r.e • Layout.spentForm (Layout.flip coord) z x)
  F := r.d • Layout.recoveredForm coord x z +
    r.e • Layout.recoveredForm (Layout.flip coord) z x
  N := r.N
  D := r.D
  m := ![r.t.trialRow coord 1 1 x z,r.u.trialRow (Layout.flip coord) 1 1 z x]
  h := ![r.t.h,r.u.h]
  k := 0
  pivot := 1

structure Valid : Prop where
  forward : r.t.Valid x z
  reverse : r.u.Valid z x
  weights : r.t.h+r.u.h = 2
  a : 0 ≤ r.a
  f : 0 ≤ r.f
  d : 0 ≤ r.d
  e : 0 ≤ r.e
  tests : (r.system x z).Valid

theorem ordinary (C : Mat B) (D F : Readout) :
    Price.arithmetic C (features D.op F.op) (r.system x z).E =
      (r.t.proposal D.op F.op).initial C D F z + (r.u.proposal F.op D.op).initial C F D x -
        (square C D.op + square C F.op)/100000000 -
        (r.a*localize C D.op x+r.f*localize C F.op z+
          r.d*spent C D F x z+r.e*spent C F D z x) := by
  have h := Layout.base D.op F.op
  have ht := r.t.initial_form (D := D) (F := F) h (one_smul ℝ _) (one_smul ℝ _) C z
  have hu := r.u.initial_form (D := F) (F := D) h.flip (one_smul ℝ _) (one_smul ℝ _) C x
  simp only [Price.arithmetic,system,pair_minus,pair_plus,pair_scale,ht,hu,reserve_eval,
    h.band,h.flip.band,h.spent,h.flip.spent]
  ring

theorem cost (C : Mat B) (D F : Readout) :
    Price.priced C (features D.op F.op) (r.system x z).F =
      r.d*recovered C D F x z+r.e*recovered C F D z x := by
  have h := Layout.base D.op F.op
  simp only [Price.priced,system,pair_plus,pair_scale,h.recovered,h.flip.recovered]

variable {x z r}

theorem Valid.both (hr : r.Valid x z) (hx : 0 < x) (hz : 0 < z) (hd : x^2+z^2 < 1)
    {C : Mat B} {D F : Readout} (h : Legal C D F x z)
    (hc : 0 ≤ core C D.op F.op r.N r.D) : Both C D F x z := by
  have ht := hr.forward.apply D.adjoint F.adjoint hz hd
  have hu := hr.reverse.apply F.adjoint D.adjoint hx (by rwa [add_comm])
  have he := Layout.base D.op F.op
  apply bounded h hx.le hz.le hd _ _ ht hu hr.weights (r.system x z) hr.tests
    r.a r.f r.d r.e hr.a hr.f hr.d hr.e rfl rfl rfl _ _ (r.ordinary x z C D F)
    (r.cost x z C D F)
  · change 0 ≤ core C D.op F.op r.N r.D + 0
    rwa [add_zero]
  · exact r.t.trial_row (D := D) (F := F) he (one_smul ℝ _) (one_smul ℝ _)
      hr.forward.sparse x z
  exact r.u.trial_row (D := F) (F := D) he.flip (one_smul ℝ _) (one_smul ℝ _)
    hr.reverse.sparse z x

theorem Valid.atPoint (hr : r.Valid x z) (hx : 0 < x) (hz : 0 < z) (hd : x^2+z^2 < 1)
    (hc : ∀ (C : Mat B) (D F : Readout), Legal C D F x z → 0 ≤ core C D.op F.op r.N r.D) :
    At x z := by
  intro C D F h
  exact Or.inl (hr.both hx hz hd h (hc C D F h))

end Bounded
end CQC.Cover.Boxes
