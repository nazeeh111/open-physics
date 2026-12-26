import CQC.AssembleTail

/-! The two-order comparison with an unrestricted first score.
The upper terms have a separate positive pivot. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

structure FreePlan where
  t : Plan
  u : Plan
  a : ℝ
  f : ℝ
  g : ℝ
  κ : ℝ
  β : ℝ
  ξ : ℝ
  τ : ℝ
  pivot : ℝ
  A : Coeff
  L : Row
  H : Row
  atom : Atom

namespace FreePlan
variable (r : FreePlan) (x z : ℝ)

def G : Row := upperRow r.a r.f r.g + r.L

def system : Certificate 2 where
  E := r.A + Layout.expenseForm coord z r.β r.ξ r.τ -
    (9/4*r.κ) • squareForm (coord 0) - (1/100000000:ℝ) • reserveForm
  F := Layout.refundForm coord z r.β r.ξ -
    (2:ℝ) • crossForm (coord 1) r.G + (9/4*r.κ) • squareForm (coord 0)
  N := r.atom.N
  D := r.atom.D
  m := ![x • r.L,r.H]
  h := ![r.t.h - r.pivot,r.u.h]
  k := topRow r.a r.f r.g
  pivot := r.pivot

structure Valid : Prop where
  forward : r.t.Valid x z
  reverse : r.u.Valid z x
  total : r.t.h+r.u.h = 2
  mixed : 0 ≤ r.atom.θ
  beta : 0 ≤ r.β
  localizing : 0 ≤ r.τ
  budget : Budget x z r.t.h r.atom.θ r.β r.ξ
  ceiling : Boxes.ceiling x z r.a r.f r.g ^ 2 ≤ r.κ*r.pivot
  initial : r.t.initialForm coord x 1 z + r.u.initialForm (Layout.flip coord) 1 x x =
    r.t.h • squareForm (coord 1) + x^2 • r.A
  first : r.t.trialRow coord x 1 x z = r.t.h • coord 1 + x^2 • r.G
  second : r.u.trialRow (Layout.flip coord) 1 x z x = x • r.H
  tests : (r.system x z).Valid

theorem ordinary (C U V : Mat B) :
    Price.arithmetic C (features U V) (r.system x z).E =
    Price.arithmetic C (features U V) r.A + expense C U V z r.β r.ξ r.τ -
      9/4*r.κ*square C U - (square C U+square C V)/100000000 := by
  have h := Layout.base U V
  simp only [Price.arithmetic,system,pair_minus,pair_plus,pair_scale,h.expense,reserve_eval,
    pair_square _ _ (Price.second_form C),h.first,Price.second_diag]
  ring

theorem cost (C U V : Mat B) :
    Price.priced C (features U V) (r.system x z).F =
    refund C U V z r.β r.ξ - 2*bil C V (Price.linear (features U V) r.G) +
      9/4*r.κ*pricing C U := by
  have h := Layout.base U V
  simp only [Price.priced,system,pair_minus,pair_plus,pair_scale,h.refund,
    pair_cross _ _ _ (Price.gamma_form C),pair_square _ _ (Price.gamma_form C),
    h.first,h.second,Price.gamma_diag]

variable {x z r}

theorem Valid.both (hr : r.Valid x z) (hx : 0 < x) (hz : 0 < z) (hd : x^2+z^2 < 1)
    {C : Mat B} {D F : Readout} (h : Legal C D F x z)
    (hc : 0 ≤ r.atom.value C (normal D x) F.op) : Both C D F x z := by
  have hU := normal_star D x
  have ht := hr.forward.apply hU F.adjoint hz hd
  have hu := hr.reverse.apply F.adjoint hU hx (by rwa [add_comm])
  have hz1 : z^2 ≤ 1 := by linarith only [hd,sq_nonneg x]
  have hl := Price.linear_star (features_star hU F.adjoint) r.L
  have hs : r.pivot < r.t.h := sub_pos.mp (hr.tests.weights 0)
  have he : Price.linear (features (normal D x) F.op) r.G =
      symmProd (normal D x+1) (top (normal D x) F.op r.a r.f r.g) +
        Price.linear (features (normal D x) F.op) r.L := by
    rw [G,lin_plus,upper_eval]
  exact unrestricted h hx hz.le hz1 _ _ ht hu hr.total hl
    (scaled_initial C r.t r.u hx hr.initial)
    (forward_column r.t hr.forward.sparse hx hr.first)
    (reverse_column r.u hr.reverse.sparse hx hr.second) (r.system x z) hr.tests
    hr.mixed hr.beta hr.localizing hr.budget hr.ceiling hs he (top_eval _ _ _ _ _) rfl rfl
    (lin_scale _ _ _) rfl (r.ordinary x z C _ _) (r.cost x z C _ _) hc

theorem Valid.atPoint (hr : r.Valid x z) (hx : 0 < x) (hz : 0 < z) (hd : x^2+z^2 < 1)
    (hc : ∀ (C : Mat B) (D F : Readout), Legal C D F x z →
      0 ≤ r.atom.value C (normal D x) F.op) : At x z := by
  intro C D F h
  exact Or.inl (hr.both hx hz hd h (hc C D F h))

end FreePlan
end CQC.Cover.Boxes
