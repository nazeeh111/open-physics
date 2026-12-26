import CQC.BoxBudget
import CQC.BoxBounded

/-! The single-order comparison on the top strips. The two
accounting identities below specify the matrices that are checked
at a point of a rectangle, before any interval enclosure. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

def expense (C U V : Mat B) (z β ξ τ : ℝ) :=
  (3/2)*ξ*square C V - β*square C (symmProd U V) - τ*localize C V z

def refund (C U V : Mat B) (z β ξ : ℝ) :=
  β*pricing C (z • symmProd U V + symmProd V (symmProd U V)) - (3/2)*ξ*pricing C V

theorem reverse_identity (C U V : Mat B) (z β ξ τ : ℝ) :
    paid C U V z β ξ τ = expense C U V z β ξ τ + refund C U V z β ξ := by
  have h : pricing C V = square C V - 2/3*skew C (qroot C) V := rfl
  simp only [paid,expense,refund,reverseTerm,h]
  ring

theorem one_charge (C : Mat B) (b : Certificate 1) (Z : Fin 7 → Mat B) :
    Price.charges C Z b.m b.h = pricing C (Price.linear Z (b.m 0))/b.h 0 := by
  rw [Price.charges,Fin.sum_univ_one]

theorem tail {C : Mat B} {D F : Readout} {x z : ℝ} (h : Legal C D F x z)
    (hx : 0 < x) (hz : 0 ≤ z) (hz1 : z^2 ≤ 1) (u : Proposal) (hu : u.Valid z x)
    {w : ℝ} (hw : 0 ≤ w) (hr : w+u.h ≤ 200) {A : ℝ} {H : Mat B}
    (ha : u.initial C F D x - w*(107/500)*square C D.op = x^2*A)
    (hh : u.trial F D z x = x • H) (b : Certificate 1) (hb : b.Valid)
    (hk : b.k = 0) (h0 : b.h 0 = u.h) {θ β ξ τ : ℝ}
    (ht : 0 ≤ θ) (hp : 0 ≤ β) (hg : 0 ≤ τ) (hc : Budget x z w θ β ξ)
    (hm : Price.linear (features (normal D x) F.op) (b.m 0) = H)
    (he : Price.arithmetic C (features (normal D x) F.op) b.E =
      A + expense C (normal D x) F.op z β ξ τ -
      (square C (normal D x)+square C F.op)/1000000)
    (hf : Price.priced C (features (normal D x) F.op) b.F =
      refund C (normal D x) F.op z β ξ)
    (hcert : b.test C (features (normal D x) F.op) (skewTerm C (normal D x) F.op θ)) :
    One C D F x z := by
  apply tail_scaled h hx hz1 u hu hw hr ha hh
  have hl := b.nonnegative hb h.state (features_star (normal_star D x) F.adjoint) hcert
  rw [Certificate.value,hk,zero_cost,zero_div,one_charge,hm,h0,he,hf] at hl
  have hq := allocated h hx hz ht hp hg hc
  rw [reverse_identity] at hq
  linarith only [hl,hq]

end CQC.Cover.Boxes
