import CQC.BoxTail

/-! The comparison with unrestricted first observable. The only
division by x is justified by the ordered open region. The first
coefficient column for the large test is x times the low degree
remainder, while the other column is not scaled. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

theorem unrestricted {C : Mat B} {D F : Readout} {x z : ℝ} (h : Legal C D F x z)
    (hx : 0 < x) (hz : 0 ≤ z) (hz1 : z^2 ≤ 1)
    (t u : Proposal) (ht : t.Valid x z) (hu : u.Valid z x)
    (hw : t.h+u.h = 2) {A : ℝ} {G H L : Mat B} (hl : L.IsHermitian)
    (ha : t.initial C D F z + u.initial C F D x = t.h*square C F.op + x^2*A)
    (hg : t.trial D F x z = t.h • F.op + x^2 • G)
    (hh : u.trial F D z x = x • H)
    (b : Certificate 2) (hb : b.Valid)
    {a f g κ θ β ξ τ : ℝ}
    (hθ : 0 ≤ θ) (hp : 0 ≤ β) (hτ : 0 ≤ τ) (hc : Budget x z t.h θ β ξ)
    (hk : ceiling x z a f g ^ 2 ≤ κ*b.pivot) (hs : b.pivot < t.h)
    (hd : G = symmProd (normal D x + 1) (top (normal D x) F.op a f g) + L)
    (hK : Price.linear (features (normal D x) F.op) b.k = top (normal D x) F.op a f g)
    (h0 : b.h 0 = t.h - b.pivot) (h1 : b.h 1 = u.h)
    (hm : Price.linear (features (normal D x) F.op) (b.m 0) = x • L)
    (hn : Price.linear (features (normal D x) F.op) (b.m 1) = H)
    (he : Price.arithmetic C (features (normal D x) F.op) b.E =
      A + expense C (normal D x) F.op z β ξ τ - 9/4*κ*square C (normal D x) -
      (square C (normal D x)+square C F.op)/100000000)
    (hf : Price.priced C (features (normal D x) F.op) b.F =
      refund C (normal D x) F.op z β ξ - 2*bil C F.op G + 9/4*κ*pricing C (normal D x))
    (hcert : b.test C (features (normal D x) F.op) (skewTerm C (normal D x) F.op θ)) :
    Both C D F x z := by
  apply two_scaled h hx hz1 t u ht hu hw ha hg hh
  have hU := normal_star D x
  have hV := F.adjoint
  have hX := h.first_contraction hx
  have hT := higher_bound hx hX (F.contraction h.size2) a f g
  have hA := higher_split h.state hU (top_star hU hV a f g) hl hx hX hT hb.pivot hs hk
  rw [← hd] at hA
  have hB := b.nonnegative hb h.state (features_star hU hV) hcert
  rw [Certificate.value,two_charges,hK,h0,h1,hm,hn,he,hf,price_scale,
    show x^2 * pricing C L/(t.h-b.pivot) = x^2/(t.h-b.pivot)*pricing C L by ring] at hB
  have hC := allocated h hx hz hθ hp hτ hc
  rw [reverse_identity] at hC
  have hD : 9/4*κ*(square C (normal D x)-pricing C (normal D x)) =
      3/2*κ*skew C (qroot C) (normal D x) := by
    rw [square,pricing,gamma]
    ring
  rw [centerCharge]
  linarith only [hA,hB,hC,hD]

end CQC.Cover.Boxes
