import CQC.BoxSplit
import CQC.BoxReturn

/-! Algebra of the rescaled order. The large operator U is
allowed to grow without a uniform bound as the first mean tends
to zero. This module divides only by positive parameters. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

def normal (D : Readout) (x : ℝ) := x⁻¹ • D.op

theorem normal_star (D : Readout) (x : ℝ) : (normal D x).IsHermitian :=
  scale_herm D.adjoint _

theorem normal_eq (D : Readout) {x : ℝ} (hx : 0 < x) : x • normal D x = D.op :=
  divided hx D.op

theorem normal_square (C : Mat B) (D : Readout) {x : ℝ} (hx : 0 < x) :
    x^2*square C (normal D x) = square C D.op := by
  rw [← square_scale,normal_eq D hx]

theorem normal_budget {C : Mat B} (hc : C.PosSemidef) (D F : Readout)
    {x z : ℝ} (hx : 0 < x) (hz : z^2 ≤ 1) :
    budget C D F x z ≤ x^2*(square C (normal D x)+square C F.op) := by
  rw [budget,mul_add,normal_square C D hx,add_comm]
  exact add_le_add (mul_le_of_le_one_left (square_nonneg hc D.adjoint) hz) le_rfl

theorem budget_nonneg {C : Mat B} (hc : C.PosSemidef) (D F : Readout) (x z : ℝ) :
    0 ≤ budget C D F x z :=
  add_nonneg (mul_nonneg (sq_nonneg _) (square_nonneg hc F.adjoint))
    (mul_nonneg (sq_nonneg _) (square_nonneg hc D.adjoint))

def allowanceRate (h x : ℝ) := 2*h/(3*x^2)

def centerCharge (C V G : Mat B) (x h : ℝ) :=
  allowanceRate h x*skew C (qroot C) V - 2*bil C V G - x^2/h*pricing C G

theorem scale_sum (C V G : Mat B) (h x : ℝ) :
    pricing C (h • V + x^2 • G) =
      h^2*pricing C V + 2*h*x^2*bil C V G + x^4*pricing C G := by
  rw [price_sum,price_scale,price_scale,bil_scale,bil_comm,bil_scale,bil_comm]
  ring

theorem scale_identity (C V G : Mat B) {h x : ℝ} (hh : 0 < h) (hx : 0 < x) :
    h*square C V - pricing C (h • V + x^2 • G)/h = x^2 * centerCharge C V G x h := by
  have he : pricing C V = square C V - 2/3*skew C (qroot C) V := rfl
  rw [scale_sum,he,centerCharge,allowanceRate]
  field_simp
  ring

theorem normal_orders {C : Mat B} {D F : Readout} {x z : ℝ} (hx : 0 < x)
    {t u : Proposal} (ht : 0 < t.h) {A : ℝ} {G H : Mat B}
    (ha : t.initial C D F z + u.initial C F D x = t.h*square C F.op + x^2*A)
    (hg : t.trial D F x z = t.h • F.op + x^2 • G)
    (hh : u.trial F D z x = x • H) :
    t.net C D F x z + u.net C F D z x =
      x^2 * (A + centerCharge C F.op G x t.h - pricing C H/u.h) := by
  rw [Proposal.net,Proposal.net,hg,hh,price_scale]
  have he := scale_identity C F.op G ht hx
  rw [mul_sub,mul_add,← he]
  rw [show x^2*(pricing C H/u.h) = x^2*pricing C H/u.h by ring]
  linarith only [ha]

theorem tail_order {C : Mat B} {D F : Readout} {x z h : ℝ} (hx : 0 < x)
    {u : Proposal} {A : ℝ} {H : Mat B}
    (ha : u.initial C F D x - h*(107/500)*square C D.op = x^2*A)
    (hh : u.trial F D z x = x • H) :
    h*credit C D F + u.net C F D z x =
      x^2*(A + allowanceRate h x*skew C (qroot C) F.op - pricing C H/u.h) := by
  have he : x^2*allowanceRate h x = 2*h/3 := by
    unfold allowanceRate; field_simp; ring
  rw [credit,Proposal.net,hh,price_scale,mul_sub (x^2),mul_add (x^2),← mul_assoc,he,
    show x^2*(pricing C H/u.h) = x^2*pricing C H/u.h by ring]
  linarith only [ha]

theorem two_scaled {C : Mat B} {D F : Readout} {x z : ℝ} (h : Legal C D F x z)
    (hx : 0 < x) (hz : z^2 ≤ 1) (t u : Proposal) (ht : t.Valid x z) (hu : u.Valid z x)
    (hw : t.h+u.h = 2) {A : ℝ} {G H : Mat B}
    (ha : t.initial C D F z + u.initial C F D x = t.h*square C F.op + x^2*A)
    (hg : t.trial D F x z = t.h • F.op + x^2 • G)
    (hh : u.trial F D z x = x • H)
    (hp : (square C (normal D x)+square C F.op)/100000000 ≤
      A + centerCharge C F.op G x t.h - pricing C H/u.h) :
    Both C D F x z := by
  refine ⟨t,u,ht,hu,?_⟩
  rw [normal_orders hx ht.positive ha hg hh,hw]
  apply le_trans _ (mul_le_mul_of_nonneg_left hp (sq_nonneg x))
  linarith only [normal_budget h.state D F hx hz]

theorem tail_scaled {C : Mat B} {D F : Readout} {x z : ℝ} (h : Legal C D F x z)
    (hx : 0 < x) (hz : z^2 ≤ 1) (u : Proposal) (hu : u.Valid z x) {w : ℝ} (hw : 0 ≤ w)
    (hr : w+u.h ≤ 200) {A : ℝ} {H : Mat B}
    (ha : u.initial C F D x - w*(107/500)*square C D.op = x^2*A)
    (hh : u.trial F D z x = x • H)
    (hp : (square C (normal D x)+square C F.op)/1000000 ≤
      A + allowanceRate w x*skew C (qroot C) F.op - pricing C H/u.h) :
    One C D F x z := by
  refine ⟨u,w,hu,hw,?_⟩
  rw [tail_order hx ha hh]
  apply le_trans _ (mul_le_mul_of_nonneg_left hp (sq_nonneg x))
  linarith only [normal_budget h.state D F hx hz,
    mul_le_mul_of_nonneg_right hr (budget_nonneg h.state D F x z)]

end CQC.Cover.Boxes
