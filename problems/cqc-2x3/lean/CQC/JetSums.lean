import CQC.JetInputs

/-! Componentwise addition is an exact commutative monoid on
the stored integer polynomials and their interval remainders.
Finite sums over the fixed label types therefore need no order
or assumption on the arithmetic of the real evaluation point. -/
namespace CQC.Cover.Grid.J
open Finset

theorem equal {p q : J}
    (h0 : p.poly.a = q.poly.a)
    (h1 : p.poly.dx = q.poly.dx)
    (h2 : p.poly.dy = q.poly.dy)
    (h3 : p.poly.dz = q.poly.dz)
    (h4 : p.poly.xx = q.poly.xx)
    (h5 : p.poly.xy = q.poly.xy)
    (h6 : p.poly.yy = q.poly.yy)
    (h7 : p.poly.xz = q.poly.xz)
    (h8 : p.poly.yz = q.poly.yz)
    (h9 : p.poly.zz = q.poly.zz)
    (h10 : p.rem.lo = q.rem.lo)
    (h11 : p.rem.hi = q.rem.hi) :
    p = q := by
  rcases p with ⟨⟨_,_,_,_,_,_,_,_,_,_⟩,⟨_,_⟩⟩
  rcases q with ⟨⟨_,_,_,_,_,_,_,_,_,_⟩,⟨_,_⟩⟩
  simp_all only [J.mk.injEq,Quad.mk.injEq,I.mk.injEq,true_and]

instance : Zero J := ⟨point 0⟩

private theorem swap (p q : J) : p+q = q+p :=
  equal
    (add_comm p.poly.a q.poly.a)
    (add_comm p.poly.dx q.poly.dx)
    (add_comm p.poly.dy q.poly.dy)
    (add_comm p.poly.dz q.poly.dz)
    (add_comm p.poly.xx q.poly.xx)
    (add_comm p.poly.xy q.poly.xy)
    (add_comm p.poly.yy q.poly.yy)
    (add_comm p.poly.xz q.poly.xz)
    (add_comm p.poly.yz q.poly.yz)
    (add_comm p.poly.zz q.poly.zz)
    (add_comm p.rem.lo q.rem.lo)
    (add_comm p.rem.hi q.rem.hi)

private theorem chain (p q r : J) : p+q+r = p+(q+r) :=
  equal
    (add_assoc p.poly.a q.poly.a r.poly.a)
    (add_assoc p.poly.dx q.poly.dx r.poly.dx)
    (add_assoc p.poly.dy q.poly.dy r.poly.dy)
    (add_assoc p.poly.dz q.poly.dz r.poly.dz)
    (add_assoc p.poly.xx q.poly.xx r.poly.xx)
    (add_assoc p.poly.xy q.poly.xy r.poly.xy)
    (add_assoc p.poly.yy q.poly.yy r.poly.yy)
    (add_assoc p.poly.xz q.poly.xz r.poly.xz)
    (add_assoc p.poly.yz q.poly.yz r.poly.yz)
    (add_assoc p.poly.zz q.poly.zz r.poly.zz)
    (add_assoc p.rem.lo q.rem.lo r.rem.lo)
    (add_assoc p.rem.hi q.rem.hi r.rem.hi)

private theorem right_zero (p : J) : p+0 = p :=
  equal
    (add_zero p.poly.a)
    (add_zero p.poly.dx)
    (add_zero p.poly.dy)
    (add_zero p.poly.dz)
    (add_zero p.poly.xx)
    (add_zero p.poly.xy)
    (add_zero p.poly.yy)
    (add_zero p.poly.xz)
    (add_zero p.poly.yz)
    (add_zero p.poly.zz)
    (add_zero p.rem.lo)
    (add_zero p.rem.hi)

instance : AddCommMonoid J where
  zero := 0
  add := (· + ·)
  add_assoc := chain
  add_comm := swap
  add_zero := right_zero
  zero_add p := (swap 0 p).trans (right_zero p)
  nsmul := nsmulRec

def fraction (a b : ℤ) := fromInterval (I.rat a b)

def power (p : J) : ℕ → J
  | 0 => integer 1
  | 1 => p
  | n+2 => power p (n+1)*p

noncomputable section

theorem zero_ok (w : Point) : (0:J).Has w 0 := by
  change (point 0).Has w 0
  simpa only [val_zero] using exact_point 0 w

theorem one_ok (w : Point) : (integer 1).Has w 1 := by
  simpa only [Int.cast_one] using integer_ok w 1

theorem fraction_ok (w : Point) (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (fraction a b).Has w ((a:ℝ)/b) := interval_ok w (I.exact_rat a hb)

theorem Has.sum {ι : Type} {w : Point} (f : ι → J) (g : ι → ℝ)
    (h : ∀ i, (f i).Has w (g i)) (s : Finset ι) :
    (∑ i ∈ s, f i).Has w (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero_ok w
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i).add ih

theorem Has.power {w : Point} {p : J} {x : ℝ} (h : p.Has w x)
    (hw : w.Inside) (n : ℕ) : (p.power n).Has w (x^n) := by
  induction n with
  | zero => rw [J.power,pow_zero]; exact one_ok _
  | succ n ih =>
    cases n with
    | zero => rw [pow_one]; exact h
    | succ k => rw [J.power,pow_succ]; exact ih.mul hw h

end
end CQC.Cover.Grid.J
