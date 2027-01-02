import CQC.SignedPairs

/-! Compute all four unrounded integer products first. Only the
smallest and largest need a division by the grid denominator.
Endpoints may have either sign and need not be ordered. -/
namespace CQC.Cover.Elimination.Natural
open CQC.Cover.Grid

structure Box where
  lo : Pair
  hi : Pair

namespace Box

noncomputable def put (p : Box) : I := ⟨p.lo.val,p.hi.val⟩
noncomputable def get (p : I) : Box := ⟨Pair.ofInt p.lo,Pair.ofInt p.hi⟩
noncomputable def positive (p : Box) : Bool := Nat.ble (p.lo.neg+1) p.lo.pos
noncomputable def minus (p q : Box) : Box := ⟨p.lo.sub q.hi, p.hi.sub q.lo⟩

noncomputable def quotient (p q : Box) : Box :=
  ⟨(p.lo.byNat 8796093022208).floor (if Nat.ble p.lo.neg p.lo.pos then q.hi else q.lo),
   ((p.hi.opp.byNat 8796093022208).floor
      (if Nat.ble p.hi.pos p.hi.neg then q.hi else q.lo)).opp⟩

noncomputable def product (p q : Box) : Box :=
  let a := p.lo.mul q.lo
  let b := p.lo.mul q.hi
  let c := p.hi.mul q.lo
  let d := p.hi.mul q.hi
  ⟨((a.low b).low (c.low d)).floorNat 8796093022208,
   (((a.high b).high (c.high d)).opp.floorNat 8796093022208).opp⟩

theorem put_get (p : I) : (get p).put = p := by
  simp only [get,put,Pair.val_ofInt]

theorem positive_eq (p : Box) : p.positive = decide (0 < p.put.lo) := by
  apply Bool.eq_iff_iff.mpr
  simp only [positive,decide_eq_true_eq,
    put,Pair.val,Nat.ble_eq]
  omega

theorem put_minus (p q : Box) : (p.minus q).put = p.put - q.put := by
  simp only [minus,put,Pair.val_sub,sub_eq_add_neg]
  rfl

theorem put_quotient (p q : Box) : (p.quotient q).put = p.put / q.put := by
  have e : Nat.ble p.lo.neg p.lo.pos = true ↔ 0 ≤ p.lo.val := by
    simp only [Pair.val,Nat.ble_eq]
    omega
  have f : Nat.ble p.hi.pos p.hi.neg = true ↔ p.hi.val ≤ 0 := by
    simp only [Pair.val,Nat.ble_eq]
    omega
  change _ = I.mk (lower p.lo.val (if 0 ≤ p.lo.val then q.hi.val else q.lo.val))
    (upper p.hi.val (if p.hi.val ≤ 0 then q.hi.val else q.lo.val))
  simp only [put,quotient,Pair.val_opp,Pair.val_floor,Pair.val_byNat,e,f,apply_ite Pair.val]
  rfl

theorem down_min (a b : ℤ) : down (min a b) = min (down a) (down b) := by
  have h : Monotone down := by
    intro u v huv
    unfold down unit
    omega
  exact h.map_min

theorem up_max (a b : ℤ) : up (max a b) = max (up a) (up b) := by
  have h : Monotone up := by
    intro u v huv
    unfold up down unit
    omega
  exact h.map_max

theorem put_product (p q : Box) : (p.product q).put = p.put * q.put := by
  change _ = I.hull (I.mulSide p.lo.val q.put) (I.mulSide p.hi.val q.put)
  simp only [product,put,Pair.val_floorNat,Pair.val_low,Pair.val_high,
    Pair.val_mul,Pair.val_opp,I.mulSide,I.hull,I.mulPt,← down_min,← up_max]
  rfl

end Box
end CQC.Cover.Elimination.Natural
#print axioms CQC.Cover.Elimination.Natural.Box.put_get
#print axioms CQC.Cover.Elimination.Natural.Box.positive_eq
#print axioms CQC.Cover.Elimination.Natural.Box.put_minus
#print axioms CQC.Cover.Elimination.Natural.Box.put_quotient
#print axioms CQC.Cover.Elimination.Natural.Box.put_product
