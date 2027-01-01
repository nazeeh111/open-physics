import CQC.HorizontalDyadic

/-! Signed accumulators on the dyadic grid. Keep positive and negative
contributions separately. For a nonnegative multiplier the order of
its endpoints reverses on a negative input. The formula uses natural
subtraction, which returns zero on whichever side is inactive. -/
noncomputable section
namespace CQC.Cover.Vertical.Horizontal.Fast
open CQC.Cover.Grid
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

structure Balance where
  lp : ℕ
  ln : ℕ
  hp : ℕ
  hn : ℕ

namespace Balance

noncomputable def put (p : Balance) : I := ⟨(p.lp:ℤ)-p.ln,(p.hp:ℤ)-p.hn⟩

noncomputable def plus (p q : Balance) : Balance :=
  ⟨p.lp+q.lp,p.ln+q.ln,p.hp+q.hp,p.hn+q.hn⟩

noncomputable def zero : Balance := ⟨0,0,0,0⟩

noncomputable def delta (x y m : Segment) : Balance :=
  ⟨(x.a-y.b)*m.a/8796093022208, ((y.b-x.a)*m.b+8796093022207)/8796093022208,
    ((x.b-y.a)*m.b+8796093022207)/8796093022208, (y.a-x.b)*m.a/8796093022208⟩

theorem plus_eq (p q : Balance) : (p.plus q).put = p.put + q.put := by
  change (p.plus q).put = I.mk (p.put.lo + q.put.lo) (p.put.hi + q.put.hi)
  simp only [plus,put,Nat.cast_add]
  congr 1 <;> ring

private theorem low (x y : ℕ) (m : Segment) :
    (((x-y)*m.a/8796093022208 : ℕ) : ℤ) -
        ((((y-x)*m.b+8796093022207)/8796093022208 : ℕ) : ℤ) =
      min (down (((x:ℤ)-y)*m.a)) (down (((x:ℤ)-y)*m.b)) := by
  have h : (m.a:ℤ) ≤ m.b := by exact_mod_cast m.ordered
  rcases le_total y x with ord | ord
  · have a : (0:ℤ) ≤ (x:ℤ)-y := by omega
    rw [min_eq_left (Segment.lower_mono (mul_le_mul_of_nonneg_left h a))]
    simp only [Nat.sub_eq_zero_of_le ord,Int.natCast_ediv,Nat.cast_mul,Nat.cast_add,
      Nat.cast_ofNat,Nat.cast_sub ord,down,unit,Nat.cast_zero,zero_mul]
    omega
  · have a : (x:ℤ)-y ≤ 0 := by omega
    rw [min_eq_right (Segment.lower_mono (mul_le_mul_of_nonpos_left h a))]
    simp only [Nat.sub_eq_zero_of_le ord,Int.natCast_ediv,Nat.cast_mul,Nat.cast_add,
      Nat.cast_ofNat,Nat.cast_sub ord,down,unit,Nat.cast_zero,zero_mul]
    rw [show ((y:ℤ)-x)*m.b = -(((x:ℤ)-y)*m.b) by ring]
    omega

private theorem high (x y : ℕ) (m : Segment) :
    ((((x-y)*m.b+8796093022207)/8796093022208 : ℕ) : ℤ) -
        (((y-x)*m.a/8796093022208 : ℕ) : ℤ) =
      max (up (((x:ℤ)-y)*m.a)) (up (((x:ℤ)-y)*m.b)) := by
  rw [← neg_sub,low y x m]
  simp only [up,← neg_mul,neg_sub]
  omega

theorem delta_eq (x y m : Segment) :
    (delta x y m).put = (x.put-y.put)*m.put := by
  let A := (x.a:ℤ)-y.b
  let B := (x.b:ℤ)-y.a
  have h : A ≤ B := sub_le_sub (by exact_mod_cast x.ordered) (by exact_mod_cast y.ordered)
  have l := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg m.a)
  have u := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg m.b)
  have k := min_le_min (Segment.lower_mono l) (Segment.lower_mono u)
  have j := max_le_max (Segment.upper_mono l) (Segment.upper_mono u)
  change (delta x y m).put = I.hull (I.mulSide A m.put) (I.mulSide B m.put)
  simp only [I.hull,I.mulSide,I.mulPt,Segment.put,min_eq_left k,max_eq_right j]
  exact congrArg₂ I.mk (low x.a y.b m) (high x.b y.a m)

end Balance
end CQC.Cover.Vertical.Horizontal.Fast
#print axioms CQC.Cover.Vertical.Horizontal.Fast.Balance.plus_eq
#print axioms CQC.Cover.Vertical.Horizontal.Fast.Balance.delta_eq
