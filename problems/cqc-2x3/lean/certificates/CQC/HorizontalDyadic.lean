import CQC.DiskStrip

/-! Endpoint arithmetic for nonnegative dyadic intervals. Compared with
the generic four-corner product the two monotone endpoints suffice. No
rounding convention changes. Signed corrections use the original interval
arithmetic, including when an intermediate interval contains zero. -/
noncomputable section
namespace CQC.Cover.Vertical.Horizontal.Fast
open CQC.Cover.Grid CQC.Cover.Vertical.Arithmetic
set_option maxHeartbeats 2800000
set_option maxRecDepth 16384

/-- Natural endpoints at the same scale as Grid.I. -/
structure Segment where
  a : ℕ
  b : ℕ
  ordered : a ≤ b

namespace Segment

noncomputable def put (p : Segment) : I := ⟨p.a,p.b⟩
noncomputable def point (a : ℕ) : Segment := ⟨a,a,le_rfl⟩
noncomputable def plus (p q : Segment) : Segment :=
  ⟨p.a+q.a,p.b+q.b,Nat.add_le_add p.ordered q.ordered⟩

noncomputable def mul (p q : Segment) : Segment :=
  ⟨p.a*q.a / 8796093022208, (p.b*q.b+8796093022207)/8796093022208,
    Nat.div_le_div_right ((Nat.mul_le_mul p.ordered q.ordered).trans (Nat.le_add_right _ _))⟩

noncomputable def fraction (a b : ℕ) : Segment :=
  ⟨a*8796093022208/b, (a*8796093022208+(b-1))/b,
    Nat.div_le_div_right (Nat.le_add_right _ _)⟩

theorem fraction_eq (a b : ℕ) (hb : 0 < b) :
    (fraction a b).put = (ratio a b : I) := by
  change (fraction a b).put = I.rat (a:ℤ) (b:ℤ)
  simp only [I.rat,upper,lower,put,fraction,unit]
  simp only [Int.natCast_ediv, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hb,
    Nat.cast_one, Nat.cast_ofNat, neg_mul]
  have bp : (0:ℤ) < (b:ℤ) := by exact_mod_cast hb
  have e := Int.ediv_mul_le (-((a:ℤ)*8796093022208)) bp.ne'
  have e' := Int.lt_ediv_add_one_mul_self (-((a:ℤ)*8796093022208)) bp
  congr 1
  apply (Int.ediv_eq_iff_of_pos bp).mpr
  constructor <;> linarith only [e,e']

theorem plus_eq (p q : Segment) : (p.plus q).put = p.put + q.put := by
  simp only [plus,put,Nat.cast_add]
  rfl

theorem lower_mono {a b : ℤ} (h : a ≤ b) : down a ≤ down b := by
  unfold down unit
  omega

theorem upper_mono {a b : ℤ} (h : a ≤ b) : up a ≤ up b :=
  neg_le_neg (lower_mono (neg_le_neg h))

private theorem side (a : ℤ) (ha : 0 ≤ a) (q : Segment) :
    I.mulSide a q.put = ⟨down (a*q.a),up (a*q.b)⟩ := by
  have h := mul_le_mul_of_nonneg_left (show (q.a:ℤ) ≤ q.b by exact_mod_cast q.ordered) ha
  unfold I.mulSide I.hull I.mulPt put
  simp only [min_eq_left (lower_mono h),max_eq_right (upper_mono h)]

theorem mul_eq (p q : Segment) : (p.mul q).put = p.put * q.put := by
  change _ = I.hull (I.mulSide (p.a:ℤ) q.put) (I.mulSide (p.b:ℤ) q.put)
  rw [side _ (Int.natCast_nonneg _) q,side _ (Int.natCast_nonneg _) q]
  have h : (p.a:ℤ) ≤ p.b := by exact_mod_cast p.ordered
  have lo := lower_mono (mul_le_mul_of_nonneg_right h (Int.natCast_nonneg q.a))
  have hi := upper_mono (mul_le_mul_of_nonneg_right h (Int.natCast_nonneg q.b))
  simp only [I.hull,min_eq_left lo,max_eq_right hi]
  simp only [put,mul,Int.natCast_ediv,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,up,down,unit]
  congr 1
  omega

theorem point_eq (p : ℕ) : (point p).put = I.point p := rfl

end Segment

end CQC.Cover.Vertical.Horizontal.Fast

#print axioms CQC.Cover.Vertical.Horizontal.Fast.Segment.fraction_eq
#print axioms CQC.Cover.Vertical.Horizontal.Fast.Segment.plus_eq
#print axioms CQC.Cover.Vertical.Horizontal.Fast.Segment.lower_mono
#print axioms CQC.Cover.Vertical.Horizontal.Fast.Segment.upper_mono
#print axioms CQC.Cover.Vertical.Horizontal.Fast.Segment.mul_eq
#print axioms CQC.Cover.Vertical.Horizontal.Fast.Segment.point_eq
