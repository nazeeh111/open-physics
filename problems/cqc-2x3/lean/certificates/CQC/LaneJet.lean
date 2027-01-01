import CQC.LaneArithmetic
import CQC.LaneSizes

/-!
An executable representation of a quadratic enclosure with an explicit
overflow flag. The relation Tracks makes a numerical statement only
when that flag is clear at the endpoint. Each binary operation requires
both input flags, so a failed check cannot be hidden by later steps.
-/
noncomputable section
namespace CQC.Cover.Grid.Lanes
open CQC.Cover.Packed
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

/-- The two remainder fields give the distances below and above zero.
Inputs may have nonsymmetric remainders. A multiplication always returns
a symmetric enclosure, just as Grid.J does. -/
structure Word where
  number : ℕ
  lower : ℕ
  upper : ℕ
  ok : Bool

noncomputable def Word.mag (w : Word) := max w.upper w.lower

noncomputable def Word.extract (w : Word) : J :=
  let f := fun i => (word 192 w.number i : ℤ) - 2^92
  ⟨⟨f 0,f 7,f 8,f 10,f 14,f 15,f 16,f 17,f 18,f 20⟩,⟨-(w.lower:ℤ),w.upper⟩⟩

noncomputable def Word.plus (u v : Word) : Word :=
  let z := joinAdd u.number v.number
  ⟨z,u.lower+v.lower,u.upper+v.upper,
    u.ok && v.ok && (z &&& row (2^93-1) == z)⟩

noncomputable def Word.minus (u v : Word) : Word :=
  let z := joinSub u.number v.number
  ⟨z,u.lower+v.upper,u.upper+v.lower,
    u.ok && v.ok && (z &&& row (2^93-1) == z)⟩

noncomputable def Word.discard (u v : Word) : ℕ :=
  lin u.number * sq v.number + sq u.number * (lin v.number + sq v.number) +
    size u.number * v.mag + (size v.number + v.mag) * u.mag

noncomputable def Word.times (u v : Word) : Word :=
  let t := joint u.number v.number
  let e := (u.discard v + 8796093022207) / 8796093022208 + 5
  ⟨slice t 43 93,e,e,u.ok && v.ok && (t &&& row (2^136-1) == t)⟩

noncomputable def Word.unitPoint (a : ℤ) (r : I) : Word :=
  ⟨(a+(center:ℤ)).toNat,(-r.lo).toNat,r.hi.toNat,
    decide (-(2:ℤ)^92 ≤ a ∧ a < 2^92 ∧ r.lo ≤ 0 ∧ 0 ≤ r.hi)⟩

noncomputable def Word.frac (i j : ℕ) : Word :=
  let v := I.rat i j
  Word.unitPoint v.mid (v - I.point v.mid)

noncomputable def Word.wrap (p : J) : Word :=
  let b : ℤ := 2^192
  let z := p.poly.a + b^7*first b p.poly + b^14*second b p.poly
  ⟨(z + (center:ℤ)).toNat,(-p.rem.lo).toNat,p.rem.hi.toNat,
    decide ((∀ i, -(2:ℤ)^92 ≤ digits p.poly i ∧ digits p.poly i < 2^92) ∧
      p.rem.lo ≤ 0 ∧ 0 ≤ p.rem.hi)⟩

def Accurate (p : J) (u : Word) :=
  Fits u.number (digits p.poly) ∧ p.rem.lo = -(u.lower:ℤ) ∧ p.rem.hi = (u.upper:ℤ)

def Tracks (p : J) (u : Word) := u.ok = true → Accurate p u

variable {p q : J} {u v : Word}

theorem Tracks.extract (h : Tracks p u) (valid : u.ok = true) : u.extract = p := by
  have a := h valid
  have value (i : Fin 21) : (word 192 u.number i : ℤ) - 2^92 = digits p.poly i :=
    sub_eq_of_eq_add (a.1.1.read i)
  have fields : u.extract.poly = p.poly := by
    unfold Word.extract
    dsimp only
    rw [show (word 192 u.number 0 : ℤ) - 2^92 = p.poly.a from value 0]
    rw [show (word 192 u.number 7 : ℤ) - 2^92 = p.poly.dx from value 7]
    rw [show (word 192 u.number 8 : ℤ) - 2^92 = p.poly.dy from value 8]
    rw [show (word 192 u.number 10 : ℤ) - 2^92 = p.poly.dz from value 10]
    rw [show (word 192 u.number 14 : ℤ) - 2^92 = p.poly.xx from value 14]
    rw [show (word 192 u.number 15 : ℤ) - 2^92 = p.poly.xy from value 15]
    rw [show (word 192 u.number 16 : ℤ) - 2^92 = p.poly.yy from value 16]
    rw [show (word 192 u.number 17 : ℤ) - 2^92 = p.poly.xz from value 17]
    rw [show (word 192 u.number 18 : ℤ) - 2^92 = p.poly.yz from value 18]
    rw [show (word 192 u.number 20 : ℤ) - 2^92 = p.poly.zz from value 20]
  have rem : u.extract.rem = p.rem := by
    change (⟨-(u.lower:ℤ),(u.upper:ℤ)⟩ : I) = _
    rw [← a.2.1,← a.2.2]
  exact congrArg₂ J.mk fields rem

theorem Tracks.plus (h : Tracks p u) (k : Tracks q v) :
    Tracks (p+q) (u.plus v) := by
  intro ok
  simp only [Word.plus,Bool.and_eq_true,beq_iff_eq] at ok
  have a := h ok.1.1
  have b := k ok.1.2
  refine ⟨addition a.1 b.1 ok.2,?_,?_⟩
  · change p.rem.lo + q.rem.lo = -((u.lower+v.lower:ℕ):ℤ)
    rw [a.2.1,b.2.1,Nat.cast_add,neg_add]
  · change p.rem.hi + q.rem.hi = ((u.upper+v.upper:ℕ):ℤ)
    rw [a.2.2,b.2.2,Nat.cast_add]

theorem Tracks.minus (h : Tracks p u) (k : Tracks q v) :
    Tracks (p-q) (u.minus v) := by
  intro ok
  simp only [Word.minus,Bool.and_eq_true,beq_iff_eq] at ok
  have a := h ok.1.1
  have b := k ok.1.2
  refine ⟨subtraction a.1 b.1 ok.2,?_,?_⟩
  · change p.rem.lo + -q.rem.hi = -((u.lower+v.upper:ℕ):ℤ)
    rw [a.2.1,b.2.2,Nat.cast_add,neg_add]
  · change p.rem.hi + -q.rem.lo = ((u.upper+v.lower:ℕ):ℤ)
    rw [a.2.2,b.2.1,Nat.cast_add,neg_neg]

theorem Accurate.mag (a : Accurate p u) : (u.mag:ℤ) = p.rem.mag := by
  unfold Word.mag I.mag
  rw [a.2.1,a.2.2,neg_neg]
  omega

theorem budgets (a : Accurate p u) (b : Accurate q v) :
    (u.discard v : ℤ) + 5*unit = J.error p q := by
  unfold Word.discard J.error J.loss
  simp only [Nat.cast_add,Nat.cast_mul,a.mag,b.mag,lin_eq a.1,lin_eq b.1,
    sq_eq a.1,sq_eq b.1,size_eq a.1,size_eq b.1]

theorem rounded (e : ℕ) :
    (((e+8796093022207)/8796093022208+5 : ℕ) : ℤ) = up ((e:ℤ)+5*unit) := by
  unfold up down unit
  push_cast
  omega

theorem Tracks.times (h : Tracks p u) (k : Tracks q v) :
    Tracks (p*q) (u.times v) := by
  intro ok
  simp only [Word.times,Bool.and_eq_true,beq_iff_eq] at ok
  have a := h ok.1.1
  have b := k ok.1.2
  have t := rounded (u.discard v)
  rw [budgets a b] at t
  exact ⟨multiply a.1 b.1 ok.2,congrArg Neg.neg t.symm,t.symm⟩

theorem encoded {a : Digits} (h : ∀ i, -(2:ℤ)^92 ≤ a i ∧ a i < 2^92) :
    Fits (code (2^192) a + (center:ℤ)).toNat a := by
  have bounds (i : Fin 21) : 0 ≤ a i + 2^92 ∧ a i + 2^92 < 2^192 := by
    have := h i
    omega
  refine ⟨⟨?_,bounds⟩,h⟩
  have off : (center:ℤ) = code (2^192) (fun _ : Fin 21 => 2^92) :=
    (repeated (by decide : 2^92 < (2:ℕ)^192)).1
  have pos := positive_code (2^192) (pos_base 192)
    (f := fun i => a i + 2^92) (fun i => (bounds i).1)
  rw [off,← code_add,Int.toNat_of_nonneg pos]

theorem wrapped (p : J) : Tracks p (Word.wrap p) := by
  intro ok
  simp only [Word.wrap,decide_eq_true_eq] at ok
  unfold Accurate Word.wrap
  dsimp only
  rw [← formula]
  exact ⟨encoded ok.1,by omega,by omega⟩

theorem point (a : ℤ) (r : I) :
    Tracks ⟨Quad.point a,r⟩ (Word.unitPoint a r) := by
  intro ok
  simp only [Word.unitPoint,decide_eq_true_eq] at ok
  have h (i : Fin 21) :
      -(2:ℤ)^92 ≤ digits (Quad.point a) i ∧ digits (Quad.point a) i < 2^92 := by
    fin_cases i
    · exact ⟨ok.1,ok.2.1⟩
    all_goals exact (by decide : -(2:ℤ)^92 ≤ 0 ∧ (0:ℤ) < 2^92)
  have z := encoded h
  rw [point_digits] at z
  unfold Accurate Word.unitPoint
  dsimp only
  exact ⟨z,by omega,by omega⟩

theorem fraction (i j : ℕ) :
    Tracks (CQC.Cover.Vertical.Arithmetic.ratio i j) (Word.frac i j) :=
  point _ _

end CQC.Cover.Grid.Lanes
#print axioms CQC.Cover.Grid.Lanes.Tracks.extract
#print axioms CQC.Cover.Grid.Lanes.Tracks.plus
#print axioms CQC.Cover.Grid.Lanes.Tracks.minus
#print axioms CQC.Cover.Grid.Lanes.Accurate.mag
#print axioms CQC.Cover.Grid.Lanes.budgets
#print axioms CQC.Cover.Grid.Lanes.rounded
#print axioms CQC.Cover.Grid.Lanes.Tracks.times
#print axioms CQC.Cover.Grid.Lanes.encoded
#print axioms CQC.Cover.Grid.Lanes.wrapped
#print axioms CQC.Cover.Grid.Lanes.point
#print axioms CQC.Cover.Grid.Lanes.fraction
