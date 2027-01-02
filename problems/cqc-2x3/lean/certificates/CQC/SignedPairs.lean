import CQC.DyadicEliminate

/-! Natural-number reductions of the signed arithmetic used in a Schur pivot.
A pair represents the difference of its two fields. Neither a machine-word
bound nor a normal-form invariant is required. -/
namespace CQC.Cover.Elimination.Natural

structure Pair where
  pos : ℕ
  neg : ℕ

namespace Pair

noncomputable def val (x : Pair) : ℤ := (x.pos : ℤ) - (x.neg : ℤ)

noncomputable def ofInt : ℤ → Pair := fun a => Int.casesOn (motive := fun _ => Pair) a (fun n => ⟨n,0⟩) (fun n => ⟨0,n+1⟩)

noncomputable def opp (x : Pair) : Pair := ⟨x.neg,x.pos⟩

noncomputable def sub (x y : Pair) : Pair := ⟨x.pos+y.neg,x.neg+y.pos⟩

noncomputable def mul (x y : Pair) : Pair :=
  ⟨x.pos*y.pos+x.neg*y.neg,x.pos*y.neg+x.neg*y.pos⟩

noncomputable def byNat (x : Pair) (n : ℕ) : Pair := ⟨x.pos*n,x.neg*n⟩

noncomputable def leb (x y : Pair) : Bool := Nat.ble (x.pos+y.neg) (y.pos+x.neg)

noncomputable def low (x y : Pair) : Pair := if x.leb y then x else y
noncomputable def high (x y : Pair) : Pair := if x.leb y then y else x

/-- Euclidean floor division, including the specified value at zero. -/
noncomputable def floorNat (x : Pair) (d : ℕ) : Pair :=
  if Nat.ble x.neg x.pos then ⟨(x.pos-x.neg)/d,0⟩
  else if d == 0 then ⟨0,0⟩ else ⟨0,(x.neg-x.pos-1)/d+1⟩

noncomputable def floor (x y : Pair) : Pair :=
  if Nat.ble y.neg y.pos then floorNat x (y.pos-y.neg)
  else (floorNat x (y.neg-y.pos)).opp

theorem val_ofInt (x : ℤ) : val (ofInt x) = x := by
  cases x with
  | ofNat n => change (n : ℤ) - ↑(0:ℕ) = n; omega
  | negSucc n => change (↑(0 : ℕ) : ℤ) - ↑(n+1) = Int.negSucc n; omega

theorem val_opp (x : Pair) : x.opp.val = -x.val := by
  simp only [val,opp]
  omega

theorem val_sub (x y : Pair) : (x.sub y).val = x.val - y.val := by
  simp only [val,sub]
  omega

theorem val_mul (x y : Pair) : (x.mul y).val = x.val * y.val := by
  simp only [val,mul,Int.natCast_add,Int.natCast_mul]
  ring

theorem val_byNat (x : Pair) (n : ℕ) : (x.byNat n).val = x.val * n := by
  simp only [val,byNat,Int.natCast_mul,sub_mul]

theorem leb_iff (x y : Pair) : x.leb y = true ↔ x.val ≤ y.val := by
  simp only [leb,val,Nat.ble_eq]
  omega

theorem val_low (x y : Pair) : (x.low y).val = min x.val y.val := by
  simp only [low,leb_iff, min_def]
  split <;> rfl

theorem val_high (x y : Pair) : (x.high y).val = max x.val y.val := by
  simp only [high,leb_iff, max_def]
  split <;> rfl

theorem val_floorNat (x : Pair) (d : ℕ) :
    (x.floorNat d).val = x.val / (d : ℤ) := by
  simp only [floorNat,Nat.ble_eq]
  split
  next h =>
    change (↑((x.pos-x.neg)/d) : ℤ) - ↑(0 : ℕ) = x.val / (d : ℤ)
    rw [Int.ofNat_ediv,val,Int.ofNat_sub h]
    omega
  next h =>
    cases d with
    | zero => simp [val]
    | succ k =>
      have e : x.val = Int.negSucc (x.neg-x.pos-1) := by unfold val; omega
      change (↑(0 : ℕ) : ℤ) - ↑((x.neg-x.pos-1)/(k+1)+1) = x.val / ↑(k+1)
      rw [e, Int.negSucc_ediv_ofNat_succ, Int.natCast_zero, zero_sub]
      rfl

theorem val_floor (x y : Pair) : (x.floor y).val = x.val / y.val := by
  simp only [floor,Nat.ble_eq]
  split
  next h =>
    rw [val_floorNat,Int.ofNat_sub h]
    rfl
  next h =>
    have e : y.val = -(↑(y.neg-y.pos) : ℤ) := by unfold val; omega
    rw [val_opp,val_floorNat,e,Int.ediv_neg]

end Pair
end CQC.Cover.Elimination.Natural

#print axioms CQC.Cover.Elimination.Natural.Pair.val_ofInt
#print axioms CQC.Cover.Elimination.Natural.Pair.val_floorNat
#print axioms CQC.Cover.Elimination.Natural.Pair.val_floor
#print axioms CQC.Cover.Elimination.Natural.Pair.val_low
#print axioms CQC.Cover.Elimination.Natural.Pair.val_high
