import CQC.LaneDigits

/-!
A biased digit represents a signed coefficient. One bit per block
suffices to select its positive part. Two copies of that part give a
packed absolute value without separately extracting ten coefficients.
-/
noncomputable section
namespace CQC.Cover.Grid.Lanes
open CQC.Cover.Packed
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

noncomputable def center := row (2^92)
noncomputable def high (x : ℕ) := slice x 92 1
noncomputable def positive (x : ℕ) := x &&& ((2^93-1)*high x)
noncomputable def magnitude (x : ℕ) :=
  positive x + positive x + center - (x + (high x <<< 93))

def Fits (x : ℕ) (a : Digits) :=
  Holds x (fun i => a i + 2^92) ∧ ∀ i, -(2:ℤ)^92 ≤ a i ∧ a i < 2^92

noncomputable def flag (z : ℤ) : ℤ := if 0 ≤ z then 1 else 0

variable {x : ℕ} {a : Digits}

theorem Fits.signs (h : Fits x a) : Holds (high x) (fun i => flag (a i)) := by
  have eq (i : Fin 21) :
      (a i+2^92)/2^92%2^1 = flag (a i) := by
    have lim := h.2 i
    unfold flag
    split <;> omega
  exact (show (fun i => (a i+2^92)/2^92%2^1) = _ from funext eq) ▸
    h.1.slice_eq (by decide : 92+1 ≤ 192)

theorem Fits.mark (h : Fits x a) :
    Holds ((2^93-1)*high x) (fun i => (2^93-1)*flag (a i)) := by
  constructor
  · rw [code_const_mul,Nat.cast_mul,h.signs.1]
    rfl
  intro i
  simp only [flag]
  split <;> decide

theorem Fits.chosen (h : Fits x a) :
    Holds (positive x) (fun i => if 0 ≤ a i then a i+2^92 else 0) := by
  have eq (i : Fin 21) :
      (((a i+2^92).toNat &&& ((2^93-1)*flag (a i)).toNat : ℕ) : ℤ) =
        if 0 ≤ a i then a i+2^92 else 0 := by
    have lim := h.2 i
    unfold flag
    split
    · have lt : (a i+2^92).toNat < 2^93 := by omega
      change (((a i+2^92).toNat &&& 2^93-1 : ℕ) : ℤ) = _
      rw [Nat.and_two_pow_sub_one_of_lt_two_pow lt,Int.toNat_of_nonneg (by omega)]
    · simp only [mul_zero,Int.toNat_zero,Nat.and_zero,Nat.cast_zero]
  exact (show (fun i => (((a i+2^92).toNat &&& ((2^93-1)*flag (a i)).toNat : ℕ) : ℤ)) = _
    from funext eq) ▸ h.1.intersect h.mark

theorem Fits.mag (h : Fits x a) : Holds (magnitude x) (fun i => |a i|) := by
  let f := fun i => if 0 ≤ a i then a i+2^92 else 0
  have pos : (positive x : ℤ) = code (2^192) f := h.chosen.1
  have offset : (center : ℤ) = code (2^192) (fun _ : Fin 21 => 2^92) :=
    (repeated (by decide : 2^92 < (2:ℕ)^192)).1
  have sum (i : Fin 21) :
      f i + f i + 2^92 - ((a i+2^92) + 2^93 * flag (a i)) = |a i| := by
    unfold f flag
    split
    · rw [abs_of_nonneg (by assumption)]
      omega
    · rw [abs_of_neg (by omega)]
      omega
  have total :
      ((positive x + positive x + center : ℕ) : ℤ) -
        ((x + (high x <<< 93) : ℕ) : ℤ) = code (2^192) (fun i => |a i|) := by
    have eq := congrArg (code (2^192)) (funext sum)
    simp only [code_sub,code_add,code_const_mul] at eq
    simp only [Nat.shiftLeft_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      pos,offset,h.1.1,h.signs.1,code_add]
    rw [mul_comm (code _ (fun i => flag (a i)))]
    exact eq
  have nonneg : 0 ≤ code (2^192) (fun i => |a i|) :=
    positive_code _ (pos_base 192) (fun i => abs_nonneg _)
  constructor
  · unfold magnitude
    rw [Int.natCast_sub (by omega)]
    exact total
  · intro i
    have lim := h.2 i
    exact ⟨abs_nonneg _,by rw [abs_lt]; constructor <;> omega⟩

noncomputable def sumBits (x : ℕ) := x % (2^192-1)

theorem Holds.total (h : Holds x a) (small : code 1 a < 2^192-1) :
    (sumBits x : ℤ) = code 1 a := by
  have eq : (2:ℤ)^192 % (2^192-1) = 1 % (2^192-1) := by decide
  have lower : 0 ≤ code 1 a := positive_code 1 (by decide) (fun i => (h.2 i).1)
  unfold sumBits
  rw [Int.natCast_emod,h.1]
  change code (2^192) a % (2^192-1) = code 1 a
  rw [code_mod eq, Int.emod_eq_of_lt lower small]

end CQC.Cover.Grid.Lanes
#print axioms CQC.Cover.Grid.Lanes.Fits.signs
#print axioms CQC.Cover.Grid.Lanes.Fits.mark
#print axioms CQC.Cover.Grid.Lanes.Fits.chosen
#print axioms CQC.Cover.Grid.Lanes.Fits.mag
#print axioms CQC.Cover.Grid.Lanes.Holds.total
