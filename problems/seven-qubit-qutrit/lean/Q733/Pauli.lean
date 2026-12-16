import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Seven binary sites. We use X^a Z^b without its global phase.
The columns of Pauli matrices are indexed by computational bit strings. -/

namespace Q733.Binary
noncomputable section

open Matrix Finset
open scoped Matrix

abbrev Site := Fin 7
abbrev Bit := ZMod 2
abbrev Ket := Site → Bit
abbrev Label := Ket × Ket
abbrev Op := Matrix Ket Ket ℂ

set_option maxHeartbeats 600000

theorem twice_bit : ∀ i : Bit, i+i=0 := by decide +kernel
theorem one_bit : ∀ i : Bit, i≠0 → i=1 := by decide +kernel

theorem twice (x : Ket) : x+x=0 := by
  funext i
  exact twice_bit (x i)

lemma translate (x y z : Ket) : x = y+z ↔ z = x+y := by
  constructor
  · intro h
    rw [h, add_comm y z, add_assoc, twice, add_zero]
  · intro h
    rw [h, add_comm y, add_assoc, twice, add_zero]

def sign (b : Bit) : ℂ := if b=0 then 1 else -1
@[simp] lemma sign_zero : sign 0 = 1 := if_pos rfl
@[simp] lemma sign_one : sign 1 = -1 := if_neg one_ne_zero

lemma sign_sum (a b : Bit) : sign (a+b) = sign a * sign b := by
  by_cases h : a=0
  · simp [h]
  by_cases k : b=0
  · simp [k]
  rw [one_bit a h, one_bit b k, twice_bit]
  simp

def char (x y : Ket) := sign (∑ i, x i * y i)

@[simp] lemma char_left (y : Ket) : char 0 y = 1 := by simp [char]
@[simp] lemma char_right (x : Ket) : char x 0 = 1 := by simp [char]
@[simp] lemma char_star (x y : Ket) : star (char x y) = char x y := by
  unfold char sign
  split <;> simp

lemma char_swap (x y : Ket) : char x y = char y x := by
  simp only [char, mul_comm]

lemma char_add (x y z : Ket) : char (x+y) z = char x z * char y z := by
  simp only [char, Pi.add_apply, add_mul, Finset.sum_add_distrib, sign_sum]

lemma char_add' (x y z : Ket) : char x (y+z) = char x y * char x z := by
  simp only [char, Pi.add_apply, mul_add, Finset.sum_add_distrib, sign_sum]

lemma char_sq (x y : Ket) : char x y * char x y = 1 := by
  rw [← char_add, twice, char_left]

lemma char_single (i : Site) (b : Bit) (x : Ket) :
    char (Pi.single i b) x = sign (b * x i) := by
  simp [char, Pi.single_apply, ite_mul]

lemma char_sum (x : Ket) : ∑ y, char y x = if x=0 then 128 else 0 := by
  by_cases h : x=0
  · rw [if_pos h, h]
    simp [Fintype.card_fun, ZMod.card]
  rw [if_neg h]
  obtain ⟨i,hi⟩ : ∃ i, x i≠0 := by
    by_contra hn
    apply h
    funext i
    exact by_contradiction fun hc => hn ⟨i,hc⟩
  let z : Ket := Pi.single i 1
  have hz : char z x = -1 := by
    dsimp [z]
    rw [char_single,one_mul,one_bit (x i) hi,sign_one]
  have hs : ∑ y, char (y+z) x = ∑ y, char y x :=
    Equiv.sum_comp (Equiv.addRight z) (fun y => char y x)
  simp only [char_add, hz, mul_neg, mul_one, Finset.sum_neg_distrib] at hs
  have h0 : (2:ℂ) * (∑ y, char y x) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hs.symm
  exact (mul_eq_zero.mp h0).resolve_left (by norm_num)

def W (p : Label) : Op :=
  Matrix.of fun x y => if x = y+p.1 then char p.2 y else 0

lemma entry (p : Label) (x y : Ket) :
    W p x y = if x=y+p.1 then char p.2 y else 0 := rfl

@[simp] theorem W_zero : W 0 = 1 := by
  ext x y
  simp [entry, Matrix.one_apply]

theorem product (p q : Label) :
    W p * W q = char p.2 q.1 • W (p+q) := by
  ext i j
  simp only [Matrix.mul_apply, entry, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Matrix.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add]
  rw [add_assoc,add_comm q.1 p.1, char_add',char_add]
  split <;> ring

theorem trans (p : Label) : (W p)ᵀ = char p.2 p.1 • W p := by
  ext x y
  have eq : y=x+p.1 ↔ x=y+p.1 := by
    rw [translate y x p.1, translate x y p.1, add_comm y x]
  simp only [Matrix.transpose_apply,entry,eq, Matrix.smul_apply,smul_eq_mul]
  split
  · next h =>
      rw [h,char_add',mul_comm]
  · simp

theorem adj (p : Label) : (W p)ᴴ = (W p)ᵀ := by
  ext i j
  simp only [Matrix.conjTranspose_apply,Matrix.transpose_apply,entry]
  split <;> simp

theorem unitary (p : Label) : W p * (W p)ᴴ = 1 := by
  have h : p+p=0 := Prod.ext (twice p.1) (twice p.2)
  rw [adj, trans, Matrix.mul_smul, product, h, W_zero, smul_smul, char_sq, one_smul]

def comm (p q : Label) : ℂ := char p.2 q.1 * char q.2 p.1

theorem conjugate (p q : Label) :
    W p * W q * (W p)ᴴ = comm p q • W q := by
  have h : W p * W q = comm p q • (W q * W p) := by
    rw [product, product q p, smul_smul, comm, mul_assoc, char_sq, mul_one, add_comm]
  rw [h, Matrix.smul_mul, Matrix.mul_assoc, unitary, Matrix.mul_one]

def coeff (A : Op) (p : Label) : ℂ := ∑ y, char p.2 y * A (y+p.1) y

theorem inverse (A : Op) : (∑ p, coeff A p • W p) = (128:ℂ) • A := by
  ext x y
  rw [Matrix.sum_apply,Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.smul_apply, smul_eq_mul, entry, translate x y, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [coeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (u v : Ket) :
      char v u * A (u+(x+y)) u * char v y =
      char v (u+y) * A (u+(x+y)) u := by
    rw [char_add']
    ring
  simp only [h, ← Finset.sum_mul, char_sum]
  have t (u : Ket) : u+y=0 ↔ u=y := by
    constructor
    · intro hh
      have hz := congrArg (fun z => z+y) hh
      simpa only [add_assoc,twice,add_zero,zero_add] using hz
    · intro hh
      rw [hh,twice]
  simp only [t, ite_mul,zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [add_comm y _,add_assoc,twice,add_zero]

end
end Q733.Binary
