import Cloning.Probability

/-! # Bell projectors on different recipients

The normalized Bell contractions behind the comparison of Naig and
Fenner are checked here on arbitrary finite player registers. -/
namespace Cloning.Game
open scoped ComplexOrder Kronecker
open Matrix
noncomputable section

def wire (x : Q) : Mat Site :=
  fun i j => test x i.1.1 i.1.2 i.2 j.1.1 j.1.2 j.2

def changeSite (x : Q) : Equiv.Perm Site where
  toFun i := side x i.1.1 i.1.2 i.2
  invFun i := side x i.1.1 i.1.2 i.2
  left_inv := by rintro ⟨⟨i,j⟩,k⟩; by_cases h : x = 0 <;> simp [side, h]
  right_inv := by rintro ⟨⟨i,j⟩,k⟩; by_cases h : x = 0 <;> simp [side, h]

theorem wire_proj (x : Q) : projection (wire x) := by
  have hw : wire x = half.submatrix (changeSite x) (changeSite x) := by
    ext i j
    exact (half_entry x i.1.1 i.1.2 i.2 j.1.1 j.1.2 j.2).symm
  rw [hw]
  exact move_projection (tensor_projection bell_projection projection_one) _

/-- Entries of twice the projector, computed with natural numbers. -/
def hit (x : Q) (i j : Site) : ℕ :=
  if Circuit.sel x i.1.2 i.2 = i.1.1 ∧
     j.1.2 = Circuit.sel x j.1.1 (Circuit.sel x i.2 i.1.2) ∧
     j.2 = Circuit.sel x (Circuit.sel x i.2 i.1.2) j.1.1 then 1 else 0

theorem wire_entries (x : Q) (i j : Site) :
    wire x i j = (hit x i j : ℂ) / 2 := by
  unfold wire
  rw [Circuit.test_eq]
  unfold hit
  split <;> norm_num

def across (i j : Site) : ℕ :=
  (hit 0 i ((0,0),0) * hit 1 ((0,0),0) j + hit 0 i ((0,0),1) * hit 1 ((0,0),1) j) +
  (hit 0 i ((0,1),0) * hit 1 ((0,1),0) j + hit 0 i ((0,1),1) * hit 1 ((0,1),1) j) +
  (hit 0 i ((1,0),0) * hit 1 ((1,0),0) j + hit 0 i ((1,0),1) * hit 1 ((1,0),1) j) +
  (hit 0 i ((1,1),0) * hit 1 ((1,1),0) j + hit 0 i ((1,1),1) * hit 1 ((1,1),1) j)

def back (i j : Site) : ℕ :=
  (across i ((0,0),0) * hit 0 ((0,0),0) j + across i ((0,0),1) * hit 0 ((0,0),1) j) +
  (across i ((0,1),0) * hit 0 ((0,1),0) j + across i ((0,1),1) * hit 0 ((0,1),1) j) +
  (across i ((1,0),0) * hit 0 ((1,0),0) j + across i ((1,0),1) * hit 0 ((1,0),1) j) +
  (across i ((1,1),0) * hit 0 ((1,1),0) j + across i ((1,1),1) * hit 0 ((1,1),1) j)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem back_hits : ∀ i j, back i j = hit 0 i j := by decide +kernel

lemma across_eq (i j : Site) : (wire 0 * wire 1) i j = (across i j : ℂ) / 4 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Circuit.four]
  simp only [Fin.sum_univ_two, wire_entries, across, Nat.cast_add, Nat.cast_mul]
  ring

theorem wire_product :
    wire 0 * wire 1 * wire 0 = (1/4 : ℝ) • wire 0 := by
  ext i j
  have h : (wire 0 * wire 1 * wire 0) i j = (back i j : ℂ) / 8 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Circuit.four]
    simp only [Fin.sum_univ_two, across_eq, wire_entries, back, Nat.cast_add, Nat.cast_mul]
    ring
  rw [h, back_hits, Matrix.smul_apply, wire_entries, Complex.real_smul]
  push_cast
  ring

variable {n m : ℕ}

def place (S T : Mat Site) : Mat (World n m) :=
  (S ⊗ₖ (T ⊗ₖ ((1 : Mat (Fin n)) ⊗ₖ (1 : Mat (Fin m))))).submatrix
    (layout (0,0)) (layout (0,0))

lemma place_entries (S T : Mat Site) (i j : World n m) :
    place S T i j = S ((i.1.1,i.2.1.1),i.2.2.1) ((j.1.1,j.2.1.1),j.2.2.1) *
      (T ((i.1.2,i.2.1.2.1),i.2.2.2.1) ((j.1.2,j.2.1.2.1),j.2.2.2.1) *
      ((if i.2.1.2.2 = j.2.1.2.2 then 1 else 0) *
        (if i.2.2.2.2 = j.2.2.2.2 then 1 else 0))) := by
  rcases i with ⟨⟨_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
  rcases j with ⟨⟨_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
  simp [place, layout, side, Matrix.one_apply]
  split_ifs <;> first | rfl | tauto

lemma place_check (x : X) :
    check (n := n) (m := m) x = place (wire x.1) (wire x.2) := by
  ext i j
  rw [place_entries]
  simp [check, wire, mul_assoc]

theorem place_projection {S T : Mat Site} (h : projection S) (k : projection T) :
    projection (place (n := n) (m := m) S T) :=
  move_projection (tensor_projection h (tensor_projection k
    (tensor_projection projection_one projection_one))) _

theorem place_mul (S T U V : Mat Site) :
    place (n := n) (m := m) S T * place U V = place (S * U) (T * V) := by
  unfold place
  rw [submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

lemma place_smul_left (c : ℝ) (S T : Mat Site) :
    place (n := n) (m := m) (c • S) T = c • place S T := by
  ext i j
  rw [Matrix.smul_apply, place_entries, place_entries, Matrix.smul_apply, smul_mul_assoc]

lemma place_smul_right (c : ℝ) (S T : Mat Site) :
    place (n := n) (m := m) S (c • T) = c • place S T := by
  ext i j
  rw [Matrix.smul_apply, place_entries, place_entries, Matrix.smul_apply, smul_mul_assoc,
    mul_smul_comm]

theorem endpoints_product :
    check (n := n) (m := m) (0,0) * check (1,1) * check (0,0) =
    (1/16 : ℝ) • check (0,0) := by
  rw [place_check, place_check, place_mul, place_mul, wire_product,
    place_smul_left, place_smul_right, smul_smul]
  norm_num

end
end Cloning.Game
