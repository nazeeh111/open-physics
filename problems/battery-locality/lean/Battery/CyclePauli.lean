import Battery.WitnessTerms

/-!
# Complete graph with a choice of one distinct incident edge per vertex

On the selected edge choose the Pauli of the *other* endpoint. The resulting
single-qubit involution anticommutes with exactly its own star. Later we choose
successive edges of a cycle, so this works for both odd and even orders.
-/

noncomputable section

namespace Battery.Cycle

open Finset Matrix
open Witness (Edge Aux signed signed_star signed_square signed_apply signed_mul
  zBit zBit_star zBit_sq zBit_not edgeZ zEdges zEdges_star zEdges_sq zEdges_toggle
  toggle toggle_comm toggle_twice)

variable {ι : Type} [LinearOrder ι]

abbrev Mat (ι : Type) [LinearOrder ι] := Matrix (Aux ι) (Aux ι) ℂ

structure Assignment (ι : Type) [LinearOrder ι] where
  edge : ι → Edge ι
  incident : ∀ i, (edge i).val.1 = i ∨ (edge i).val.2 = i
  distinct : Function.Injective edge

def change (p : Edge ι) (x : Aux ι) : Aux ι :=
  fun q => if q = p then !(x q) else x q

theorem change_twice (p : Edge ι) : Function.Involutive (change p) := by
  intro x
  funext q
  by_cases h : q = p <;> simp [change, h]

theorem change_pair (p q : Edge ι) (x : Aux ι) :
    change p (change q x) = change q (change p x) := by
  funext a
  unfold change
  split_ifs <;> rfl

theorem change_toggle (p : Edge ι) (i : ι) (x : Aux ι) :
    change p (toggle i x) = toggle i (change p x) := by
  funext a
  simp only [change, toggle]
  split_ifs <;> rfl

variable [Fintype ι]

def P (i : ι) : Mat ι := signed (toggle i) (zEdges i)
def X (p : Edge ι) : Mat ι := signed (change p) (fun _ => 1)
def Z (p : Edge ι) : Mat ι := signed id (fun x => zBit (x p))

theorem P_star (i : ι) : star (P i) = P i :=
  signed_star _ _ (toggle_twice i) (fun x => by simp [zEdges_toggle]) (zEdges_star i)

theorem P_square (i : ι) : P i * P i = 1 :=
  signed_square _ _ (toggle_twice i) (fun x => by simp [zEdges_toggle]) (zEdges_sq i)

theorem P_anti_lt (i j : ι) (h : i < j) : P i * P j = -(P j * P i) := by
  ext x y
  unfold P
  rw [Matrix.neg_apply, signed_mul, signed_mul, signed_apply, signed_apply, toggle_comm i j]
  by_cases e : y = toggle j (toggle i x) <;>
    simp [e, zEdges_toggle, h, not_lt.mpr h.le, mul_comm]

theorem P_anti (i j : ι) (h : i ≠ j) : P i * P j = -(P j * P i) := by
  rcases lt_or_gt_of_ne h with h' | h'
  · exact P_anti_lt i j h'
  · rw [P_anti_lt j i h', neg_neg]

theorem zEdges_change (i : ι) (p : Edge ι) (x : Aux ι) :
    zEdges i (change p x) = if p.val.2 = i then -zEdges i x else zEdges i x := by
  rcases p with ⟨⟨a,b⟩, hab⟩
  change a < b at hab
  let p : Edge ι := ⟨(a,b), hab⟩
  have he : (∏ j ∈ univ.erase a, edgeZ i (change p x) j) =
      ∏ j ∈ univ.erase a, edgeZ i x j := by
    refine prod_congr rfl fun j hj => ?_
    have hja := (mem_erase.mp hj).1
    by_cases h : j < i <;> simp [edgeZ, change, p, h, hja]
  change zEdges i (change p x) = if b = i then -zEdges i x else zEdges i x
  unfold zEdges
  rw [← mul_prod_erase _ (edgeZ i (change p x)) (mem_univ a),
    ← mul_prod_erase _ (edgeZ i x) (mem_univ a), he]
  by_cases h : b = i
  · subst i
    simp [edgeZ, change, p, hab]
  · by_cases ha : a < i <;> simp [edgeZ, change, p, ha, h, Ne.symm h]

theorem X_star (p : Edge ι) : star (X p) = X p :=
  signed_star _ _ (change_twice p) (fun _ => rfl) (fun _ => star_one _)

theorem Z_star (p : Edge ι) : star (Z p) = Z p :=
  signed_star _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => zBit_star _)

theorem X_square (p : Edge ι) : X p * X p = 1 :=
  signed_square _ _ (change_twice p) (fun _ => rfl) (fun _ => one_mul _)

theorem Z_square (p : Edge ι) : Z p * Z p = 1 :=
  signed_square _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => zBit_sq _)

theorem XX (p q : Edge ι) : X p * X q = X q * X p := by
  ext x y
  rw [X, X, signed_mul, signed_mul, signed_apply, signed_apply, change_pair]

theorem ZZ (p q : Edge ι) : Z p * Z q = Z q * Z p := by
  ext x y
  rw [Z, Z, signed_mul, signed_mul, signed_apply, signed_apply]
  by_cases h : y = x <;> simp [h, mul_comm]

theorem ZX (p q : Edge ι) (h : p ≠ q) : Z p * X q = X q * Z p := by
  ext x y
  rw [Z, X, signed_mul, signed_mul, signed_apply, signed_apply]
  by_cases he : y = change q x <;> simp [he, show change q x p = x p from if_neg h]

theorem PX (i : ι) (p : Edge ι) :
    P i * X p = if p.val.2 = i then -(X p * P i) else X p * P i := by
  ext x y
  by_cases h : p.val.2 = i <;>
    simp only [h, ↓reduceIte, Matrix.neg_apply, P, X, signed_mul, signed_apply,
      change_toggle, zEdges_change] <;>
    by_cases he : y = toggle i (change p x) <;> simp [he, h]

theorem PZ (i : ι) (p : Edge ι) :
    P i * Z p = if p.val.1 = i then -(Z p * P i) else Z p * P i := by
  ext x y
  by_cases h : p.val.1 = i <;>
    simp only [h, ↓reduceIte, Matrix.neg_apply, P, Z, signed_mul, signed_apply,
      id_eq] <;>
    by_cases he : y = toggle i x <;> simp [he, toggle, h, mul_comm]

variable (u : Assignment ι)

def D (i : ι) : Mat ι :=
  if (u.edge i).val.1 = i then Z (u.edge i) else X (u.edge i)

theorem D_star (i : ι) : star (D u i) = D u i := by
  unfold D
  split
  · exact Z_star _
  · exact X_star _

theorem D_square (i : ι) : D u i * D u i = 1 := by
  unfold D
  split
  · exact Z_square _
  · exact X_square _

theorem DD (i j : ι) (h : i ≠ j) : D u i * D u j = D u j * D u i := by
  have hn := u.distinct.ne h
  unfold D
  split_ifs
  · exact ZZ _ _
  · exact ZX _ _ hn
  · exact (ZX _ _ hn.symm).symm
  · exact XX _ _

theorem PD (i j : ι) :
    P i * D u j = if j = i then -(D u j * P i) else D u j * P i := by
  unfold D
  split
  · rename_i h
    rw [PZ, h]
  · rename_i h
    rw [PX, (u.incident j).resolve_left h]

theorem DP (i : ι) : D u i * P i = -(P i * D u i) := by
  rw [PD, if_pos rfl, neg_neg]

theorem DP_ne (i j : ι) (h : i ≠ j) : D u i * P j = P j * D u i := by
  rw [PD, if_neg h]

/-- The sign convention lets the matched product act as +i on a common vector. -/
def T (i : ι) : Mat ι := (-Complex.I) • (P i * D u i)

theorem T_star (i : ι) : star (T u i) = T u i := by
  rw [T, star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
    Matrix.star_mul, D_star, P_star, DP, neg_smul, smul_neg]

theorem T_square (i : ι) : T u i * T u i = 1 := by
  have h : (P i * D u i) * (P i * D u i) = -(1 : Mat ι) := by
    rw [← mul_assoc, mul_assoc (P i), DP, mul_neg, ← mul_assoc, P_square,
      one_mul, neg_mul, D_square]
  rw [T, smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul_neg, Complex.I_mul_I,
    h, neg_smul, one_smul, neg_neg]

theorem T_anti (i j : ι) (h : i ≠ j) : T u i * T u j = -(T u j * T u i) := by
  have ha : (P i * D u i) * (P j * D u j) = -((P j * D u j) * (P i * D u i)) := by
    rw [← mul_assoc, mul_assoc (P i), DP_ne u i j h, ← mul_assoc, P_anti i j h,
      neg_mul, neg_mul, mul_assoc (P j * P i), DD u i j h]
    rw [← mul_assoc (P j * D u j), mul_assoc (P j) (D u j), DP_ne u j i h.symm]
    simp only [mul_assoc]
  rw [T, T, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, ha,
    smul_neg, smul_neg]

end Battery.Cycle
