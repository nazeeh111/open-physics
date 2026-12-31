import Operational

/-!
Tensor two joint outputs, then exchange their middle wires. The exchange
identity holds for four arbitrary factors, so both marginals follow by
inserting identities and expanding arbitrary observables in matrix units.
-/

open DepolarizingCriterion
open scoped Matrix

namespace QubitCapacity

private lemma shuffle_entry {b d : ℕ} (Z : Mat ((b * d) * (b * d)))
    (i j : Fin ((b * b) * (d * d))) :
    (swapMidChannel b d).adjoint Z i j = Z (swapMidPerm b d i) (swapMidPerm b d j) := by
  let R : Matrix (Fin ((b * d) * (b * d))) (Fin ((b * b) * (d * d))) ℂ :=
    Matrix.of fun r c => if swapMidPerm b d c = r then 1 else 0
  change (∑ _ : Fin 1, Rᴴ * Z * R) i j = _
  rw [Fin.sum_univ_one]
  simp [R, Matrix.mul_apply, star_ite_zero, ite_mul, mul_ite]

private lemma shuffle_products {b d : ℕ} (X Y : Mat b) (U V : Mat d) :
    (swapMidChannel b d).adjoint (kronMat (kronMat X U) (kronMat Y V)) =
      kronMat (kronMat X Y) (kronMat U V) := by
  ext i j
  rw [shuffle_entry]
  simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    swapMidPerm, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  exact mul_mul_mul_comm _ _ _ _

private lemma sum_left {b d : ℕ} {ι : Type} [Fintype ι] (f : ι → Mat b) (Y : Mat d) :
    kronMat (∑ i, f i) Y = ∑ i, kronMat (f i) Y := by
  ext i j
  simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.sum_apply, Finset.sum_mul]

private lemma sum_right {b d : ℕ} {ι : Type} [Fintype ι] (X : Mat b) (f : ι → Mat d) :
    kronMat X (∑ i, f i) = ∑ i, kronMat X (f i) := by
  ext i j
  simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.sum_apply, Finset.mul_sum]

/-- A joint channel for each factor supplies a joint channel for their product. -/
theorem tensor_ad {a b c d : ℕ} {N : QuantumChannel a b} {M : QuantumChannel c d}
    (hN : N.IsAntidegradable) (hM : M.IsAntidegradable) : (N.tensor M).IsAntidegradable := by
  obtain ⟨E, EL, ER⟩ := hN
  obtain ⟨F, FL, FR⟩ := hM
  let P := (swapMidChannel b d).comp (E.tensor F)
  have action (X Y : Mat b) (U V : Mat d) :
      P.adjoint (kronMat (kronMat X U) (kronMat Y V)) =
        kronMat (E.adjoint (kronMat X Y)) (F.adjoint (kronMat U V)) := by
    unfold P
    rw [QuantumChannel.adjoint_comp, shuffle_products, QuantumChannel.adjoint_tensor_kron]
  refine ⟨P, ?_, ?_⟩
  · have left (X : Mat b) (Y : Mat d) :
        P.adjoint (kronMat (kronMat X Y) 1) = (N.tensor M).adjoint (kronMat X Y) := by
      rw [← kronMat_one (d₁ := b) (d₂ := d), action, EL, FL, QuantumChannel.adjoint_tensor_kron]
    intro Z
    rw [mat_decomp_kron Z]
    simp only [sum_left, kronMat_smul_left, QuantumChannel.adjoint_sum,
      QuantumChannel.adjoint_smul, left]
  · have right (X : Mat b) (Y : Mat d) :
        P.adjoint (kronMat 1 (kronMat X Y)) = (N.tensor M).adjoint (kronMat X Y) := by
      rw [← kronMat_one (d₁ := b) (d₂ := d), action, ER, FR, QuantumChannel.adjoint_tensor_kron]
    intro Z
    rw [mat_decomp_kron Z]
    simp only [sum_right, kronMat_smul_right, QuantumChannel.adjoint_sum,
      QuantumChannel.adjoint_smul, right]

end QubitCapacity

#print axioms QubitCapacity.tensor_ad
