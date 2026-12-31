import Operational

/-!
An explicit two-output extension for a noisy qubit. We evaluate its adjoint
on arbitrary product observables so both marginals follow from one identity.
-/

noncomputable section
open DepolarizingCriterion Matrix
open scoped Matrix

namespace QubitCapacity
namespace Clone

/-- The unnormalized map sending |i⟩ to |i,k⟩ + |k,i⟩. -/
def arm (k : Fin 2) : Matrix (Fin (2 * 2)) (Fin 2) ℂ :=
  Matrix.of fun r i =>
    (if finProdFinEquiv.symm r = (i, k) then 1 else 0) +
    (if finProdFinEquiv.symm r = (k, i) then 1 else 0)

lemma product_entry (X Y : Mat 2) (i j k l : Fin 2) :
    kronMat X Y (finProdFinEquiv (i,k)) (finProdFinEquiv (j,l)) =
      X i j * Y k l := by
  simp [kronMat, kronRect, Matrix.kroneckerMap_apply]

/-- The two direct contributions are traces and the two cross terms are products. -/
lemma arm_pair (X Y : Mat 2) :
    (∑ k : Fin 2, (arm k)ᴴ * kronMat X Y * arm k) =
      Y.trace • X + X.trace • Y + X * Y + Y * X := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
  simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [product_entry, arm, Matrix.of_apply, Equiv.symm_apply_apply]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two] <;> ring

def K (k : Fin 2) : Matrix (Fin (2 * 2)) (Fin 2) ℂ :=
  (Real.sqrt (1 / 6) : ℂ) • arm k

lemma pair (X Y : Mat 2) :
    (∑ k : Fin 2, (K k)ᴴ * kronMat X Y * K k) =
      (1 / 6 : ℂ) • (Y.trace • X + X.trace • Y + X * Y + Y * X) := by
  rw [← arm_pair, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [K, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

lemma left (X : Mat 2) :
    (∑ k : Fin 2, (K k)ᴴ * kronMat X (1 : Mat 2) * K k) =
      depolApply (2 / 3) X := by
  rw [pair, Matrix.mul_one, Matrix.one_mul]
  ext i j
  norm_num [depolApply, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring

lemma right (X : Mat 2) :
    (∑ k : Fin 2, (K k)ᴴ * kronMat (1 : Mat 2) X * K k) =
      depolApply (2 / 3) X := by
  rw [pair, add_comm (X.trace • (1 : Mat 2)), Matrix.one_mul, Matrix.mul_one]
  rw [← left, pair, Matrix.mul_one, Matrix.one_mul]

/-- Symmetric qubit cloner with marginal visibility 2/3. -/
def broadcast : QuantumChannel 2 (2 * 2) where
  numKraus := 2
  kraus := K
  trace_preserving := by
    have h := left (1 : Mat 2)
    have hI : kronMat (1 : Mat 2) (1 : Mat 2) = 1 := QuantumChannel.kronRect_one
    simp only [hI, Matrix.mul_one] at h
    rw [h]
    ext i j
    norm_num [depolApply, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring

end Clone

/-- Preprocess by visibility t/(2/3), then send the two symmetric outputs. -/
theorem depol_ad {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ht : t ≤ 2/3) :
    (depolChannel t h0 h1).IsAntidegradable := by
  have pos : (0 : ℝ) < 2 / 3 := by norm_num
  let pre := depolChannel (t / (2 / 3)) (div_nonneg h0 pos.le) ((div_le_one pos).mpr ht)
  have recover (X : Mat 2) :
      pre.adjoint (depolApply (2 / 3) X) = (depolChannel t h0 h1).adjoint X := by
    unfold pre
    rw [depolChannel_adjoint, depolChannel_adjoint, ← depolApply_comp t _ pos.ne']
  refine ⟨Clone.broadcast.comp pre, ?_, ?_⟩
  · intro X
    rw [QuantumChannel.adjoint_comp]
    exact congrArg pre.adjoint (Clone.left X) |>.trans (recover X)
  · intro X
    rw [QuantumChannel.adjoint_comp]
    exact congrArg pre.adjoint (Clone.right X) |>.trans (recover X)

end QubitCapacity

#print axioms QubitCapacity.depol_ad
