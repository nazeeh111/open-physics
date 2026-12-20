import CQC.RayColumns
import CQC.RecoveryEnsemble

/-! Measured binary ensembles in spectral coordinates, at all ranks. -/

noncomputable section
namespace CQC.Ray
open CQC.Entropy CQC.Entropy.Recovery Finset
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {I J A B : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B]

def localForm (Q : OrthonormalBasis I ℂ E) (U : Fin 2 → OrthonormalBasis A ℂ E)
    (l : Fin 2 → A → ℝ) (k : I) : Form :=
  columns (fun i => root Q (U 0) (l 0) i k) (fun i => root Q (U 1) (l 1) i k)

theorem binary_gain (Q : OrthonormalBasis I ℂ E) (V : OrthonormalBasis B ℂ E)
    (U : Fin 2 → OrthonormalBasis A ℂ E) {l : Fin 2 → A → ℝ} (hl : ∀ j a, 0 ≤ l j a)
    (hV : born Q V (avgDiag V (fun j => U j) l) = secondMarg (table Q (fun j => U j) l)) :
    mutualBits (table Q (fun j => U j) l) + (gain / Real.log 2) *
      (∑ i, (localForm Q U l i).low) ≤ bits (avgDiag V (fun j => U j) l) -
        conditionalBits l := by
  have hb := holevo_gain Q V U hl hV
  apply le_trans _ hb
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (div_nonneg gain_pos.le (Real.log_nonneg (by norm_num)))
  let m := avgDiag V (fun j => U j) l
  exact sum_loss (fun j => root Q (U j) (l j)) (root Q V m)
    (fun j k => ratio (table Q (fun a => U a) l j k) (born Q V m k))

end CQC.Ray
