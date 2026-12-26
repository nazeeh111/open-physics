import CQC.TestLoss
import CQC.TestEnergy
import CQC.AxisCross

/-! Measurement of a binary ensemble. We use subnormalized states for
the two rows and retain the uncentered second moments on both sides.
The common square of the mean cancels exactly. -/
noncomputable section
namespace CQC.Testing
open Matrix Finset CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem diagonal_sub (D : Frame ι) (P T : Mat ι) :
    diagonalize D (P-T) = diagonalize D P - diagonalize D T := by
  rw [sub_eq_add_neg,diagonal_add,diagonal_neg,sub_eq_add_neg]

theorem diagonal_entropy (D : Frame ι) (M : Mat ι) :
    vonNeumann (diagonalize D M) = bits (observed D M) :=
  entropy_eq (diag_hermitian _) (resolves_diagonal _)

theorem diagonal_trace (D : Frame ι) (M : Mat ι) :
    (trace (diagonalize D M)).re = (trace M).re := by
  rw [diagonalize,← resolved_trace (resolves_diagonal (observed D M)),observed_total]

theorem readout_loss [Nonempty ι] (D : Frame ι) {P T : Mat ι}
    (hp : P.PosDef) (ht : T.PosDef) :
    quadratic (P+T) (P-T) - (∑ i, (observed D (P-T) i)^2/observed D (P+T) i) ≤
      2*Real.log 2 * (vonNeumann (P+T) - vonNeumann P - vonNeumann T -
        bits (observed D (P+T)) + bits (observed D P) + bits (observed D T)) := by
  obtain ⟨a,b⟩ := pair_positive hp ht
  have h := measured_loss D (hp.add ht) a b (hp.isHermitian.sub ht.isHermitian)
    (canonical (hp.add ht).isHermitian)
  rw [diagonal_add,diagonal_sub,loss_pair (diagonal_pd D hp).isHermitian
    (diagonal_pd D ht).isHermitian,loss_pair hp.isHermitian ht.isHermitian,
    ← diagonal_add,← diagonal_sub,diagonal_entropy,diagonal_entropy,diagonal_entropy,
    diagonal_trace] at h
  have he : Fisher.energy (observed D (P+T)) (coordinates 1 (diagonalize D (P-T))) =
      ∑ i, (observed D (P-T) i)^2/observed D (P+T) i := diagonal_energy _ _
  rw [he] at h
  rw [quadratic,dif_pos (hp.add ht).isHermitian]
  linarith only [h]

end CQC.Testing

namespace CQC.Cover.Physical
open Matrix Finset CQC.Testing CQC.Entropy CQC.Cover.Boundary
open scoped Matrix ComplexOrder

def imbalance (X : Frame A) (M : Mat AB) := condB X M 0 - condB X M 1

def fullCost (X : Frame A) (M : Mat AB) := quadratic (redB M) (imbalance X M)

def measuredCost (Q : Setting) (M : Mat AB) :=
  variance (bornTable Q M) + mean (bornTable Q M)^2

theorem redB_rows (X : Frame A) (M : Mat AB) :
    condB X M 0 + condB X M 1 = redB M := by
  simpa only [Fin.sum_univ_two] using condB_total X M

theorem condB_pd (X : Frame A) {M : Mat AB} (hm : M.PosDef) (i : A) :
    (condB X M i).PosDef := slab_pd rowsAB (basisPair ⟨X,1⟩) hm i

theorem cost_eq (Q : Setting) (M : Mat AB) :
    measuredCost Q M = ∑ j,
      (observed Q.second (imbalance Q.first M) j)^2/observed Q.second (redB M) j := by
  rw [measuredCost,variance,sub_add_cancel]
  refine sum_congr rfl fun j _ => ?_
  have ha : observed Q.second (imbalance Q.first M) j =
      observed Q.second (condB Q.first M 0) j - observed Q.second (condB Q.first M 1) j := by
    simp only [imbalance,observed,coordinates,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply,
      Complex.sub_re]
  rw [ha,condB_table Q M,condB_table Q M,← Fair.col_law Q M,secondMarg,Fin.sum_univ_two]
  rfl

theorem measured_label_loss (Q : Setting) {M : Mat AB} (hm : M.PosDef) :
    fullCost Q.first M - measuredCost Q M ≤
    2*Real.log 2 * (Fair.labelInfo Q.first M - mutualBits (bornTable Q M)) := by
  have h := readout_loss Q.second (condB_pd Q.first hm 0) (condB_pd Q.first hm 1)
  rw [redB_rows,condB_table Q M,condB_table Q M] at h
  have h1 : mutualBits (bornTable Q M) =
      bits (observed Q.first (redA M)) + bits (observed Q.second (redB M)) -
      (bits (bornTable Q M 0) + bits (bornTable Q M 1)) := by
    rw [mutualBits,information,Fair.row_law,Fair.col_law,Fin.sum_univ_two]
    unfold bits
    ring
  rw [fullCost, cost_eq,imbalance, Fair.labelInfo,h1,Fin.sum_univ_two]
  linarith only [h]

end CQC.Cover.Physical
