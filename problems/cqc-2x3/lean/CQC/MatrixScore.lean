import CQC.MatrixSimpson
import CQC.TestDecomposition

/-! The actual qutrit score as a trial observable. Its mean square is
the measured second moment. Subtracting the same term from the
inverse-metric bound leaves two thirds of the skew information. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset CQC.Testing
open scoped Matrix ComplexOrder

theorem likelihood_square {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Frame ι) (e : ι → ℝ) :
    likelihood D e * likelihood D e = likelihood D (fun i => e i^2) := by
  apply coordinates_injective D
  rw [coordinates_mul,likelihood,likelihood,coordinates_inFrame,coordinates_inFrame,
    diagR,diagR,diagonal_mul_diagonal]
  simp [sq]

theorem likelihood_selfadjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Frame ι) (e : ι → ℝ) : (likelihood D e).IsHermitian := by
  exact Matrix.isHermitian_mul_mul_conjTranspose _ (diag_hermitian e)

def qroot (C : Mat B) : Mat B :=
  if h : C.IsHermitian then likelihood h.eigenvectorUnitary (fun i => Real.sqrt (h.eigenvalues i))
  else 0

theorem qroot_square {C : Mat B} (h : C.PosSemidef) : qroot C * qroot C = C := by
  rw [qroot,dif_pos h.isHermitian,likelihood_square]
  simp only [Real.sq_sqrt (h.eigenvalues_nonneg _)]
  have e : coordinates h.isHermitian.eigenvectorUnitary C =
      diagR h.isHermitian.eigenvalues := canonical h.isHermitian
  rw [likelihood,← e,inFrame_coordinates]

def outcomeScore (Q : Setting) (M : Mat AB) (j : B) :=
  observed Q.second (imbalance Q.first M) j / observed Q.second (redB M) j

def readScore (Q : Setting) (M : Mat AB) := likelihood Q.second (outcomeScore Q M)

theorem score_expect (Q : Setting) (M : Mat AB) :
    expect (imbalance Q.first M) (readScore Q M) = measuredCost Q M := by
  rw [readScore,likelihood_expectation,cost_eq]
  exact sum_congr rfl fun j _ => by rw [outcomeScore,← mul_div_assoc,sq]

theorem score_second (Q : Setting) (M : Mat AB) :
    expect (redB M) (readScore Q M * readScore Q M) = measuredCost Q M := by
  rw [readScore,likelihood_square,likelihood_expectation,cost_eq]
  apply sum_congr rfl
  intro j _
  rw [outcomeScore]
  by_cases h : observed Q.second (redB M) j = 0
  · simp [h]
  field_simp
  ring

theorem label_variational (Q : Setting) {M : Mat AB} (hm : M.PosDef)
    {H : Mat B} (hh : H.IsHermitian) :
    2*expect (imbalance Q.first M) H - gamma (redB M) (qroot (redB M)) H ≤
      fullCost Q.first M := by
  have p := condB_pd Q.first hm 0
  have t := condB_pd Q.first hm 1
  have hd := p.add t
  rw [redB_rows] at hd
  obtain ⟨a,b⟩ := pair_positive p t
  rw [redB_rows] at a b
  rw [qroot,dif_pos hd.isHermitian]
  exact inverse_dual hd a b (p.isHermitian.sub t.isHermitian) (canonical hd.isHermitian) hh

theorem label_skew (Q : Setting) {M : Mat AB} (hm : M.PosDef) :
    2/3 * skew (redB M) (qroot (redB M)) (readScore Q M) ≤ labelCost Q M := by
  have h := label_variational Q hm (H := readScore Q M) (likelihood_selfadjoint _ _)
  rw [score_expect,gamma,score_second] at h
  rw [labelCost]
  linarith only [h]

end CQC.Cover.Physical.Bloch
