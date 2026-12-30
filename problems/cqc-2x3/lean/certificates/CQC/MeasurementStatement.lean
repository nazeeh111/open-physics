import CQC.VerifiedStrip

/-!
Read the regional result in the notation of a two-setting experiment.
The definitions below use only complex matrices, finite sums and real logarithms.
The last line of the proof asks Lean to check the complete translation.
-/
noncomputable section
namespace MeasurementStatement
open Matrix
open scoped Matrix ComplexOrder Kronecker

abbrev A := Fin 2
abbrev B := Fin 3
abbrev Joint := Matrix (A × B) (A × B) ℂ

def marginalA (ρ : Joint) : Matrix A A ℂ :=
  ∑ j : B, ρ.submatrix (fun i => (i,j)) (fun i => (i,j))

def marginalB (ρ : Joint) : Matrix B B ℂ :=
  ∑ i : A, ρ.submatrix (fun j => (i,j)) (fun j => (i,j))

theorem marginal_entries (ρ : Joint) :
    (∀ i k, marginalA ρ i k = ∑ j, ρ (i,j) (k,j)) ∧
    (∀ j l, marginalB ρ j l = ∑ i, ρ (i,j) (i,l)) := by
  constructor <;> intro s t <;>
    simp only [marginalA, marginalB, Matrix.sum_apply, submatrix_apply]

theorem positiveA {ρ : Joint} (h : ρ.PosSemidef) : (marginalA ρ).PosSemidef := by
  rw [marginalA, Fin.sum_univ_three]
  exact ((h.submatrix _).add (h.submatrix _)).add (h.submatrix _)

theorem positiveB {ρ : Joint} (h : ρ.PosSemidef) : (marginalB ρ).PosSemidef := by
  rw [marginalB, Fin.sum_univ_two]
  exact (h.submatrix _).add (h.submatrix _)

/-- Columns of the local unitaries are the basis vectors. -/
def table (ρ : Joint) (U : unitaryGroup A ℂ) (V : unitaryGroup B ℂ) (i : A) (j : B) : ℝ :=
  let W := (U : Matrix A A ℂ) ⊗ₖ (V : Matrix B B ℂ)
  ((Wᴴ * ρ * W) (i,j) (i,j)).re

def bias (p : A → B → ℝ) : ℝ := |∑ j, (p 0 j - p 1 j)|

def information (p : A → B → ℝ) : ℝ :=
  ∑ i, ∑ j, if 0 < p i j then
    p i j * (Real.log (p i j / ((∑ l, p i l) * (∑ k, p k j))) / Real.log 2)
  else 0

def entropy {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (h : ρ.PosSemidef) : ℝ :=
  -(∑ i, let t := h.isHermitian.eigenvalues i
          if 0 < t then t * (Real.log t / Real.log 2) else 0)

/-- The two bias bounds suffice at every rank, with no table test as input. -/
theorem region (ρ : Joint) (h : ρ.PosSemidef) (ht : ρ.trace = 1)
    (Q₁ R₁ : unitaryGroup A ℂ) (Q₂ R₂ : unitaryGroup B ℂ)
    (ha : ∀ i j, Complex.normSq (((Q₁ : Matrix A A ℂ)ᴴ * (R₁ : Matrix A A ℂ)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq (((Q₂ : Matrix B B ℂ)ᴴ * (R₂ : Matrix B B ℂ)) i j) = 1/3)
    (hx : min (bias (table ρ Q₁ Q₂)) (bias (table ρ R₁ R₂)) ≤ 1/25)
    (hz : 21/80 ≤ max (bias (table ρ Q₁ Q₂)) (bias (table ρ R₁ R₂)))
    (hz' : max (bias (table ρ Q₁ Q₂)) (bias (table ρ R₁ R₂)) ≤ 3/10) :
    information (table ρ Q₁ Q₂) + information (table ρ R₁ R₂) ≤
      entropy (positiveA h) + entropy (positiveB h) - entropy h :=
  CQC.Cover.Support.closed_band (QA := Q₁) (RA := R₁) (QB := Q₂) (RB := R₂)
    ha hb h ht ⟨le_min (abs_nonneg _) (abs_nonneg _), hx⟩ ⟨hz, hz'⟩

end MeasurementStatement
end

#print axioms MeasurementStatement.marginal_entries
#print axioms MeasurementStatement.positiveA
#print axioms MeasurementStatement.positiveB
#print axioms MeasurementStatement.region
