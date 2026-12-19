import CQC.SpectralTable

/-! Keep both Holevo quantities in the entropy square for the two
commuting local measurements. The spectral data use subnormalized
eigenvalues, including zeroes, as in CQC.Cross. -/

noncomputable section
namespace CQC.Hidden.Spectral

open CQC.Entropy CQC.Entropy.Pinch Weights
open scoped InnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {K J B : Type*} [Fintype K] [Fintype J] [Fintype B]
variable {z x y : ℝ}

/-- U diagonalizes the joint state with eigenvalues l. The other
bases resolve the qubit blocks, the other party's blocks, and the
joint grid. The last two fields specify the conditional qubit
spectra and the crossed Pauli table in terms of one Bloch law. -/
structure Blocks (U : OrthonormalBasis K ℂ E) (l : K → ℝ)
    (Q : ClosedLaw J z x y) (B : Type*) [Fintype B] where
  V : OrthonormalBasis (Fin 2 × B) ℂ E
  W : OrthonormalBasis (J × Fin 2) ℂ E
  D : OrthonormalBasis (J × Fin 2) ℂ E
  alignV : Aligned (left U V) l (left V D)
  alignW : Aligned (left U W) l (left W D)
  sameV : ∀ j i k a, ⟪V (k,a),D (j,i)⟫_ℂ ≠ 0 → i = k
  sameW : ∀ j i k a, ⟪D (j,i),W (k,a)⟫_ℂ ≠ 0 → j = k
  spec : born W U l = massPair Q.p (rad Q)
  joint : born D U l = massPair Q.p Q.v

variable {U : OrthonormalBasis K ℂ E} {l : K → ℝ} {Q : ClosedLaw J z x y}

theorem transverse (A : Blocks U l Q B) : Transverse A.V A.W A.D := by
  rintro ⟨j,i⟩ ⟨j',i'⟩ ⟨k,a⟩ ⟨s,t⟩ h₁ h₂ h₃ h₄
  rw [A.sameW _ _ _ _ h₁,A.sameW _ _ _ _ h₂,A.sameV _ _ _ _ h₃,A.sameV _ _ _ _ h₄]

def total (l : K → ℝ) (τ : B → ℝ) (z x y : ℝ) :=
  entropy (marginalA z x y)+entropy τ-entropy l

def label (A : Blocks U l Q B) (τ : B → ℝ) :=
  entropy (pair 1 x)+entropy τ-entropy (born A.V U l)

theorem grid_entropy (Q : ClosedLaw J z x y) :
    entropy (massPair Q.p Q.v) = entropy Q.p+entropy (pair 1 x)-single Q.p Q.v x := by
  rw [sum_massPair Q.mass,binary_entropy]
  simp only [single,Real.log_one]
  ring

theorem pinch (hl : ∀ i, 0 ≤ l i) (A : Blocks U l Q B) (τ : B → ℝ) :
    label A τ + chi Q - single Q.p Q.v x ≤ total l τ z x y := by
  have hs := entropy_square U A.V A.W A.D hl A.alignV A.alignW (transverse A)
  rw [A.joint,A.spec] at hs
  unfold bits at hs
  rw [← add_div,← add_div,div_le_div_iff_of_pos_right
    (Real.log_pos (by norm_num : (1:ℝ)<2)),grid_entropy Q] at hs
  unfold label total
  linarith only [hs,qubit_information Q]

variable {R : ClosedLaw J x z y}

theorem inputs (hl : ∀ i, 0 ≤ l i) (A : Blocks U l Q B)
    (D : Blocks U l R B) (τ : B → ℝ)
    (hx : Trade (single R.p R.u x) (single Q.p Q.v x) (label A τ))
    (hz : Trade (single Q.p Q.u z) (single R.p R.v z) (label D τ)) :
    Inputs Q R (total l τ z x y) (label A τ) (label D τ) := by
  refine ⟨hx,hz,pinch hl A τ,?_⟩
  have he : total l τ z x y = total l τ x z y := by
    unfold total marginalA
    rw [add_comm (z^2) (x^2)]
  rw [he]
  exact pinch hl D τ

end CQC.Hidden.Spectral
