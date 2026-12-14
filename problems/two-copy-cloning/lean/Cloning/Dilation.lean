import Cloning.Probability
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Finite Kraus families and the reversible game

A rectangular matrix has row index (first output, second output, Kraus index).
The column is the input basis label. The Kraus completeness equation is exactly
the isometry condition on the stacked matrix. Fix a common number of Kraus
operators on each side, allowing zero operators. -/

namespace Cloning.Game
open scoped ComplexOrder Kronecker
open Matrix
noncomputable section

section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

private def columnIsometry (A : Matrix J I ℂ) (hA : Aᴴ * A = 1) :
    EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ J :=
  (toEuclideanLin A).isometryOfInner (by
    intro x y
    let a := WithLp.equiv 2 (I → ℂ)
    suffices ∀ u v : I → ℂ,
        inner (𝕜 := ℂ) (toEuclideanLin A (a.symm u)) (toEuclideanLin A (a.symm v)) =
          inner (𝕜 := ℂ) (a.symm u) (a.symm v) from this (a x) (a y)
    intro u v
    unfold a
    rw [toEuclideanLin_apply_piLp_equiv_symm, toEuclideanLin_apply_piLp_equiv_symm,
      EuclideanSpace.inner_piLp_equiv_symm, EuclideanSpace.inner_piLp_equiv_symm,
      dotProduct_comm, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hA, one_mulVec,
      dotProduct_comm])

private theorem preservesColumns (U : Mat I) (T : EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ I)
    (h : toEuclideanLin U = T.toLinearMap) : Uᴴ * U = 1 := by
  let e := (WithLp.equiv 2 (I → ℂ)).symm
  have action (i : I) : T (e ((1 : Mat I)ᵀ i)) = e (Uᵀ i) := by
    change T.toLinearMap _ = _
    rw [← h]
    unfold e
    rw [toEuclideanLin_apply_piLp_equiv_symm]
    congr 1
    exact congrArg (fun M : Mat I => Mᵀ i) (Matrix.mul_one U)
  ext i j
  have z := T.inner_map_map (e ((1 : Mat I)ᵀ i)) (e ((1 : Mat I)ᵀ j))
  rw [action, action] at z
  unfold e at z
  rw [inner_matrix_col_col, inner_matrix_col_col, conjTranspose_one, Matrix.one_mul] at z
  exact z

/-- Both isometries have exactly the same input and output spaces. The
unitary takes the whole first embedded input to the second, column by column. -/
theorem extendColumns [DecidableEq J] (P A : Matrix J I ℂ) (hP : Pᴴ * P = 1)
    (hA : Aᴴ * A = 1) : ∃ U : Mat J, reversible U ∧ U * P = A := by
  let f := columnIsometry P hP
  let g := columnIsometry A hA
  let H := g.comp f.equivRange.symm.toLinearIsometry
  let T := H.extend
  have ht (x : EuclideanSpace ℂ I) : T (f x) = g x := by
    change H.extend (f.equivRange x : EuclideanSpace ℂ J) = g x
    rw [LinearIsometry.extend_apply]
    change g (f.equivRange.symm (f.equivRange x)) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  let U := toEuclideanLin.symm T.toLinearMap
  have hu : toEuclideanLin U = T.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have h := preservesColumns U T hu
  refine ⟨U, ⟨Matrix.mul_eq_one_comm.mp h, h⟩, ?_⟩
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  have hh : toEuclideanLin U (toEuclideanLin P x) = toEuclideanLin A x := by
    rw [hu]
    exact ht x
  simpa only [toEuclideanLin_apply, Equiv.apply_symm_apply, mulVec_mulVec] using hh

end

section
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- A change of local input spaces preserves positivity and trace one. -/
theorem embeddedDensity [DecidableEq I] (V : Matrix J I ℂ) (hV : Vᴴ * V = 1)
    {d : Mat I} (hd : density d) : density (V * d * Vᴴ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul, hd.1.1,
      Matrix.mul_assoc]
  · intro z
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    simpa only [star_mulVec, conjTranspose_conjTranspose] using hd.1.2 (Vᴴ *ᵥ z)
  · rw [trace_mul_cycle, hV, Matrix.one_mul, hd.2]

omit [Fintype I] [Fintype J] in
private lemma twoIsometries [DecidableEq I] [DecidableEq J]
    (A : Matrix K I ℂ) (B : Matrix L J ℂ) (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 := by
  have h : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [mul_comm]
  rw [h, ← mul_kronecker_mul, ha, hb, one_kronecker_one]

/-- Stinespring matrix of two local maps with the referee untouched. -/
def applyLocal {n m : ℕ} (A : Matrix (Player n) I ℂ) (B : Matrix (Player m) J ℂ) :
    Matrix (World n m) (X × I × J) ℂ :=
  (1 : Mat X) ⊗ₖ (A ⊗ₖ B)

theorem stackBoth {n m : ℕ} (A : Mat (Player n)) (B : Mat (Player m)) :
    applyLocal A B = both A B := by
  ext i j
  simp [applyLocal, both, Matrix.one_apply, mul_assoc]

omit [Fintype I] [Fintype J] in
theorem stackProduct {n m : ℕ} (U : Mat (Player n)) (W : Mat (Player m))
    (A : Matrix (Player n) I ℂ) (B : Matrix (Player m) J ℂ) :
    both U W * applyLocal A B = applyLocal (U * A) (W * B) := by
  rw [← stackBoth]
  unfold applyLocal
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]

/-- The check contains identity matrices on both Kraus indices, so its
trace sums the separate Kraus outcomes. -/
def channelScore {n m : ℕ} (d : Mat (X × I × J)) (A : X → Matrix (Player n) I ℂ)
    (B : X → Matrix (Player m) J ℂ) : ℝ :=
  (1/4 : ℝ) * ∑ x, (Matrix.trace (show Mat (World n m) from
    ((check (n := n) (m := m) x * applyLocal (A x) (B x)) * d) * (applyLocal (A x) (B x))ᴴ)).re

/-- Use one embedding at all four challenges. The embedding may depend on
the families of maps and does not depend on the realized challenge. -/
theorem dilateScore [DecidableEq I] [DecidableEq J] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (d : Mat (X × I × J)) (A : X → Matrix (Player n) I ℂ) (B : X → Matrix (Player m) J ℂ)
    (hd : density d) (ha : ∀ x, (A x)ᴴ * A x = 1) (hb : ∀ x, (B x)ᴴ * B x = 1) :
    channelScore d A B ∈ attainable := by
  let o : X := (0,0)
  choose U hu ha' using fun x => extendColumns _ _ (ha o) (ha x)
  choose V hv hb' using fun x => extendColumns _ _ (hb o) (hb x)
  let E := applyLocal (A o) (B o)
  have hE : Eᴴ * E = 1 :=
    twoIsometries (1 : Mat X) _ (by simp) (twoIsometries _ _ (ha o) (hb o))
  refine ⟨n,m,hn,hm,E*d*Eᴴ,U,V,embeddedDensity _ hE hd,hu,hv,?_⟩
  unfold channelScore score
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  have h : both (U x) (V x) * E = applyLocal (A x) (B x) := by
    unfold E
    rw [stackProduct, ha', hb']
  rw [← h, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end

/-- A finite Kraus representation with arbitrary input index sets. On each
side, n or m is a single bound on the number of Kraus operators. -/
def channelAttainable : Set ℝ :=
  {p | ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J)
      (n m : ℕ), 0 < n ∧ 0 < m ∧
      ∃ (d : Mat (X × I × J)) (A : X → Matrix (Player n) I ℂ)
        (B : X → Matrix (Player m) J ℂ), density d ∧ (∀ x, (A x)ᴴ * A x = 1) ∧
        (∀ x, (B x)ᴴ * B x = 1) ∧ p = channelScore d A B}

theorem channelScores : channelAttainable = attainable := by
  ext p
  constructor
  · rintro ⟨I,J,fi,fj,ei,ej,n,m,hn,hm,d,A,B,hd,ha,hb,rfl⟩
    exact dilateScore hn hm d A B hd ha hb
  · rintro ⟨n,m,hn,hm,d,A,B,hd,ha,hb,rfl⟩
    refine ⟨Player n,Player m,inferInstance,inferInstance,inferInstance,inferInstance,
      n,m,hn,hm,d,A,B,hd,fun x => (ha x).2,fun x => (hb x).2,?_⟩
    simp only [channelScore,stackBoth,score]

end
end Cloning.Game
