import CQC.CoverInertia

/-! Invariance of the positive eigenvalue count under invertible complex congruences. -/

noncomputable section
namespace CQC.Cover.Pencil
open Matrix Finset CQC.Cover.Physical
open scoped Matrix ComplexOrder ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- We use a real-valued counting function for subsequent integration. -/
def count (M : Mat ι) : ℝ := if h : M.IsHermitian then number h.eigenvalues else 0

theorem congruent_le {M N : Mat ι} (hM : M.IsHermitian) (hN : N.IsHermitian)
    (P : Mat ι) (e : Pᴴ*M*P = N) : count N ≤ count M := by
  let U : Mat ι := hM.eigenvectorUnitary
  let V : Mat ι := hN.eigenvectorUnitary
  let F := Uᴴ*P*V
  have r : U * Uᴴ = 1 := onto hM.eigenvectorUnitary
  have a : Uᴴ*M*U = diagR hM.eigenvalues := canonical hM
  have b : Vᴴ*N*V = diagR hN.eigenvalues := canonical hN
  have d : Fᴴ * diagR hM.eigenvalues * F = diagR hN.eigenvalues := by
    rw [← a,← b,← e]
    simp only [F,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,r,Matrix.one_mul,← Matrix.mul_assoc U Uᴴ,r,Matrix.one_mul]
  rw [count,count,dif_pos hM,dif_pos hN]
  exact Nat.cast_le.mpr (compare F d)

theorem congruent {M N : Mat ι} (hM : M.IsHermitian) (hN : N.IsHermitian)
    {P R : Mat ι} (he : P*R = 1) (e : Pᴴ*M*P = N) : count N = count M := by
  apply le_antisymm (congruent_le hM hN P e)
  apply congruent_le hN hM R
  rw [← e,← Matrix.mul_assoc,← Matrix.mul_assoc,← conjTranspose_mul,he,conjTranspose_one,Matrix.one_mul,
    Matrix.mul_assoc,he,Matrix.mul_one]

omit [DecidableEq ι] in
theorem number_sum (a : ι → ℝ) : (number a : ℝ) = ∑ i, if 0 < a i then 1 else 0 := by
  simp only [number,Pos,Fintype.card_subtype,Finset.sum_boole]

theorem count_sum {M : Mat ι} {l : ι → ℝ} {U : Frame ι} (hm : M.IsHermitian)
    (e : Resolves M U l) : count M = ∑ i, if 0 < l i then 1 else 0 := by
  rw [count,dif_pos hm,number_sum]
  exact spectral_sum (canonical hm) e (fun v => if 0 < v then 1 else 0)

theorem count_nonneg (M : Mat ι) : 0 ≤ count M := by
  unfold count
  split <;> positivity

theorem shift_resolves {M : Mat ι} {U : Frame ι} {l : ι → ℝ}
    (e : Resolves M U l) (t : ℝ) :
    Resolves (M - t • (1 : Mat ι)) U (fun i => l i - t) := by
  unfold Resolves at e ⊢
  rw [Matrix.mul_sub,Matrix.sub_mul,e,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,isometry]
  ext i j : 1
  by_cases h : i = j
  · subst j
    simp [diagR,Complex.real_smul]
  simp [diagR,diagonal_apply,one_apply,h]

omit [Fintype ι] [DecidableEq ι] in
theorem herm_shift {M N : Mat ι} (hm : M.IsHermitian) (hn : N.IsHermitian) (t : ℝ) :
    (M - t • N).IsHermitian := by
  apply hm.sub
  exact (show (t • N)ᴴ = t • N by rw [conjTranspose_smul,star_trivial,hn.eq])

theorem count_shift {M : Mat ι} (hm : M.IsHermitian) (t : ℝ) :
    count (M - t • (1 : Mat ι)) =
      ∑ i, if t < hm.eigenvalues i then 1 else 0 := by
  rw [count_sum (herm_shift hm isHermitian_one t) (shift_resolves (canonical hm) t)]
  simp only [sub_pos]

end CQC.Cover.Pencil
