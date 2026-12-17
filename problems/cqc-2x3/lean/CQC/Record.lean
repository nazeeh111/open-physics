import CQC.Binary

/-! CQC for states that are classical in an arbitrary qubit basis, with
unrestricted conditional states on the other side. We do not assume
complementarity on the other side. -/

noncomputable section
namespace CQC.Entropy
open Finset Set
open scoped InnerProductSpace ComplexConjugate

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]

abbrev Basis2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  OrthonormalBasis (Fin 2) ℂ E

def axis (Q L : Basis2 E) : ℝ := ‖⟪Q 0,L 0⟫_ℂ‖^2

private theorem col_sum (Q L : Basis2 E) (i : Fin 2) :
    ‖⟪Q 0,L i⟫_ℂ‖^2 + ‖⟪Q 1,L i⟫_ℂ‖^2 = 1 := by
  simpa only [Fin.sum_univ_two,L.orthonormal.1,one_pow] using Q.sum_sq_norm_inner (L i)

private theorem row_sum (Q L : Basis2 E) (i : Fin 2) :
    ‖⟪Q i,L 0⟫_ℂ‖^2 + ‖⟪Q i,L 1⟫_ℂ‖^2 = 1 := by
  rw [← inner_conj_symm (Q i) (L 0), ← inner_conj_symm (Q i) (L 1),
    RCLike.norm_conj,RCLike.norm_conj]
  exact col_sum L Q i

theorem axis_range (Q L : Basis2 E) : axis Q L ∈ Set.Icc 0 1 := by
  unfold axis
  exact ⟨sq_nonneg _, by linarith only [col_sum Q L 0,sq_nonneg ‖⟪Q 1,L 0⟫_ℂ‖]⟩

theorem complementary_axes (Q R L : Basis2 E)
    (hm : ∀ i j, ‖⟪Q i,R j⟫_ℂ‖^2 = 1/2) :
    (2*axis Q L-1)^2 + (2*axis R L-1)^2 ≤ 1 := by
  let a := ‖⟪Q 0,L 0⟫_ℂ‖
  let b := ‖⟪Q 1,L 0⟫_ℂ‖
  have g : a^2+b^2 = 1 := col_sum Q L 0
  have h (i : Fin 2) : ‖⟪R i,L 0⟫_ℂ‖^2 ≤ (a+b)^2/2 := by
    have h0 (k : Fin 2) : ‖⟪R i,Q k⟫_ℂ‖ = Real.sqrt (1/2) := by
      rw [← inner_conj_symm,RCLike.norm_conj,← hm k i,
        Real.sqrt_sq (norm_nonneg _)]
    have h1 : ‖⟪R i,L 0⟫_ℂ‖ ≤ Real.sqrt (1/2)*(a+b) := by
      rw [← Q.sum_inner_mul_inner,Fin.sum_univ_two]
      apply le_trans (norm_add_le _ _)
      rw [norm_mul,norm_mul,h0,h0,mul_add]
    calc
      _ ≤ (Real.sqrt (1/2)*(a+b))^2 := by nlinarith only [h1,norm_nonneg ⟪R i,L 0⟫_ℂ]
      _ = _ := by rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]; ring
  have h1 : -(2*a*b) ≤ 2*axis R L-1 := by unfold axis; linarith only [h 1,g,col_sum R L 0]
  have h2 : 2*axis R L-1 ≤ 2*a*b := by unfold axis; linarith only [h 0,g]
  change (2*a^2-1)^2 + _ ≤ _
  linarith only [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1),
    congrArg (fun t => 4*a^2*t) g]

def recordTable (Q L : Basis2 E) (R : OrthonormalBasis I ℂ F)
    (u : Fin 2 → A → F) (l : Fin 2 → A → ℝ) (j : Fin 2) (i : I) : ℝ :=
  ∑ k, ‖⟪Q j,L k⟫_ℂ‖^2 * born R (u k) (l k) i

theorem record_channel (Q L : Basis2 E) (R : OrthonormalBasis I ℂ F)
    (u : Fin 2 → A → F) (l : Fin 2 → A → ℝ) :
    recordTable Q L R u l = pass (axis Q L) (table R u l) := by
  funext j i
  have h1 : ‖⟪Q 0,L 1⟫_ℂ‖^2 = 1-axis Q L := by unfold axis; linarith only [row_sum Q L 0]
  have h2 : ‖⟪Q 1,L 0⟫_ℂ‖^2 = 1-axis Q L := by unfold axis; linarith only [col_sum Q L 0]
  have h3 : ‖⟪Q 1,L 1⟫_ℂ‖^2 = axis Q L := by linarith only [row_sum Q L 1,h2]
  have hf : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases hf j with rfl|rfl
  · simp only [recordTable,Fin.sum_univ_two,pass,bsc,table,h1,sub_zero]
    rfl
  · simp only [recordTable,Fin.sum_univ_two,pass,bsc,table,h2,h3,sub_self]
    rw [add_comm]

/-- In spectral data, l contains all joint eigenvalues, firstMarg l the
two eigenvalues of the classical qubit, and avgDiag V u l the diagonal of
the other marginal. Choose V to diagonalize that marginal for CQC. -/
theorem classical_qubit_cqc (Q₁ Q₂ L : Basis2 E)
    (hm : ∀ i j, ‖⟪Q₁ i,Q₂ j⟫_ℂ‖^2 = 1/2)
    (R₁ R₂ : OrthonormalBasis I ℂ F) (V : OrthonormalBasis B ℂ F)
    {u : Fin 2 → A → F} (hu : ∀ j, Orthonormal ℂ (u j))
    {l : Fin 2 → A → ℝ} (hl : ∀ j a, 0 ≤ l j a)
    (ht : ∑ j, ∑ a, l j a = 1) :
    mutualBits (recordTable Q₁ L R₁ u l) + mutualBits (recordTable Q₂ L R₂ u l) ≤
      bits (firstMarg l) + bits (avgDiag V u l) - bits (fun a : Fin 2 × A => l a.1 a.2) := by
  let χ := bits (avgDiag V u l) - conditionalBits l
  have h (R : OrthonormalBasis I ℂ F) : ∑ j, ∑ i, table R u l j i = 1 :=
    (congrArg (fun p : Pair => ∑ j, p j) (table_first R hu l)).trans ht
  have hp (R : OrthonormalBasis I ℂ F) : ∀ j i, 0 ≤ table R u l j i :=
    fun j => born_nonneg R _ (hl j)
  have hχ : 0 ≤ χ := le_trans (info_nonneg (hp R₁) (h R₁)) (holevo R₁ V hu hl)
  have c (Q : Basis2 E) (R : OrthonormalBasis I ℂ F) :
      mutualBits (recordTable Q L R u l) ≤ (2*axis Q L-1)^2 * χ := by
    rw [record_channel]
    exact le_trans (bsc_information (axis_range Q L) (hp R) (h R))
      (mul_le_mul_of_nonneg_left (holevo R V hu hl) (sq_nonneg _))
  have hx : χ = bits (firstMarg l) + bits (avgDiag V u l) -
      bits (fun a : Fin 2 × A => l a.1 a.2) := by
    simp only [χ,conditionalBits,bits,entropy,Fintype.sum_prod_type,sum_neg_distrib]
    ring
  refine le_trans (add_le_add (c Q₁ R₁) (c Q₂ R₂)) ?_
  rw [← add_mul,← hx]
  exact mul_le_of_le_one_left hχ (complementary_axes Q₁ Q₂ L hm)

end CQC.Entropy
