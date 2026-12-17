import CQC.Balance
import CQC.Equator

/-! One uniform qubit readout. The unmeasured component of the
marginal and the ranks of the matrices remain unrestricted. -/
noncomputable section
namespace CQC.Entropy

open Finset Pinch Equator
open scoped InnerProductSpace ComplexConjugate Classical

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {J A B K S T : Type*} [Fintype J] [Fintype A] [Fintype B]
    [Fintype K] [Fintype S] [Fintype T]

theorem fair_ensemble (X Z : Basis2 F) (S₁ : OrthonormalBasis S ℂ F)
    {w : J → A → F} (hw : ∀ j, Orthonormal ℂ (w j))
    {u : J → A → ℝ} (hu : ∀ j a, 0 ≤ u j a)
    (hm : ∀ i j, ‖⟪X i,Z j⟫_ℂ‖^2 = 1/2)
    (hf : ∀ i, avgDiag X w u i = 1/2) :
    mutualBits (table X w u) + mutualBits (table Z w u) ≤
      bits (avgDiag S₁ w u) - conditionalBits u := by
  choose V hV hv using fun j => dephase X (w j) (u j)
  apply balanced_ensemble X Z S₁ hw hu hf V hV
  · funext j i
    apply Complex.ofReal_injective
    have h := hv j (Z i)
    rw [entry_diag,entry_diag,← norm_eq,← norm_eq,hm,hm,sub_self,mul_zero,sub_zero] at h
    exact h
  · funext i
    apply Complex.ofReal_injective
    have h := congrArg (fun g : J → ℂ => ∑ j, g j) (funext fun j => hv j (S₁ i))
    simp only [entry_diag,sum_sub_distrib,← sum_mul,← sum_div,← Complex.ofReal_sum] at h
    have ha (k : Fin 2) : (∑ j, born X (w j) (u j) k) = 1/2 := hf k
    rw [ha,ha,sub_self,zero_div,zero_mul,sub_zero] at h
    exact h

/-- A uniform X marginal suffices. No restriction on Bob's pair
of bases appears in this implication. S₁ and S₂ are taken to be
the marginal eigenbases when applying the result to a state. -/
theorem fair_cqc (U : OrthonormalBasis K ℂ E)
    (V : OrthonormalBasis (Fin 2 × B) ℂ E) (W : OrthonormalBasis (J × A) ℂ E)
    (D : OrthonormalBasis (J × Fin 2) ℂ E)
    (X Z : Basis2 F) (Q R : OrthonormalBasis J ℂ G)
    (S₁ : OrthonormalBasis S ℂ F) (S₂ : OrthonormalBasis T ℂ G)
    {b : Fin 2 → B → G} {w : J → A → F}
    (hb : ∀ i, Orthonormal ℂ (b i)) (hw : ∀ j, Orthonormal ℂ (w j))
    {l : K → ℝ} (hl : ∀ k, 0 ≤ l k)
    (hV : Aligned (left U V) l (left V D)) (hW : Aligned (left U W) l (left W D))
    (hx : ∀ j i k a, ⟪D (j,i),W (k,a)⟫_ℂ = if j = k then ⟪X i,w k a⟫_ℂ else 0)
    (hq : ∀ j i k a, ⟪D (j,i),V (k,a)⟫_ℂ = if i = k then ⟪Q j,b k a⟫_ℂ else 0)
    (hm : ∀ i j, ‖⟪X i,Z j⟫_ℂ‖^2 = 1/2)
    (hf : ∀ i, avgDiag X w (grid (born W U l)) i = 1/2) :
    let v := grid (born V U l)
    let u := grid (born W U l)
    mutualBits (table Z w u) + mutualBits (table R b v) ≤
      bits (avgDiag S₁ w u) + bits (avgDiag S₂ b v) - bits l := by
  have h1 := crossed U V W D X Z Q R S₁ S₂ hb hw hl hV hW hx (by
    intro j i k a
    rw [hq]
    by_cases h : i = k <;> simp [h])
  have h2 := fair_ensemble X Z S₁ hw (u := grid (born W U l))
    (fun j a => born_nonneg W U hl (j,a)) hm hf
  exact sub_nonpos.mp (le_trans h1 (sub_nonpos.mpr h2))

end CQC.Entropy
