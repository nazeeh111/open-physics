import CQC.Pinch

/-! A crossed bound on the two measured mutual informations. Express
the answer just in terms of the conditional states in one ensemble.
We work with subnormalized blocks and do not divide by their traces. -/

noncomputable section
namespace CQC.Entropy

open Finset Pinch
open scoped InnerProductSpace Classical

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {I J A B K S T : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    [Fintype K] [Fintype S] [Fintype T]

theorem block_bits (v : I × A → ℝ) :
    conditionalBits (grid v) = bits v - bits (firstMarg (grid v)) := by
  simp only [conditionalBits, bits,entropy,grid,Fintype.sum_prod_type,sum_neg_distrib]

theorem joint_bits (v : I × A → ℝ) :
    mutualBits (grid v) = bits (firstMarg (grid v)) + bits (secondMarg (grid v)) -
      bits v := by
  unfold mutualBits information bits
  rw [sub_div,add_div]
  simp only [entropy,grid,Fintype.sum_prod_type,sum_neg_distrib]

theorem label_table (D : OrthonormalBasis (J × I) ℂ E)
    (W : OrthonormalBasis (J × A) ℂ E) (X : OrthonormalBasis I ℂ F) (w : J → A → F)
    (h : ∀ j i k a, ⟪D (j,i),W (k,a)⟫_ℂ = if j = k then ⟪X i,w k a⟫_ℂ else 0)
    (v : J × A → ℝ) :
    grid (born D W v) = table X w (grid v) := by
  funext j i
  simp only [born,table,grid,Fintype.sum_prod_type,h]
  rw [sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

theorem label_transpose (D : OrthonormalBasis (J × I) ℂ E)
    (V : OrthonormalBasis (I × B) ℂ E) (Q : OrthonormalBasis J ℂ G) (b : I → B → G)
    (h : ∀ j i k a, ⟪D (j,i),V (k,a)⟫_ℂ = if i = k then ⟪Q j,b k a⟫_ℂ else 0)
    (v : I × B → ℝ) :
    grid (born D V v) = (fun j i => table Q b (grid v) i j) := by
  funext j i
  simp only [born,table,grid,Fintype.sum_prod_type,h]
  rw [sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- Coordinates for the entropic estimate in either orientation.
V and W are eigenbases of the X and Q diagonal blocks, respectively.
D is the Q by X grid. S₁ and S₂ may be chosen as marginal eigenbases.
The maps w,b give the conditional eigenvectors on each factor. -/
theorem crossed (U : OrthonormalBasis K ℂ E)
    (V : OrthonormalBasis (I × B) ℂ E) (W : OrthonormalBasis (J × A) ℂ E)
    (D : OrthonormalBasis (J × I) ℂ E)
    (X Z : OrthonormalBasis I ℂ F) (Q R : OrthonormalBasis J ℂ G)
    (S₁ : OrthonormalBasis S ℂ F) (S₂ : OrthonormalBasis T ℂ G)
    {b : I → B → G} {w : J → A → F}
    (hb : ∀ i, Orthonormal ℂ (b i)) (hw : ∀ j, Orthonormal ℂ (w j))
    {l : K → ℝ} (hl : ∀ k, 0 ≤ l k)
    (hV : Aligned (left U V) l (left V D)) (hW : Aligned (left U W) l (left W D))
    (hx : ∀ j i k a, ⟪D (j,i),W (k,a)⟫_ℂ = if j = k then ⟪X i,w k a⟫_ℂ else 0)
    (hq : ∀ j i k a, ⟪D (j,i),V (k,a)⟫_ℂ = if i = k then ⟪Q j,b k a⟫_ℂ else 0) :
    let v := grid (born V U l)
    let u := grid (born W U l)
    mutualBits (table Z w u) + mutualBits (table R b v) -
      (bits (avgDiag S₁ w u) + bits (avgDiag S₂ b v) - bits l) ≤
    mutualBits (table X w u) + mutualBits (table Z w u) -
      (bits (avgDiag S₁ w u) - conditionalBits u) := by
  dsimp only
  have ht : Transverse V W D := by
    rintro ⟨j,i⟩ ⟨j',i'⟩ ⟨k,a⟩ ⟨s,t⟩ h1 h2 h3 h4
    have hj : j = k := by
      by_contra he
      exact h1 (by rw [hx, if_neg he])
    have hj' : j' = k := by
      by_contra he
      exact h2 (by rw [hx, if_neg he])
    have hi : i = s := by
      by_contra he
      apply h3
      rw [← inner_conj_symm, hq, if_neg he, map_zero]
    have hi' : i' = s := by
      by_contra he
      apply h4
      rw [← inner_conj_symm, hq, if_neg he, map_zero]
    rw [hj,hj',hi,hi']
  have hs := entropy_square U V W D hl hV hW ht
  have h1 := holevo R S₂ hb (l := grid (born V U l))
    (fun i a => born_nonneg V U hl (i,a))
  rw [block_bits] at h1
  have hw' := label_table D W X w hx (born W U l)
  have hb' := label_transpose D V Q b hq (born V U l)
  rw [coarse U W D hW] at hw'
  rw [coarse U V D hV] at hb'
  have h2 := joint_bits (born D U l)
  rw [hw',table_first X hw] at h2
  have h3 : secondMarg (table X w (grid (born W U l))) =
      firstMarg (grid (born V U l)) := by
    rw [← hw',hb',← table_first Q hb]
    rfl
  rw [h3] at h2
  rw [block_bits]
  linarith only [h1,h2,hs]

end CQC.Entropy
