import CQC.Blocks

/-! Derive the independent law of a pinched state from product overlaps.
No measurement probabilities of the pinched state are taken as inputs. -/

noncomputable section
namespace CQC.Entropy
open Finset
open scoped InnerProductSpace

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {I J A B K : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype K]

def separate (a : I → ℝ) (b : J → ℝ) (w : I × J) : ℝ := a w.1 * b w.2

theorem product_relative {p : I × J → ℝ} {a : I → ℝ} {b : J → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hs : ∀ w, p w ≠ 0 → 0 < separate a b w) :
    classicalD p (separate a b) =
      information (grid p) + classicalD (firstMarg (grid p)) a +
      classicalD (secondMarg (grid p)) b := by
  have h (i : I) (j : J) : p (i,j) * Real.log (separate a b (i,j)) =
      p (i,j)*Real.log (a i) + p (i,j)*Real.log (b j) := by
    by_cases h : p (i,j) = 0
    · simp [h]
    have hx : 0 < a i * b j := hs (i,j) h
    have h1 := pos_of_mul_pos_left hx (hb j)
    have h2 := pos_of_mul_pos_right hx (ha i)
    simp only [separate,Real.log_mul h1.ne' h2.ne',mul_add]
  unfold classicalD information entropy
  simp only [Fintype.sum_prod_type, mul_sub, h, sum_add_distrib, sum_sub_distrib,
    sum_neg_distrib]
  rw [sum_comm (s := (univ : Finset I)) (f := fun i j => p (i,j)*Real.log (b j))]
  simp only [← sum_mul]
  unfold firstMarg secondMarg grid
  ring

theorem product_lower {p : I × J → ℝ} {a : I → ℝ} {b : J → ℝ}
    (hp : ∀ w, 0 ≤ p w) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (ht : ∑ w, p w = 1) (htb : ∑ j, b j = 1)
    (hs : ∀ w, p w ≠ 0 → 0 < separate a b w) :
    information (grid p) + classicalD (firstMarg (grid p)) a ≤
      classicalD p (separate a b) := by
  rw [product_relative ha hb hs]
  apply le_add_of_nonneg_right
  refine classical_nonneg (fun j => sum_nonneg fun i _ => hp (i,j)) hb ?_ ?_
  · intro j hj
    apply lt_of_le_of_ne (hb j)
    intro he
    apply hj
    apply sum_eq_zero
    intro i _
    by_contra hn
    have h : 0 < a i*b j := hs (i,j) hn
    simp [← he] at h
  · unfold secondMarg grid
    rw [sum_comm, ← Fintype.sum_prod_type,ht,htb]

theorem uniform_relative [Nonempty I] {p : I → ℝ} (ht : ∑ i, p i = 1) :
    classicalD p (fun _ => 1/(Fintype.card I : ℝ)) =
      Real.log (Fintype.card I) - entropy p := by
  simp only [classicalD,entropy,mul_sub,sum_sub_distrib,← sum_mul,ht, one_mul,
    one_div, Real.log_inv]
  ring

theorem unbiased_law (X : OrthonormalBasis (I × J) ℂ E)
    (V : OrthonormalBasis (I × A) ℂ E)
    (Q R : OrthonormalBasis I ℂ G)
    (T : OrthonormalBasis J ℂ F) (w : I → A → F)
    (hm : ∀ i k, ‖⟪R i,Q k⟫_ℂ‖^2 = 1/(Fintype.card I : ℝ))
    (hx : ∀ i j k a, ⟪X (i,j),V (k,a)⟫_ℂ = ⟪R i,Q k⟫_ℂ * ⟪T j,w k a⟫_ℂ)
    (v : I × A → ℝ) :
    born X V v = separate (fun _ => 1/(Fintype.card I : ℝ)) (avgDiag T w (grid v)) := by
  funext p
  rcases p with ⟨i,j⟩
  simp only [born,Fintype.sum_prod_type,separate,avgDiag,grid,hx,norm_mul,mul_pow,hm,mul_sum]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro a _
  ring

theorem pinching_uncertainty [Nonempty I] (X : OrthonormalBasis (I × J) ℂ E)
    (V : OrthonormalBasis (I × A) ℂ E) (Q R : OrthonormalBasis I ℂ G)
    (T : OrthonormalBasis J ℂ F) {w : I → A → F} (hw : ∀ i, Orthonormal ℂ (w i))
    (hm : ∀ i k, ‖⟪R i,Q k⟫_ℂ‖^2 = 1/(Fintype.card I : ℝ))
    (hx : ∀ i j k a, ⟪X (i,j),V (k,a)⟫_ℂ = ⟪R i,Q k⟫_ℂ * ⟪T j,w k a⟫_ℂ)
    {u : K → E} (hu : Orthonormal ℂ u) {l : K → ℝ} (hl : ∀ k, 0 ≤ l k)
    (ht : ∑ k, l k = 1) :
    mutualBits (grid (born X u l)) +
      (Real.log (Fintype.card I) - entropy (firstMarg (grid (born X u l)))) / Real.log 2 ≤
      bits (born V u l) - bits l := by
  have hs : Supported u V l (born V u l) := by
    intro k b hk hb
    exact lt_of_lt_of_le (mul_pos (lt_of_le_of_ne (hl k) (Ne.symm hk))
      (sq_pos_of_pos (norm_pos_iff.mpr hb)))
      (single_le_sum (f := fun i => l i * ‖⟪V b,u i⟫_ℂ‖^2)
        (fun i _ => mul_nonneg (hl i) (sq_nonneg _)) (mem_univ k))
  have h := measurement_dpi X hu V hl (born_nonneg V u hl) hs
  have hsup := measured_support X (born_nonneg V u hl) hs
  rw [unbiased_law X V Q R T w hm hx] at h hsup
  rw [relative_pinching] at h
  have hv : ∀ i a, 0 ≤ grid (born V u l) i a :=
    fun i a => born_nonneg V u hl (i,a)
  have hb : ∀ j, 0 ≤ avgDiag T w (grid (born V u l)) j :=
    fun j => sum_nonneg fun i _ => born_nonneg T _ (hv i) j
  have htb : ∑ j, avgDiag T w (grid (born V u l)) j = 1 := by
    unfold avgDiag
    rw [sum_comm]
    simp only [born_sum T (hw _),grid]
    rw [← Fintype.sum_prod_type,born_sum V hu,ht]
  have ht' := (born_sum X hu l).trans ht
  have hd : ∀ _ : I, 0 ≤ 1/(Fintype.card I : ℝ) := fun _ => by positivity
  have hp := product_lower (a := fun _ => 1/(Fintype.card I : ℝ))
    (born_nonneg X u hl) hd hb ht' htb hsup
  have hp' : ∑ i, firstMarg (grid (born X u l)) i = 1 := by
    simpa only [Fintype.sum_prod_type,firstMarg,grid] using ht'
  rw [uniform_relative hp'] at hp
  unfold bits mutualBits
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (hp.trans h) (Real.log_pos (by norm_num : (1:ℝ)<2)).le


/-- The upper bound H(Q) + H(R) - log d + S(B) - S(AB) in bits.
Take V to be adapted to the conditional spectra in Q, and S an
eigenbasis of the other marginal. The second measurement uses
the product basis X of R with T. -/
theorem complementary_entropy [Nonempty I] (X : OrthonormalBasis (I × J) ℂ E)
    (V : OrthonormalBasis (I × A) ℂ E) (Q R : OrthonormalBasis I ℂ G)
    (M T : OrthonormalBasis J ℂ F) (S : OrthonormalBasis B ℂ F)
    {w : I → A → F} (hw : ∀ i, Orthonormal ℂ (w i))
    (hm : ∀ i k, ‖⟪R i,Q k⟫_ℂ‖^2 = 1/(Fintype.card I : ℝ))
    (hx : ∀ i j k a, ⟪X (i,j),V (k,a)⟫_ℂ = ⟪R i,Q k⟫_ℂ * ⟪T j,w k a⟫_ℂ)
    {u : K → E} (hu : Orthonormal ℂ u) {l : K → ℝ} (hl : ∀ k, 0 ≤ l k)
    (ht : ∑ k, l k = 1) :
    let v := grid (born V u l)
    let p := grid (born X u l)
    mutualBits (table M w v) + mutualBits p ≤
      bits (firstMarg v) + bits (firstMarg p) - Real.log (Fintype.card I) / Real.log 2 +
      bits (avgDiag S w v) - bits l := by
  dsimp only
  let v := grid (born V u l)
  have he : (∑ i, entropy (v i)) / Real.log 2 = bits (born V u l) := by
    simp only [bits, entropy, v, grid, Fintype.sum_prod_type, sum_neg_distrib]
  have h1 := holevo M S hw (l := v) (fun i a => born_nonneg V u hl (i,a))
  unfold conditionalBits at h1
  rw [he] at h1
  have h2 := pinching_uncertainty X V Q R T hw hm hx hu hl ht
  rw [sub_div] at h2
  unfold bits at *
  change mutualBits (table M w v) + _ ≤ _
  linarith only [h1,h2]

theorem entropy_le_log_card [Nonempty I] {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) : bits p ≤ Real.log (Fintype.card I) / Real.log 2 := by
  have hd : 0 < (1:ℝ)/(Fintype.card I : ℝ) := by positivity
  have he : ∑ i, p i = ∑ _ : I, (1:ℝ) / Fintype.card I := by
    rw [ht]
    simp [Fintype.card_ne_zero]
  have h := classical_nonneg hp (q := fun _ => 1/(Fintype.card I : ℝ))
    (fun _ => hd.le) (fun _ _ => hd) he
  rw [uniform_relative ht] at h
  exact div_le_div_of_nonneg_right (sub_nonneg.mp h) (Real.log_pos (by norm_num : (1:ℝ)<2)).le

/-- CQC when the first measured basis Q diagonalizes the marginal.
The Q probabilities then give its spectrum. The product hypothesis
concerns overlaps of basis vectors, including no entropy assumptions. -/
theorem unbiased_diagonal_cqc [Nonempty I] (X : OrthonormalBasis (I × J) ℂ E)
    (V : OrthonormalBasis (I × A) ℂ E) (Q R : OrthonormalBasis I ℂ G)
    (M T : OrthonormalBasis J ℂ F) (S : OrthonormalBasis B ℂ F)
    {w : I → A → F} (hw : ∀ i, Orthonormal ℂ (w i))
    (hm : ∀ i k, ‖⟪R i,Q k⟫_ℂ‖^2 = 1/(Fintype.card I : ℝ))
    (hx : ∀ i j k a, ⟪X (i,j),V (k,a)⟫_ℂ = ⟪R i,Q k⟫_ℂ * ⟪T j,w k a⟫_ℂ)
    {u : K → E} (hu : Orthonormal ℂ u) {l : K → ℝ} (hl : ∀ k, 0 ≤ l k)
    (ht : ∑ k, l k = 1) :
    let v := grid (born V u l)
    mutualBits (table M w v) + mutualBits (grid (born X u l)) ≤
      bits (firstMarg v) + bits (avgDiag S w v) - bits l := by
  have ht' : ∑ i, firstMarg (grid (born X u l)) i = 1 := by
    simpa only [Fintype.sum_prod_type,firstMarg,grid] using (born_sum X hu l).trans ht
  have h := entropy_le_log_card (p := firstMarg (grid (born X u l)))
    (fun i => sum_nonneg fun j _ => born_nonneg X u hl (i,j)) ht'
  refine le_trans (complementary_entropy X V Q R M T S hw hm hx hu hl ht) ?_
  dsimp only
  linarith only [h]

end CQC.Entropy
