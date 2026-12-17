import CQC.Holevo

/-! The pinching argument for a marginal diagonal in a measured basis.

Use the basis V of the full space adapted to the spectral resolutions
of the diagonal blocks. No invertibility or simplicity of the spectrum
is required. The complementary measurement on the pinched state has
an independent outcome law. The physical identifications of product
bases and marginal eigenbases are inputs in these coordinates. -/

noncomputable section
namespace CQC.Entropy
open Finset
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {I J A B K : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype K]

def grid (p : I × J → ℝ) (i : I) (j : J) : ℝ := p (i,j)

def independent (p : I × J → ℝ) (a : I × J) : ℝ :=
  firstMarg (grid p) a.1 * secondMarg (grid p) a.2

theorem joint_relative {p : I × J → ℝ} (hp : ∀ a, 0 ≤ p a) :
    classicalD p (independent p) = information (grid p) := by
  have h : ∀ i j, p (i,j) * Real.log (independent p (i,j)) =
      p (i,j)*Real.log (firstMarg (grid p) i) +
      p (i,j)*Real.log (secondMarg (grid p) j) := by
    intro i j
    by_cases h : p (i,j) = 0
    · simp [h]
    have hpos := lt_of_le_of_ne (hp (i,j)) (Ne.symm h)
    have ha : 0 < firstMarg (grid p) i := lt_of_lt_of_le hpos
      (single_le_sum (f := fun k => p (i,k)) (fun k _ => hp (i,k)) (mem_univ j))
    have hb : 0 < secondMarg (grid p) j := lt_of_lt_of_le hpos
      (single_le_sum (f := fun k => p (k,j)) (fun k _ => hp (k,j)) (mem_univ i))
    simp only [independent,Real.log_mul ha.ne' hb.ne',mul_add]
  unfold classicalD information entropy
  simp only [Fintype.sum_prod_type, mul_sub, h, sum_add_distrib, sum_sub_distrib,
    sum_neg_distrib]
  rw [sum_comm (s := (univ : Finset I)) (f := fun i j =>
    p (i,j)*Real.log (secondMarg (grid p) j))]
  simp only [← sum_mul]
  unfold firstMarg secondMarg grid
  ring

/-- Relative entropy to a pinched state in a basis of its blocks. -/
theorem relative_pinching (V : OrthonormalBasis B ℂ E) (u : K → E) (l : K → ℝ) :
    quantumD u V l (born V u l) = entropy (born V u l) - entropy l := by
  unfold quantumD entropy
  ring

theorem pinched_measurement (X : OrthonormalBasis (I × J) ℂ E)
    (V : OrthonormalBasis B ℂ E) {u : K → E} (hu : Orthonormal ℂ u)
    {l : K → ℝ} (hl : ∀ k, 0 ≤ l k)
    (hprod : born X V (born V u l) = independent (born X u l)) :
    mutualBits (grid (born X u l)) ≤ bits (born V u l) - bits l := by
  have hs : Supported u V l (born V u l) := by
    intro k b hk hb
    exact lt_of_lt_of_le (mul_pos (lt_of_le_of_ne (hl k) (Ne.symm hk))
      (sq_pos_of_pos (norm_pos_iff.mpr hb)))
      (single_le_sum (f := fun i => l i * ‖⟪V b,u i⟫_ℂ‖^2)
        (fun i _ => mul_nonneg (hl i) (sq_nonneg _)) (mem_univ k))
  have h := measurement_dpi X hu V hl (born_nonneg V u hl) hs
  rw [hprod, joint_relative (born_nonneg X u hl), relative_pinching] at h
  unfold mutualBits bits
  rw [← sub_div]
  exact div_le_div_of_nonneg_right h (Real.log_pos (by norm_num : (1:ℝ)<2)).le

/-- The first measurement uses the chosen diagonal marginal basis.
The second uses a basis unbiased to that one, giving the product
identity hprod. On the other party R is the first measurement and S
can be any basis. Take S to be the marginal eigenbasis for CQC. -/
theorem diagonal_marginal_cqc
    (X : OrthonormalBasis (I × J) ℂ E) (V : OrthonormalBasis (I × A) ℂ E)
    (R : OrthonormalBasis J ℂ F) (S : OrthonormalBasis B ℂ F)
    {u : K → E} (hu : Orthonormal ℂ u) {l : K → ℝ} (hl : ∀ k, 0 ≤ l k)
    (hprod : born X V (born V u l) = independent (born X u l))
    {w : I → A → F} (hw : ∀ i, Orthonormal ℂ (w i)) :
    let v := grid (born V u l)
    mutualBits (table R w v) + mutualBits (grid (born X u l)) ≤
      bits (firstMarg v) + bits (avgDiag S w v) - bits l := by
  dsimp only
  let v := grid (born V u l)
  have hx : (∑ i, entropy (v i)) / Real.log 2 = bits (born V u l) := by
    simp only [bits, entropy, v, grid, Fintype.sum_prod_type, sum_neg_distrib]
  have h1 := holevo R S hw (l := v) (fun i a => born_nonneg V u hl (i,a))
  unfold conditionalBits at h1
  rw [hx] at h1
  have h2 := pinched_measurement X V hu hl hprod
  exact le_trans (add_le_add h1 h2) (le_of_eq (by ring))

end CQC.Entropy
