import Cloning.Clifford
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.LinearCombination

/-! From row certificates to a scalar quadratic-form bound. The translation
matrix enumeration is an external integer calculation. -/
namespace Cloning.Translations
noncomputable section

theorem edge (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    2*a*b ≤ a^2/x*y + b^2/y*x := by
  have h := sq_nonneg (a*y - b*x)
  apply le_of_mul_le_mul_left _ (mul_pos hx hy)
  have h1 : x * y * (a^2/x*y) = a^2*y^2 := by
    calc
      _ = (a^2/x*x)*y^2 := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hx.ne']
  have h2 : x * y * (b^2/y*x) = b^2*x^2 := by
    calc
      _ = (b^2/y*y)*x^2 := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hy.ne']
  rw [mul_add, h1, h2]
  linarith only [h]

/-- A nonnegative symmetric comparison with a positive row test. Real
vectors can in particular be the norms of simultaneous spectral components. -/
theorem perron {ι : Type*} [Fintype ι] (G : ι → ι → ℝ) (x v : ι → ℝ)
    (z : ℝ) (nn : ∀ i j, 0 ≤ G i j) (symm : ∀ i j, G i j = G j i)
    (pos : ∀ i, 0 < x i) (test : ∀ i, ∑ j, G i j * x j ≤ z * x i) :
    (∑ i, ∑ j, G i j * v i * v j) ≤ z * (∑ i, (v i)^2) := by
  let W := fun i j => ((v i)^2/x i)*(G i j*x j)
  have h1 : (∑ i, ∑ j, W i j) ≤ z * (∑ i, (v i)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    dsimp [W]
    rw [← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (test i)
      (div_nonneg (sq_nonneg (v i)) (pos i).le)).trans
    apply le_of_eq
    calc
      _ = z*((v i)^2/x i*x i) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (pos i).ne']
  have h2 : 2 * (∑ i, ∑ j, G i j * v i * v j) ≤
      (∑ i, ∑ j, (W i j + W j i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have e := mul_le_mul_of_nonneg_left (edge (v i) (v j) (x i) (x j)
      (pos i) (pos j)) (nn i j)
    dsimp [W]
    rw [symm j i]
    linarith only [e]
  have h3 : (∑ j, ∑ i, W i j) = ∑ i, ∑ j, W i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib] at h2
  linarith only [h1,h2,h3]

/-- The exact numerical implication of the perturbation estimate. -/
theorem threshold (s t δ : ℝ) (hs : Root s) (ht : t < 915561/100000)
    (hd : 0 ≤ δ) (score : (s+4)/16 ≤ t/16 + (Real.sqrt (21/2)+Real.sqrt 5)/2*δ) :
    94/100000 < δ := by
  have hlo : 519704/100000 < s := by
    by_contra! h
    have hu : poly s ≤ poly (519704/100000) := by
      rcases lt_or_eq_of_le h with h' | h'
      · exact (poly_strict (by linarith [hs.lo]) h').le
      · rw [h']
    have hv : poly (519704/100000) < 0 := by norm_num [poly]
    linarith only [hs.zero,hu,hv]
  have a : Real.sqrt (21/2) ≤ 3241/1000 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 21/2 by norm_num)]
  have b : Real.sqrt 5 ≤ 2237/1000 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  have h := mul_le_mul_of_nonneg_right (add_le_add a b) hd
  linarith only [h,hlo,ht,score]

end
end Cloning.Translations
