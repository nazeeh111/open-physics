import CQC.VerticalPolynomial
import CQC.VerticalTruncate
import CQC.VerticalShift

/-! Enclosures and finite supporting lines expressed entirely
in terms of real polynomials and one geometric remainder. -/
noncomputable section
namespace CQC.Cover.Vertical
open Finset

theorem poly_k (s t : ℝ) (n : ℕ) :
    partialK s t n = partialSum (kPolynomial s t) n := by
  simp only [partialK,partialSum,k_eval]

theorem poly_w (s t : ℝ) (n : ℕ) :
    partialW s t n = partialSum (wPolynomial s t) n := by
  simp only [partialW,partialSum,w_eval]

theorem poly_bounds {s t r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hr : s+t ≤ r) (hd : r < 1) (n : ℕ) :
    (partialSum (kPolynomial s t) n ≤ K s t ∧
      K s t ≤ partialSum (kPolynomial s t) n + r^n/(1-r)) ∧
    (partialSum (wPolynomial s t) n ≤ W s t ∧
      W s t ≤ partialSum (wPolynomial s t) n + r^n/(1-r)) := by
  rw [← poly_k,← poly_w]
  exact enclosures hs ht hr hd n

theorem poly_minorant {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℕ) :
    Minorant s (partialSum (wPolynomial s t) n)
      (t*(partialSum (wPolynomial s t) n-partialSum (kPolynomial s t) n)) := by
  rw [← poly_k,← poly_w]
  exact finite_minorant hs ht n

theorem origin_exact : K 0 0 = 7/100 ∧ W 0 0 = 7/100 := by
  have h := poly_bounds (s := 0) (t := 0) (r := 0) le_rfl le_rfl
    (by norm_num) zero_lt_one 1
  norm_num [partialSum,kPolynomial,wPolynomial,convolution,c] at h
  exact ⟨le_antisymm h.1.2 h.1.1,le_antisymm h.2.2 h.2.1⟩

end CQC.Cover.Vertical
