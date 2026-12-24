import CQC.CoverRelative

/-! Subadditivity and its equality condition as a finite sum of scalar
logarithm inequalities. The coupling will be the squared overlap of a
joint eigenbasis with a product of two marginal eigenbases. -/

noncomputable section
namespace CQC.Cover.Gibbs
open CQC.Entropy CQC.Cover.Physical Finset

def cost (w u a b : ℝ) :=
  w * u * Real.log u - w * u * Real.log a - w * u * Real.log b - w * u + w * (a*b)

theorem exact_cost {w u a b : ℝ} (hw : 0 ≤ w) (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : w*u ≤ a) (hr : w*u ≤ b) :
    0 ≤ cost w u a b ∧ (cost w u a b = 0 ↔ w = 0 ∨ u = a*b) := by
  rcases hw.eq_or_lt with h|h
  · simp [cost, ← h]
  by_cases he : u = a*b
  · have z : cost w u a b = 0 := by
      by_cases hx : a = 0
      · simp [cost, he, hx]
      by_cases hy : b = 0
      · simp [cost, he, hy]
      rw [cost, he, Real.log_mul hx hy]
      ring
    rw [z]
    exact ⟨le_rfl, iff_of_true rfl (.inr he)⟩
  have hp : 0 < cost w u a b := by
    rcases hu.eq_or_lt with hz|hz
    · rw [← hz] at he ⊢
      simpa only [cost, mul_zero, zero_mul, sub_zero, zero_add] using
        mul_pos h (lt_of_le_of_ne (mul_nonneg ha hb) he)
    have a' := (mul_pos h hz).trans_le hl
    have b' := (mul_pos h hz).trans_le hr
    have hl' := Real.log_lt_sub_one_of_pos (div_pos (mul_pos a' b') hz)
      (fun e => he ((div_eq_one_iff_eq hz.ne').mp e).symm)
    rw [Real.log_div (mul_pos a' b').ne' hz.ne', Real.log_mul a'.ne' b'.ne'] at hl'
    have ht := mul_lt_mul_of_pos_left hl' hz
    rw [mul_sub u (a*b/u), mul_div_cancel₀ _ hz.ne'] at ht
    unfold cost
    nlinarith only [mul_lt_mul_of_pos_left ht h]
  exact ⟨hp.le, iff_of_false hp.ne' (not_or.mpr ⟨h.ne',he⟩)⟩

structure Coupling (w : AB → AB → ℝ) (u : AB → ℝ) (a : Fin 2 → ℝ) (b : Fin 3 → ℝ) : Prop where
  weights : ∀ r k, 0 ≤ w r k
  masses : ∀ k, 0 ≤ u k
  prob : ∑ k, u k = 1
  row : ∀ r, ∑ k, w r k = 1
  col : ∀ k, ∑ r, w r k = 1
  left : ∀ i, ∑ j, ∑ k, w (i,j) k * u k = a i
  right : ∀ j, ∑ i, ∑ k, w (i,j) k * u k = b j

variable {w : AB → AB → ℝ} {u : AB → ℝ} {a : Fin 2 → ℝ} {b : Fin 3 → ℝ}

theorem single_cost (s : Coupling w u a b) (r k : AB) :
    0 ≤ cost (w r k) (u k) (a r.1) (b r.2) ∧
      (cost (w r k) (u k) (a r.1) (b r.2) = 0 ↔ w r k = 0 ∨ u k = a r.1 * b r.2) := by
  rcases r with ⟨i,j⟩
  have h (r : AB) (l : AB) : 0 ≤ w r l * u l := mul_nonneg (s.weights r l) (s.masses l)
  have hk := single_le_sum (s := univ) (fun l _ => h (i,j) l) (mem_univ k)
  have hl : w (i,j) k * u k ≤ a i := by
    rw [← s.left]
    exact hk.trans (single_le_sum (fun l _ => sum_nonneg fun t _ => h (i,l) t) (mem_univ j))
  have hr : w (i,j) k * u k ≤ b j := by
    rw [← s.right]
    exact hk.trans (single_le_sum (fun l _ => sum_nonneg fun t _ => h (l,j) t) (mem_univ i))
  exact exact_cost (s.weights _ _) (s.masses _) ((h _ _).trans hl) ((h _ _).trans hr) hl hr

theorem multiply_right (s : Coupling w u a b) (g : AB → ℝ) :
    ∑ r, ∑ k, w r k * g k = ∑ k, g k := by
  rw [sum_comm]
  simp only [← sum_mul, s.col, one_mul]

theorem totals (s : Coupling w u a b) : ∑ i, a i = 1 ∧ ∑ j, b j = 1 := by
  have e := (multiply_right s u).trans s.prob
  rw [Fintype.sum_prod_type] at e
  constructor
  · simpa only [s.left] using e
  · rw [sum_comm] at e
    simpa only [s.right] using e

theorem cost_sum (s : Coupling w u a b) :
    ∑ r, ∑ k, cost (w r k) (u k) (a r.1) (b r.2) =
      entropy a + entropy b - entropy u := by
  have e1 : ∑ r, ∑ k, w r k * u k * Real.log (a r.1) = - entropy a := by
    rw [Fintype.sum_prod_type]
    simp only [← sum_mul, s.left, entropy, neg_neg]
  have e2 : ∑ r, ∑ k, w r k * u k * Real.log (b r.2) = - entropy b := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [← sum_mul, s.right, entropy, neg_neg]
  have e3 : ∑ r, ∑ k, w r k * (a r.1 * b r.2) = 1 := by
    simp only [← sum_mul, s.row, one_mul, Fintype.sum_prod_type,
      ← mul_sum, (totals s).2, mul_one, (totals s).1]
  have e4 : ∑ r, ∑ k, w r k * u k * Real.log (u k) = - entropy u := by
    simp only [mul_assoc]
    simpa only [entropy, neg_neg] using multiply_right s (fun k => u k * Real.log (u k))
  simp only [cost, sum_add_distrib, sum_sub_distrib, e1, e2, e3, e4, multiply_right s u, s.prob]
  ring

theorem entropy_difference (s : Coupling w u a b) :
    0 ≤ bits a + bits b - bits u ∧
      (bits a + bits b - bits u = 0 ↔ ∀ r k, w r k = 0 ∨ u k = a r.1 * b r.2) := by
  have h (r k : AB) := (single_cost s r k).1
  have h' (r : AB) := sum_nonneg (s := univ) (fun k _ => h r k)
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [bits, bits, bits, ← add_div, ← sub_div, ← cost_sum s]
  refine ⟨div_nonneg (sum_nonneg fun r _ => h' r) hp.le, ?_⟩
  rw [div_eq_zero_iff, or_iff_left hp.ne', sum_eq_zero_iff_of_nonneg (fun r _ => h' r)]
  constructor
  · intro hz r k
    exact (single_cost s r k).2.mp
      ((sum_eq_zero_iff_of_nonneg (fun k _ => h r k)).mp (hz r (mem_univ r)) k (mem_univ k))
  · intro hz r _
    exact sum_eq_zero fun k _ => (single_cost s r k).2.mpr (hz r k)

theorem independent_table {p : Boundary.Table} (hp : ∀ i j, 0 ≤ p i j)
    (hn : ∑ i, ∑ j, p i j = 1) :
    0 ≤ mutualBits p ∧
      (mutualBits p = 0 ↔ ∀ i j, p i j = firstMarg p i * secondMarg p j) := by
  classical
  let w : AB → AB → ℝ := fun r k => if k = r then 1 else 0
  let u : AB → ℝ := fun r => p r.1 r.2
  have s : Coupling w u (firstMarg p) (secondMarg p) := by
    refine ⟨?_, fun k => hp _ _, ?_, ?_, ?_, ?_, ?_⟩
    · intro r k
      dsimp [w]
      split <;> norm_num
    · rw [Fintype.sum_prod_type]
      exact hn
    · intro r
      simp [w]
    · intro k
      simp [w]
    · intro i
      simp [w, u, firstMarg]
    · intro j
      simp [w, u, secondMarg]
  have he : mutualBits p = bits (firstMarg p) + bits (secondMarg p) - bits u := by
    rw [mutualBits, bits, bits, bits, ← add_div, ← sub_div]
    simp only [information, entropy, u, Fintype.sum_prod_type, sum_neg_distrib]
  rw [he]
  refine ⟨(entropy_difference s).1, (entropy_difference s).2.trans ?_⟩
  constructor
  · intro h i j
    exact (h (i,j) (i,j)).resolve_left (by simp [w])
  · intro h r k
    by_cases e : k = r
    · exact .inr (by rw [e]; exact h _ _)
    · exact .inl (by simp [w,e])

end CQC.Cover.Gibbs
