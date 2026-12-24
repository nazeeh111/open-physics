import PQSP.Moments

/-! Bounds for each possible query charge. -/
noncomputable section
namespace PQSP.Serial
open Polynomial Finset

set_option maxHeartbeats 1800000 in
lemma phi_bound (P : ℝ[X]) (d : ℕ) (hd : P.natDegree ≤ 2*d)
    (h : ∀ x : ℝ, |x| ≤ 1 → |P.eval x| ≤ 1) :
    |phi P.eval| ≤ Real.sqrt (1+(d:ℝ)) := by
  have h0 (u : ℝ) (hu : |u| ≤ 1) := part_bounds (f := P.eval) h u hu
  by_cases e : d = 0
  · rw [moments0 P (by omega), abs_zero]
    exact Real.sqrt_nonneg _
  by_cases e1 : d = 1
  · rw [moments1 P (by omega), e1]
    obtain ⟨l0,u0⟩ := h0 (1) (by rw [abs_le]; norm_num)
    refine le_trans (b := (8483/6000 : ℝ)) ?_ (Real.le_sqrt_of_sq_le ?_)
    · exact abs_le.mpr (by constructor <;> linarith)
    · norm_num
  by_cases e2 : d = 2
  · rw [moments2 P (by omega), e2]
    obtain ⟨l0,u0⟩ := h0 (1/2) (by rw [abs_le]; norm_num)
    obtain ⟨l1,u1⟩ := h0 (1) (by rw [abs_le]; norm_num)
    refine le_trans (b := (2920939/1687500 : ℝ)) ?_ (Real.le_sqrt_of_sq_le ?_)
    · exact abs_le.mpr (by constructor <;> linarith)
    · norm_num
  by_cases e3 : d = 3
  · rw [moments3 P (by omega), e3]
    obtain ⟨l0,u0⟩ := h0 (3/10) (by rw [abs_le]; norm_num)
    obtain ⟨l1,u1⟩ := h0 (4/5) (by rw [abs_le]; norm_num)
    obtain ⟨l2,u2⟩ := h0 (1) (by rw [abs_le]; norm_num)
    refine le_trans (b := (2369093/1184625 : ℝ)) ?_ (Real.le_sqrt_of_sq_le ?_)
    · exact abs_le.mpr (by constructor <;> linarith)
    · norm_num
  by_cases e4 : d = 4
  · rw [moments4 P (by omega), e4]
    obtain ⟨l0,u0⟩ := h0 (7/30) (by rw [abs_le]; norm_num)
    obtain ⟨l1,u1⟩ := h0 (13/15) (by rw [abs_le]; norm_num)
    obtain ⟨l2,u2⟩ := h0 (9/10) (by rw [abs_le]; norm_num)
    obtain ⟨l3,u3⟩ := h0 (1) (by rw [abs_le]; norm_num)
    refine le_trans (b := (3020591/1351500 : ℝ)) ?_ (Real.le_sqrt_of_sq_le ?_)
    · exact abs_le.mpr (by constructor <;> linarith)
    · norm_num
  have hd5 : 5 ≤ d := by omega
  unfold phi
  obtain ⟨l0,u0⟩ := h0 (1/6) (by rw [abs_le]; norm_num)
  obtain ⟨l1,u1⟩ := h0 (1/2) (by rw [abs_le]; norm_num)
  obtain ⟨l2,u2⟩ := h0 (8/15) (by rw [abs_le]; norm_num)
  obtain ⟨l3,u3⟩ := h0 (14/15) (by rw [abs_le]; norm_num)
  obtain ⟨l4,u4⟩ := h0 (1) (by rw [abs_le]; norm_num)
  refine le_trans (b := (2449/1000 : ℝ)) ?_ (Real.le_sqrt_of_sq_le ?_)
  · exact abs_le.mpr (by constructor <;> linarith)
  · have hh : 5 ≤ (d:ℝ) := by exact_mod_cast hd5
    linarith

lemma phi_mixture {ι : Type*} [Fintype ι] (P : ι → ℝ[X]) (a : ι → ℝ) (c : ℝ) :
    phi (fun x => c + ∑ i, a i * (P i).eval x) =
      ∑ i, a i * phi (P i).eval := by
  simp only [phi, part, add_sub_add_left_eq_sub, ← sum_sub_distrib,
    sum_div, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end PQSP.Serial
