import Cloning.Variational

/-! Polynomial matrix bounds. These theorems start at the four numbers
from the integer Gram and at the trace inequalities for a fixed opponent.
They do not assume existence of prices for the cubic threshold. -/

namespace Cloning.Prices
noncomputable section

def R : ℝ := 272961088 / (4 * 40000000)
def A : ℝ := 4745783936 / (128 * 40000000)
def B : ℝ := 4745783744 / (128 * 40000000)
def C : ℝ := 4745684972 / (128 * 40000000)
def c : ℝ := 36109200 / 40000000
def test (s : ℝ) : ℝ :=
  R + 4 * (A + B + 2*C) / (s-1) + 4 * (A + B - 2*C) / (s+1)

theorem margins :
    test (261/50) - 261/50 = 458265831 / 1312420000000 ∧
    test (2601/500) - 2601/500 = 155450092137 / 4653715000000 ∧
    2601/500 + 1/30 < test (2601/500) ∧
    16 * Cloning.Variational.result - 4 < 2601/500 := by
  norm_num [test, R, A, B, C, Cloning.Variational.result]

theorem obstruction {s : ℝ} (hs : 1 < s) (hl : s ≤ 261/50) : s < test s := by
  have h₁ : 0 ≤ 4 * (A + B + 2*C) := by norm_num [A, B, C]
  have h₂ : 0 ≤ 4 * (A + B - 2*C) := by norm_num [A, B, C]
  have h : test (261/50) ≤ test s := by
    unfold test
    apply add_le_add
    · exact add_le_add le_rfl (div_le_div_of_nonneg_left h₁ (by linarith) (by linarith))
    · exact div_le_div_of_nonneg_left h₂ (by linarith) (by linarith)
  linarith only [margins.1, hl, h]

def traceSize : ℝ := (1-c)/2 + Real.sqrt ((1-c)*(1+2*c))

theorem traceBound : traceSize < 23/40 := by
  have hx : 0 ≤ (1-c)*(1+2*c) := by norm_num [c]
  have hy : 0 < 23/40 - (1-c)/2 := by norm_num [c]
  have hz : (1-c)*(1+2*c) < (23/40 - (1-c)/2)^2 := by norm_num [c]
  have hs := Real.sq_sqrt hx
  unfold traceSize
  by_contra! h
  nlinarith only [h, hy, hz, hs]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mean functional represents the average of the four marginal
witnesses. On the specified span each marginal agrees with that mean. -/
theorem noPrices (span : Set E) (H : Fin 4 → E) (unit : E)
    (m : Fin 4 → E →ₗ[ℝ] ℝ) (avg : E →ₗ[ℝ] ℝ)
    (agree : ∀ i, ∀ P ∈ span, m i P = avg P) (norm : avg unit = 1)
    {s : ℝ} (hs : 1 < s) (hl : s ≤ 261/50)
    (total : ∑ i, H i = s • unit) (price : test s ≤ ∑ i, m i (H i)) :
    ¬ ∀ i, H i ∈ span := by
  intro h
  have hsum : ∑ i, m i (H i) = s := by
    calc
      _ = ∑ i, avg (H i) := Finset.sum_congr rfl fun i _ => agree i _ (h i)
      _ = avg (∑ i, H i) := (map_sum avg H Finset.univ).symm
      _ = s := by rw [total, map_smul, norm, smul_eq_mul, mul_one]
  exact (not_le_of_gt (obstruction hs hl)) (price.trans_eq hsum)

/-- A lower bound on the distance for one fixed index, uniform over
all approximants there. No assumption of nearest points is needed. -/
theorem distance (span : Set E) (H : Fin 4 → E) (unit : E)
    (m : Fin 4 → E →ₗ[ℝ] ℝ) (avg : E →ₗ[ℝ] ℝ)
    (agree : ∀ i, ∀ P ∈ span, m i P = avg P) (norm : avg unit = 1)
    (estimate : ∀ i v, m i v - avg v ≤ traceSize * ‖v‖)
    (total : ∑ i, H i = ((2601/500 : ℝ) • unit))
    (price : test (2601/500) ≤ ∑ i, m i (H i)) :
    ∃ i : Fin 4, ∃ d : ℝ, 1/69 < d ∧ ∀ P ∈ span, d ≤ ‖H i - P‖ := by
  have hsum : ∑ i, (m i (H i) - avg (H i)) > 1/30 := by
    rw [Finset.sum_sub_distrib, ← map_sum, total, map_smul, norm, smul_eq_mul, mul_one]
    linarith only [margins.2.2.1, price]
  obtain ⟨i,hi⟩ : ∃ i, 1/120 < m i (H i) - avg (H i) := by
    by_contra! h
    have hu : ∑ i, (m i (H i) - avg (H i)) ≤ ∑ _i : Fin 4, (1/120 : ℝ) :=
      Finset.sum_le_sum fun i _ => h i
    rw [Finset.sum_sub_distrib] at hsum
    norm_num at hu
    linarith only [hsum,hu]
  refine ⟨i, (m i (H i) - avg (H i)) * (40/23), by linarith only [hi], ?_⟩
  intro P hp
  have he := estimate i (H i - P)
  rw [map_sub, map_sub, agree i P hp] at he
  have hb := mul_le_mul_of_nonneg_right traceBound.le (norm_nonneg (H i - P))
  linarith only [he, hb]

/-- Transfer a bound for the normalized squared Bell numerator through
the identity for the two optimal endpoint vectors. -/
theorem transfer {N M s z U : ℝ} (hm : 1 ≤ M)
    (h : N - (4+s)*M = z-s) (hu : N ≤ 16*U*M) (hs : 16*U-4 < s) :
    z ≤ 16*U-4 := by
  nlinarith only [h, hu, mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hs.le)]

end
end Cloning.Prices
