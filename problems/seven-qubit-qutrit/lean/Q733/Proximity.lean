import Q733.Physical
import Q733.Relaxed
import Mathlib.Analysis.Normed.Module.Basic

/-! Syndrome probabilities and the weighted triangle argument for an
approximate frame. The finite lower and upper energy estimates are
inputs to these inequalities. -/

namespace Q733.Proximity
noncomputable section
open Matrix Finset Q733.Binary
open scoped Matrix
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {ι : Type}

def centered (A : Square 3) : Square 3 :=
  A - (trace A / 3) • (1 : Square 3)

lemma center_sum (s : Finset ι) (A : ι → Square 3) :
    centered (∑ i ∈ s, A i) = ∑ i ∈ s, centered (A i) := by
  simp only [centered, Matrix.trace_sum, Finset.sum_sub_distrib, ← Finset.sum_smul,
    div_eq_mul_inv, ← Finset.sum_mul]

lemma center_scale (a : ℂ) (A : Square 3) :
    centered (a • A) = a • centered A := by
  simp only [centered, Matrix.trace_smul, smul_eq_mul, smul_sub, smul_smul, mul_div_assoc]

lemma sector_cut (V : Frame 3) (A P : Op)
    (adjoint : Pᴴ = P) (project : P * P = P) (commute : P * A = A * P) :
    cut (P * V) A = cut V (A * P) := by
  have h : P * A * P = A * P := by rw [commute, Matrix.mul_assoc, project]
  simp only [cut, Matrix.conjTranspose_mul, adjoint]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ P A, Matrix.mul_assoc Vᴴ (P * A) P, h]

theorem resolve (s : Finset ι) (P : ι → Op) (V : Frame 3) (A : Op)
    (identity : ∑ i ∈ s, P i = 1)
    (adjoint : ∀ i ∈ s, (P i)ᴴ = P i)
    (project : ∀ i ∈ s, P i * P i = P i)
    (commute : ∀ i ∈ s, P i * A = A * P i) :
    cut V A = ∑ i ∈ s, cut (P i * V) A := by
  have h : ∑ i ∈ s, cut (P i * V) A = ∑ i ∈ s, cut V (A * P i) :=
    sum_congr rfl fun i hi => sector_cut V A (P i) (adjoint i hi)
      (project i hi) (commute i hi)
  rw [h]
  simp only [cut, ← Matrix.sum_mul, ← Matrix.mul_sum, identity, Matrix.mul_one]

theorem centered_resolution (s : Finset ι) (P : ι → Op) (V : Frame 3) (A : Op)
    (identity : ∑ i ∈ s, P i = 1)
    (adjoint : ∀ i ∈ s, (P i)ᴴ = P i)
    (project : ∀ i ∈ s, P i * P i = P i)
    (commute : ∀ i ∈ s, P i * A = A * P i) :
    centered (cut V A) = ∑ i ∈ s, centered (cut (P i * V) A) := by
  rw [resolve s P V A identity adjoint project commute, center_sum]

def probability (V : Frame 3) (P : Op) : ℝ :=
  mean (P * V) 1 / 3

theorem probability_nonneg (V : Frame 3) (P : Op) :
    0 ≤ probability V P := by
  have h := trace_norm (P * V)ᴴ
  rw [Matrix.conjTranspose_conjTranspose] at h
  simp only [probability, mean, cut, Matrix.mul_one]
  exact div_nonneg h (by norm_num)

theorem probability_sum (s : Finset ι) (P : ι → Op) (V : Frame 3)
    (isometry : Vᴴ * V = 1) (identity : ∑ i ∈ s, P i = 1)
    (adjoint : ∀ i ∈ s, (P i)ᴴ = P i)
    (project : ∀ i ∈ s, P i * P i = P i) :
    ∑ i ∈ s, probability V (P i) = 1 := by
  have h := resolve s P V 1 identity adjoint project
    (fun i _ => by rw [Matrix.one_mul, Matrix.mul_one])
  simp only [probability, mean, div_eq_mul_inv, ← Finset.sum_mul, ← re_sum, ← Matrix.trace_sum, ← h]
  norm_num [cut, isometry, Matrix.trace_one]

theorem weighted_triangle {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (s : Finset ι) (p : ι → ℝ) (sector : ι → H) (main observed : H)
    (δ ε a b : ℝ) (nonneg : ∀ i ∈ s, 0 ≤ p i)
    (total : ∑ i ∈ s, p i = δ) (mass : δ ≤ 1)
    (decomp : observed = (1-δ) • main + ∑ i ∈ s, (p i) • (sector i))
    (error : ‖observed‖ ≤ ε) (lower : a ≤ ‖main‖)
    (upper : ∀ i ∈ s, ‖sector i‖ ≤ b) :
    (1-δ)*a ≤ ε + δ*b := by
  have hrest : ‖∑ i ∈ s, p i • sector i‖ ≤ δ*b := by
    refine (norm_sum_le s _).trans ?_
    rw [← total, Finset.sum_mul]
    apply sum_le_sum
    intro i hi
    rw [norm_smul, Real.norm_of_nonneg (nonneg i hi)]
    exact mul_le_mul_of_nonneg_left (upper i hi) (nonneg i hi)
  have h := norm_sub_le observed (∑ i ∈ s, p i • sector i)
  rw [decomp, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr mass),
    ← decomp] at h
  exact (mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr mass)).trans
    (h.trans (add_le_add error hrest))

theorem linear_tradeoff (m n δ ε a b : ℝ) (pos : 0 < a)
    (leak : 0 ≤ δ) (err : 0 ≤ ε)
    (energy : (1-δ)*a ≤ ε + δ*b)
    (first : 1 < n*a) (second : b < (m-1)*a) :
    1 < m*δ + n*ε := by
  apply lt_of_mul_lt_mul_left _ pos.le
  rcases leak.eq_or_lt with h | h
  · rw [← h] at energy ⊢
    have e : 0 < ε := by linarith only [energy, pos]
    linarith only [energy, mul_lt_mul_of_pos_left first e]
  · linarith only [energy, mul_lt_mul_of_pos_left second h,
      mul_le_mul_of_nonneg_left first.le err]

theorem square_tradeoff (m n δ ε a b d u : ℝ)
    (hm : 1 ≤ m) (hn : 0 ≤ n) (ha : 0 ≤ a)
    (leak : 0 ≤ δ) (err : 0 ≤ ε)
    (energy : (1-δ)*a ≤ ε + δ*b)
    (main : d ≤ a^2) (other : b^2 ≤ u)
    (first : 1 < n^2*d) (second : u < (m-1)^2*d) :
    1 < m*δ + n*ε := by
  have f : 1 < n*a := by
    by_contra! h
    linarith only [first, mul_le_mul_of_nonneg_left main (sq_nonneg n),
      mul_le_mul h h (mul_nonneg hn ha) (by norm_num : (0:ℝ) ≤ 1)]
  have e : 0 < a := by
    rcases ha.eq_or_lt with h | h
    · rw [← h] at f
      linarith only [f]
    · exact h
  refine linear_tradeoff m n δ ε a b e leak err energy f ?_
  by_contra! h
  have v := mul_nonneg (sub_nonneg.mpr hm) ha
  linarith only [second, other, mul_le_mul_of_nonneg_left main (sq_nonneg (m-1)),
    mul_le_mul h h v (v.trans h)]

theorem simplex (A : Q733.Relaxed.W → ℝ) (ε : ℝ)
    (a : A 0 = 1) (z : Q733.Relaxed.D 3 A 0 = 0)
    (shadow : 0 ≤ Q733.Relaxed.S 3 A 0 + Q733.Relaxed.S 3 A 1)
    (s : Q733.Relaxed.D 3 A 1 ≤ 21*ε^2)
    (t : Q733.Relaxed.D 3 A 2 ≤ 189*ε^2) :
    5*A 1 + A 2 + 3*A 3 ≤ 1 + 462*ε^2 := by
  have h := Q733.Relaxed.balance 3 A
  linarith only [h, a, z, shadow, s, t]

/-- The sixteen characters resolve projectors with range dimension two.
Their trace and trace-square estimates suffice for this bound. -/
theorem sixteen (t e : Fin 16 → ℝ) (mass : ∑ i, t i = 3)
    (rankTwo : ∀ i, (t i)^2 ≤ 2*e i) :
    (1 : ℝ)/32 ≤ ∑ i, (e i/3 - (t i/3)^2) := by
  have h (i : Fin 16) : t i/48 - 1/512 ≤ e i/3 - (t i/3)^2 := by
    linarith only [rankTwo i, sq_nonneg (t i - 3/16)]
  have u := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mass] at u ⊢
  norm_num at u ⊢
  linarith only [u]

theorem response_bound (q B : ℝ) (unit : q ≤ 1) (blocks : 2*B ≤ 1+q) :
    3*B - q ≤ 2 := by
  linarith only [unit, blocks]

theorem short_check (r δ : ℝ) (miss : 1-r ≤ 2*δ) (cap : r^2 ≤ 9/10) :
    1 < 39*δ := by
  by_contra! h
  have f : 37/39 ≤ r := by linarith only [miss, h]
  have u : (0 : ℝ) ≤ 37/39 := by norm_num
  linarith only [cap, mul_le_mul f f u (u.trans f)]

end
end Q733.Proximity
