import Saari.Geometry
import Saari.Mechanics

/-!
# A Newtonian force estimate independent of the mass ratios

Subtract the restoring force of one common oscillator. Each source body
contributes a weighted sum along three rays. We keep the diagonal term
separate when estimating the square of that sum.
-/
noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace Saari.Shell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ray (x : E) : E := (1 - freqSq⁻¹ / ‖x‖ ^ 3) • x

private lemma ray_radial (r : ℝ) (hr : 1 ≤ r) (hr' : r ≤ h) :
    |1 - freqSq⁻¹ / r ^ 3| * r ≤ err := by
  have hp : 0 < r := by linarith
  have hsq : 1 ≤ r ^ 2 := by nlinarith
  have hsq' : r ^ 2 ≤ h ^ 2 := by nlinarith
  have hk := (inv_pos.mpr freqSq_pos).le
  have h1 := div_le_div_of_nonneg_left hk (by norm_num : (0:ℝ) < 1) hsq
  have h2 := div_le_div_of_nonneg_left hk (by positivity : 0 < r ^ 2) hsq'
  have hl : 1 - freqSq⁻¹ / 1 = -err := by norm_num [freqSq, h, err]
  have hu : h - freqSq⁻¹ / h ^ 2 = err := by norm_num [freqSq, h, err]
  have hid : (1 - freqSq⁻¹ / r ^ 3) * r = r - freqSq⁻¹ / r ^ 2 := by
    rw [sub_mul, one_mul, div_mul_eq_mul_div, pow_succ r 2,
      mul_div_mul_right _ _ hp.ne']
  have ht : |1 - freqSq⁻¹ / r ^ 3| * r = |r - freqSq⁻¹ / r^2| := by
    rw [← hid, abs_mul, abs_of_pos hp]
  rw [ht]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma cosine_ordered (r s : ℝ) (hs : 1 ≤ s) (hsr : s ≤ r) (hr : r ≤ h) :
    r^2+s^2-1 ≤ 2 * cosMax * r*s := by
  have h0 : 0 ≤ s := by linarith
  have hm := mul_le_mul_of_nonneg_right hr h0
  have h1 : r-s ≤ 1/h := by unfold h at *; linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hsr)
  unfold cosMax
  unfold h at *
  linarith

private lemma cosine_rule (x y : E)
    (hx : 1 ≤ ‖x‖ ∧ ‖x‖ ≤ h) (hy : 1 ≤ ‖y‖ ∧ ‖y‖ ≤ h)
    (hd : 1 ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ h) :
    |⟪x, y⟫| ≤ cosMax * ‖x‖ * ‖y‖ := by
  have hd1 : 1 ≤ ‖x-y‖^2 := by nlinarith [hd.1]
  have hd2 : ‖x-y‖^2 ≤ h^2 := by nlinarith [hd.2, norm_nonneg (x-y)]
  rw [norm_sub_sq_real] at hd1 hd2
  have hh : h^2 < 2 := by norm_num [h]
  have hp : 0 ≤ ⟪x, y⟫ := by nlinarith [hx.1, hy.1]
  rw [abs_of_nonneg hp]
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · linarith [cosine_ordered _ _ hx.1 hxy hy.2]
  · linarith [cosine_ordered _ _ hy.1 hyx hx.2]

private lemma ray_pair (x y : E) (hx : 1 ≤ ‖x‖ ∧ ‖x‖ ≤ h)
    (hy : 1 ≤ ‖y‖ ∧ ‖y‖ ≤ h) (hd : 1 ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ h) :
    |⟪ray x, ray y⟫| ≤ err ^ 2 * cosMax := by
  unfold ray
  rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul]
  let a := |1 - freqSq⁻¹ / ‖x‖ ^ 3|
  let b := |1 - freqSq⁻¹ / ‖y‖ ^ 3|
  have ht : a * ‖x‖ * (b * ‖y‖) ≤ err * err := mul_le_mul
    (ray_radial _ hx.1 hx.2) (ray_radial _ hy.1 hy.2) (by unfold b; positivity) err_pos.le
  calc
    _ ≤ a * (b * (cosMax * ‖x‖ * ‖y‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (cosine_rule x y hx hy hd) (abs_nonneg _)) (abs_nonneg _)
    _ = a * ‖x‖ * (b * ‖y‖) * cosMax := by ring
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right ht cosMax_pos.le

def star (c : Fin 4 → ℝ) (x : Fin 4 → E) (j : Fin 4) : E :=
  ∑ i ∈ univ.erase j, c i • ray (x i - x j)

private lemma star_pair (c : Fin 4 → ℝ) {x : Fin 4 → E} (hx : InShell x) (j i k : Fin 4)
    (hi : i ≠ j) (hk : k ≠ j) :
    ⟪c i • ray (x i-x j), c k • ray (x k-x j)⟫ ≤
      err^2 * (cosMax * (|c i| * |c k|) + if i = k then (1-cosMax) * c i^2 else 0) := by
  by_cases hik : i = k
  · subst k
    rw [if_pos rfl, ← sq, sq_abs, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have h1 : ‖ray (x i-x j)‖ ≤ err := by
      rw [ray, norm_smul, Real.norm_eq_abs]
      exact ray_radial _ (hx i j hi).1 (hx i j hi).2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg (c i))]
  · have hd : 1 ≤ ‖(x i-x j)-(x k-x j)‖ ∧ ‖(x i-x j)-(x k-x j)‖ ≤ h := by
      rw [sub_sub_sub_cancel_right]
      exact hx i k hik
    have hr := ray_pair _ _ (hx i j hi) (hx k j hk) hd
    rw [if_neg hik, add_zero, real_inner_smul_left, real_inner_smul_right]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    linarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg (abs_nonneg (c i)) (abs_nonneg (c k)))]

theorem star_bound (c : Fin 4 → ℝ) (hc : Balanced c) {x : Fin 4 → E} (hx : InShell x)
    (j : Fin 4) : ‖star c x j‖ ^ 2 ≤ capSq (energy c) |c j| := by
  let S := (univ : Finset (Fin 4)).erase j
  have hs := sum_le_sum (s := S) (fun i hi =>
    sum_le_sum (s := S) (fun k hk =>
      star_pair c hx j i k (mem_erase.mp hi).1 (mem_erase.mp hk).1))
  rw [← real_inner_self_eq_norm_sq, star, sum_inner]
  simp_rw [inner_sum]
  apply hs.trans
  have ha : ∑ i ∈ S, |c i| = 2 - |c j| := by
    rw [show S = univ.erase j from rfl, sum_erase_eq_sub (mem_univ j), hc.2]
  have ht : ∑ i ∈ S, c i ^ 2 = energy c - c j^2 := sum_erase_eq_sub (mem_univ j)
  have hrow (i : Fin 4) (hi : i ∈ S) :
      (∑ k ∈ S, err ^ 2 * (cosMax * (|c i| * |c k|) +
        if i = k then (1 - cosMax) * c i ^ 2 else 0)) =
      err ^ 2 * (cosMax * (|c i| * (2 - |c j|)) + (1-cosMax) * c i ^ 2) := by
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ha, sum_ite_eq, if_pos hi]
  rw [sum_congr (s₂ := S) rfl hrow, ← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul,
    ha, ← mul_sum, ht, capSq, sq_abs]
  exact le_of_eq (by ring)

lemma combine_shift {c : Fin 4 → ℝ} (hc : Balanced c) (x : Fin 4 → E) (b : E) :
    combine c (fun i => x i - b) = combine c x := by
  simp only [combine, smul_sub, sum_sub_distrib, ← sum_smul, hc.1, zero_smul, sub_zero]

/-- Exact decomposition under the original, unscaled Newtonian acceleration. -/
lemma star_decomposition {m c : Fin 4 → ℝ} (hm : ∑ i, m i = 1) (hc : Balanced c)
    (x : Fin 4 → E) :
    freqSq⁻¹ • combine c (Mechanics.acceleration 1 m x) + combine c x =
      ∑ j, m j • star c x j := by
  have hr (j : Fin 4) : star c x j = ∑ i, c i • ray (x i - x j) := by
    rw [star, sum_erase_eq_sub (mem_univ j)]
    simp [ray]
  have hq : combine c x = ∑ j, m j • combine c (fun i => x i - x j) := by
    simp_rw [combine_shift hc, ← sum_smul, hm, one_smul]
  rw [hq]
  simp only [combine, Mechanics.acceleration, smul_sum, hr]
  rw [sum_comm (s := univ) (t := univ) (f := fun i j =>
    freqSq⁻¹ • c i • ((-((1:ℝ) * m j)) / ‖x i - x j‖ ^ 3) • (x i-x j))]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [ray, smul_smul, ← add_smul]
  congr 1
  ring

theorem residual_lt {m c : Fin 4 → ℝ} (hm : ∑ i, m i = 1) (hp : ∀ i, 0 < m i)
    (hc : Balanced c) {x y : Fin 4 → E} (hx : InShell x) (hy : InShell y) :
    ‖freqSq⁻¹ • combine c (Mechanics.acceleration 1 m x) + combine c x‖ < ‖combine c y‖ := by
  rw [star_decomposition hm hc]
  refine (norm_sum_le _ _).trans_lt ?_
  calc
    _ < ∑ j, m j * ‖combine c y‖ := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro j _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hp j)]
      apply mul_lt_mul_of_pos_left _ (hp j)
      exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        ((star_bound c hc hx j).trans_lt ((strict_gap hc j).trans_le (contrast_lower hc hy)))
    _ = _ := by rw [← sum_mul, hm, one_mul]

/-- Acceleration errors are measured after subtracting an arbitrary
common acceleration. This allows the four points to be group centers. -/
def NearGravity (m : Fin 4 → ℝ) (x u : Fin 4 → E) : Prop :=
  ∃ b : E, ∀ i, ‖u i - Mechanics.acceleration 1 m x i - b‖ ≤ 1 / 10000

private lemma star_small (c : Fin 4 → ℝ) (hc : Balanced c)
    {x : Fin 4 → E} (hx : InShell x) (j : Fin 4) : ‖star c x j‖ ≤ 3/4 := by
  have hb (i : Fin 4) : ‖ray (x i - x j)‖ ≤ err := by
    by_cases hij : i = j
    · subst i
      simpa [ray] using err_pos.le
    · rw [ray, norm_smul, Real.norm_eq_abs]
      exact ray_radial _ (hx i j hij).1 (hx i j hij).2
  unfold star
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ univ.erase j, |c i| * err := by
      apply sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
    _ ≤ 2 * err := by
      rw [← sum_mul, sum_erase_eq_sub (mem_univ j), hc.2]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (abs_nonneg _)) err_pos.le
    _ ≤ 3/4 := by norm_num [err,h]

private lemma stable_star {c : Fin 4 → ℝ} (hc : Balanced c)
    {x y : Fin 4 → E} (hx : InShell x) (hy : InShell y) (j : Fin 4)
    {r : E} (hr : ‖r‖ ≤ 3/10000) :
    ‖star c x j + r‖ < ‖combine c y‖ := by
  have h₁ : ‖star c x j‖ ^ 2 + 3/5000 < ‖combine c y‖ ^ 2 := by
    linarith only [star_bound c hc hx j, gap_margin hc j, contrast_lower hc hy]
  have h₂ : ‖star c x j + r‖ ≤ ‖star c x j‖ + 3/10000 :=
    (norm_add_le _ _).trans (add_le_add le_rfl hr)
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  linarith only [h₁,h₃,star_small c hc hx j]

theorem perturbed_residual_lt {m c : Fin 4 → ℝ} (hm : ∑ i, m i = 1)
    (hp : ∀ i, 0 < m i) (hc : Balanced c) {x y u : Fin 4 → E}
    (hx : InShell x) (hy : InShell y) (hu : NearGravity m x u) :
    ‖freqSq⁻¹ • combine c u + combine c x‖ < ‖combine c y‖ := by
  obtain ⟨b,hb⟩ := hu
  let a := Mechanics.acceleration 1 m x
  let e := fun i => u i - a i - b
  let r := freqSq⁻¹ • combine c e
  have he : ‖combine c e‖ ≤ 2 * (1/10000) := by
    unfold combine
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, |c i| * (1/10000) := by
        apply sum_le_sum
        intro i _
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
      _ = _ := by rw [← sum_mul, hc.2]
  have hr : ‖r‖ ≤ 3/10000 := by
    rw [show r = freqSq⁻¹ • combine c e from rfl, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr freqSq_pos)]
    apply (mul_le_mul_of_nonneg_left he (inv_pos.mpr freqSq_pos).le).trans
    norm_num [freqSq,h]
  have hdiff : combine c e = combine c u - combine c a := by
    rw [show e = fun i => (u i - a i) - b from rfl, combine_shift hc]
    simp only [combine, smul_sub, sum_sub_distrib]
  have hsum : freqSq⁻¹ • combine c u + combine c x =
      ∑ j, m j • (star c x j + r) := by
    simp only [smul_add, sum_add_distrib, ← sum_smul, hm, one_smul]
    rw [← star_decomposition hm hc]
    change _ = (freqSq⁻¹ • combine c a + combine c x) + freqSq⁻¹ • combine c e
    rw [hdiff, smul_sub]
    abel
  rw [hsum]
  refine (norm_sum_le _ _).trans_lt ?_
  calc
    _ < ∑ j, m j * ‖combine c y‖ := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro j _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hp j)]
      exact mul_lt_mul_of_pos_left (stable_star hc hx hy j hr) (hp j)
    _ = _ := by rw [← sum_mul, hm, one_mul]

end Saari.Shell
