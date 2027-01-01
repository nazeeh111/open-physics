import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# The six-distance shell

Contrasts have zero sum and unit positive and negative parts. All constants in the
strict comparison are rational. The distances may attain either endpoint.
-/

noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace Saari.Shell

def h : ℝ := 1237 / 1000
def freqSq : ℝ := (1 + h⁻¹ ^ 2) / (1 + h)
def err : ℝ := (h ^ 3 - 1) / (1 + h ^ 2)
def cosMax : ℝ := 1 - 1 / (2 * h ^ 2)

lemma freqSq_pos : 0 < freqSq := by norm_num [freqSq, h]
lemma err_pos : 0 < err := by norm_num [err, h]
lemma cosMax_pos : 0 < cosMax := by norm_num [cosMax, h]

def Balanced (c : Fin 4 → ℝ) : Prop := (∑ i, c i) = 0 ∧ (∑ i, |c i|) = 2

def energy (c : Fin 4 → ℝ) : ℝ := ∑ i, (c i) ^ 2

/-- Lower bound for the squared length of a contrast in the shell. -/
def floorSq (T : ℝ) : ℝ := 1 - h ^ 2 + h ^ 2 * T / 2

/-- Squared residual bound for the star centered at a vertex with coefficient of magnitude a. -/
def capSq (T a : ℝ) : ℝ :=
  err ^ 2 * ((1 - cosMax) * (T - a ^ 2) + cosMax * (2 - a) ^ 2)

private lemma three_entries (a x y z : ℝ) (ha : 0 ≤ a)
    (hs : a + x + y + z = 0) (ht : a + |x| + |y| + |z| = 2) :
    1 ≤ a ∨ (1 - a) ^ 2 + 1 / 2 ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  by_cases h1 : 1 ≤ a
  · exact Or.inl h1
  right
  have hm : (1-a)^2 ≤ 1 := by
    nlinarith [mul_nonneg ha (show 0 ≤ 1-a by linarith)]
  have hp (u v w : ℝ) (hu : u = 1-a) (hv : v+w = -1) :
      (1-a)^2 + 1/2 ≤ u^2 + v^2 + w^2 := by
    rw [hu]
    linarith [sq_nonneg (v-w), congrArg (fun b : ℝ => b^2) hv]
  have hn (u v w : ℝ) (hu : u = -1) (hv : v+w = 1-a) :
      (1-a)^2 + 1/2 ≤ u^2 + v^2 + w^2 := by
    rw [hu]
    linarith [sq_nonneg (v-w), congrArg (fun b : ℝ => b^2) hv]
  rcases le_total 0 x with hx | hx
  all_goals rcases le_total 0 y with hy | hy
  all_goals rcases le_total 0 z with hz | hz
  all_goals
    simp only [abs_of_nonneg, abs_of_nonpos, hx, hy, hz] at ht
  · linarith
  · linarith [hn z x y (by linarith) (by linarith)]
  · linarith [hn y x z (by linarith) (by linarith)]
  · exact hp x y z (by linarith) (by linarith)
  · exact hn x y z (by linarith) (by linarith)
  · linarith [hp y x z (by linarith) (by linarith)]
  · linarith [hp z x y (by linarith) (by linarith)]
  · linarith

lemma energy_ge {c : Fin 4 → ℝ} (hc : Balanced c) : 1 ≤ energy c := by
  have hm := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 4 => (1:ℝ)) (fun i => |c i|)
  simp only [one_mul, hc.2, one_pow, sq_abs, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hm
  norm_num at hm
  unfold energy
  linarith

private lemma energy_vertex {c : Fin 4 → ℝ} (hc : Balanced c) (j : Fin 4) :
    1 ≤ |c j| ∨ (c j)^2 + (1 - |c j|)^2 + 1 / 2 ≤ energy c := by
  let e := Equiv.swap (0 : Fin 4) j
  have hs := (Equiv.sum_comp e c).trans hc.1
  have ht := (Equiv.sum_comp e (fun i => |c i|)).trans hc.2
  have hu := Equiv.sum_comp e (fun i => (c i)^2)
  have hz : e 0 = j := Equiv.swap_apply_left _ _
  rw [Fin.sum_univ_four, hz] at hs ht hu
  unfold energy
  rw [← hu]
  rcases le_total 0 (c j) with hj | hj
  · rw [abs_of_nonneg hj] at ht ⊢
    rcases three_entries (c j) _ _ _ hj hs ht with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  · rw [abs_of_nonpos hj] at ht ⊢
    have H := three_entries (-c j) (-c (e 1)) (-c (e 2)) (-c (e 3))
      (neg_nonneg.mpr hj) (by linarith) (by simpa only [abs_neg] using ht)
    rcases H with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)

private lemma gap_aux (T a : ℝ) (hT : 1 ≤ T) (ha : a ≤ 2)
    (hv : 1 ≤ a ∨ a^2 + (1 - a)^2 + 1/2 ≤ T) : capSq T a + 3/5000 < floorSq T := by
  norm_num [capSq, floorSq, err, cosMax, h]
  rcases hv with ha1 | hT'
  · linarith only [hT, ha1, ha, mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr ha)]
  · linarith only [hT', ha, sq_nonneg (a - 396071/1000000)]

/-- A rational completion of the square. The gap is positive even for unequal masses. -/
lemma gap_margin {c : Fin 4 → ℝ} (hc : Balanced c) (j : Fin 4) :
    capSq (energy c) |c j| + 3/5000 < floorSq (energy c) := by
  have hT := energy_ge hc
  have ha : |c j| ≤ 2 := by
    rw [← hc.2]
    exact single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _) (mem_univ j)
  apply gap_aux _ _ hT ha
  rw [sq_abs]
  exact energy_vertex hc j

lemma strict_gap {c : Fin 4 → ℝ} (hc : Balanced c) (j : Fin 4) :
    capSq (energy c) |c j| < floorSq (energy c) := by
  linarith only [gap_margin hc j]

lemma floor_pos {c : Fin 4 → ℝ} (hc : Balanced c) : 0 < floorSq (energy c) := by
  unfold floorSq h
  linarith [energy_ge hc]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def InShell (x : Fin 4 → E) : Prop :=
  ∀ i j, i ≠ j → 1 ≤ ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ h

def combine (c : Fin 4 → ℝ) (x : Fin 4 → E) : E := ∑ i, c i • x i

lemma contrast_identity {c : Fin 4 → ℝ} (hc : Balanced c) (x : Fin 4 → E) :
    (∑ i, ∑ j, c i * c j * ‖x i - x j‖ ^ 2) = -2 * ‖combine c x‖ ^ 2 := by
  have hsplit (i j : Fin 4) :
      c i * c j * ‖x i - x j‖ ^ 2 =
      (c i * ‖x i‖ ^ 2 * c j + c i * (c j * ‖x j‖ ^ 2)) -
       2 * ⟪c i • x i, c j • x j⟫ := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [hsplit, sum_sub_distrib, sum_add_distrib]
  simp only [← mul_sum, ← sum_mul, hc.1, mul_zero, zero_mul, zero_add, sum_const_zero,
    ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq, combine]
  ring

private lemma signed_edge (u v r : ℝ) (hr : 1 ≤ r) (hr' : r ≤ h) :
    u * v * r ^ 2 ≤ (1 + h^2)/2 * (u*v) + (h^2 - 1)/2 * (|u| * |v|) := by
  rw [← abs_mul]
  have h1 : 1 ≤ r^2 := by nlinarith
  have h2 : r^2 ≤ h^2 := by nlinarith
  rcases le_total 0 (u*v) with hp | hp
  · rw [abs_of_nonneg hp]
    linarith [mul_le_mul_of_nonneg_left h2 hp]
  · rw [abs_of_nonpos hp]
    linarith [mul_le_mul_of_nonpos_left h1 hp]

/-- Weighted squared-distance identity with different estimates on like and opposite signs. -/
theorem contrast_lower {c : Fin 4 → ℝ} (hc : Balanced c) {x : Fin 4 → E}
    (hx : InShell x) : floorSq (energy c) ≤ ‖combine c x‖ ^ 2 := by
  have hb (i j : Fin 4) : c i * c j * ‖x i - x j‖ ^ 2 ≤
      ((1+h^2)/2 * (c i*c j) + (h^2-1)/2 * (|c i| * |c j|))
        - if i = j then h^2 * c i^2 else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [sub_self, norm_zero, if_true, ← sq, sq_abs]
      exact le_of_eq (by ring)
    · rw [if_neg hij, sub_zero]
      exact signed_edge _ _ _ (hx i j hij).1 (hx i j hij).2
  have hs := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => hb i j))
  rw [contrast_identity hc] at hs
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, if_true, ← mul_sum,
    ← sum_mul, hc.1, hc.2, zero_mul, mul_zero, zero_add, sum_const_zero] at hs
  unfold floorSq energy
  linarith

end Saari.Shell
