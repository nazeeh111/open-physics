import Battery.Positive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positivity and arbitrary-site deletion bounds

A local activity bound implies strict positivity at every volume.  The proof uses the
actual disjoint-family sum, including the empty family, with no assumed recurrence.
-/

noncomputable section
open Finset
namespace Battery.Positive

variable {ι J : Type*}

/-- Weight used in the site estimate. -/
def weight (k : ℝ) (T : Finset ι) : ℝ := Real.exp (T.card / k)

theorem weight_pos (k : ℝ) (T : Finset ι) : 0 < weight k T := Real.exp_pos _

theorem one_le_weight {k : ℝ} (hk : 0 ≤ k) (T : Finset ι) : 1 ≤ weight k T :=
  Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) hk)

theorem weight_erase [DecidableEq ι] (k : ℝ) {i : ι} {T : Finset ι} (hi : i ∈ T) :
    weight k (T.erase i) * Real.exp (1 / k) = weight k T := by
  unfold weight
  rw [← Real.exp_add, ← add_div, ← Nat.cast_add_one, card_erase_add_one hi]

theorem exp_margin {k : ℝ} (hk : 1 ≤ k) : Real.exp (-(1 / k)) ≤ 1 - 1 / (8 * k) := by
  have hk' : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hx : 1 / k ≤ 1 := (div_le_iff₀ hk').mpr (by simpa using hk)
  have hx' : 0 < 1 / k := by positivity
  have hy : 1 / (8 * k) = (1 / k) / 8 := by ring
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _), hy]
  calc
    1 ≤ (1 - 1 / k / 8) * (1 / k + 1) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)

variable [DecidableEq ι]

/-- Hypotheses on the scalar activities.  They may vanish. -/
structure Small (S : Finset J) (U : J → Finset ι) (a : J → ℝ) (k : ℝ) : Prop where
  locality : 1 ≤ k
  nonempty : ∀ j ∈ S, (U j).Nonempty
  nonneg : ∀ j ∈ S, 0 ≤ a j
  site : ∀ i, (∑ j ∈ S with i ∈ U j, a j * weight k (U j)) ≤ 1 / (8 * k)

variable {S : Finset J} {U : J → Finset ι} {a : J → ℝ} {k : ℝ}

theorem Small.kpos (h : Small S U a k) : 0 < k := lt_of_lt_of_le zero_lt_one h.locality

theorem Small.through_le (h : Small S U a k) (V : Finset ι) (i : ι) :
    (∑ j ∈ through S U V i, a j * weight k (U j)) ≤ 1 / (8 * k) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (h.site i)
  · intro j hj
    exact mem_filter.mpr ⟨(mem_through.mp hj).1, (mem_through.mp hj).2.1⟩
  · exact fun j hj _ => mul_nonneg (h.nonneg j (mem_filter.mp hj).1) (weight_pos _ _).le

private theorem erase_sdiff_same {i : ι} {T : Finset ι} (V : Finset ι) (hi : i ∈ T) :
    V.erase i \ T = V \ T := by
  rw [erase_sdiff_comm, erase_eq_of_not_mem]
  exact fun h => (mem_sdiff.mp h).2 hi

private theorem erase_sdiff_erase_same {i : ι} {T : Finset ι} (V : Finset ι) (hi : i ∈ T) :
    V.erase i \ T.erase i = V \ T := by
  rw [← erase_sdiff_distrib, erase_eq_of_not_mem]
  exact fun h => (mem_sdiff.mp h).2 hi

variable [DecidableEq J]

/-- The loss in the recurrence at a single site is at most the weighted load times the
partition function with that site deleted. -/
private theorem Small.loss (h : Small S U a k) (V : Finset ι) (i : ι)
    (hp : 0 < Z S U a (V.erase i))
    (hb : ∀ T, Z S U a (V.erase i \ T) ≤ weight k T * Z S U a (V.erase i)) :
    (∑ j ∈ through S U V i, a j * Z S U a (V \ U j)) ≤
      1 / (8 * k) * Z S U a (V.erase i) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.through_le V i) hp.le)
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hjs, hij, -⟩ := mem_through.mp hj
  rw [mul_assoc, ← erase_sdiff_same V hij]
  exact mul_le_mul_of_nonneg_left (hb _) (h.nonneg j hjs)

/-- Simultaneous induction.  Positivity at the smaller volumes permits multiplication by
the site estimate.  Deletion of a full support follows by iterating single-site deletion. -/
theorem Small.positive_deletion (h : Small S U a k) (V : Finset ι) :
    0 < Z S U a V ∧ ∀ T, Z S U a (V \ T) ≤ weight k T * Z S U a V := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    have step : ∀ i ∈ V, Real.exp (-(1 / k)) * Z S U a (V.erase i) ≤ Z S U a V := by
      intro i hi
      obtain ⟨hp, hb⟩ := ih _ (erase_ssubset hi)
      have hl := h.loss V i hp hb
      rw [Z_recurrence S U a V i]
      refine le_trans (mul_le_mul_of_nonneg_right (exp_margin h.locality) hp.le) ?_
      rw [sub_mul, one_mul]
      exact sub_le_sub_left hl _
    have hp : 0 < Z S U a V := by
      rcases V.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · rw [Z_empty a h.nonempty]
        exact zero_lt_one
      · exact lt_of_lt_of_le
          (mul_pos (Real.exp_pos _) (ih _ (erase_ssubset hi)).1) (step i hi)
    refine ⟨hp, fun T => ?_⟩
    by_cases hd : Disjoint V T
    · rw [sdiff_eq_self_of_disjoint hd]
      exact le_mul_of_one_le_left hp.le (one_le_weight h.kpos.le T)
    obtain ⟨i, hi, hit⟩ := not_disjoint_iff.mp hd
    have hs := step i hi
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hs
    calc
      _ = Z S U a (V.erase i \ T.erase i) := by rw [erase_sdiff_erase_same V hit]
      _ ≤ weight k (T.erase i) * Z S U a (V.erase i) :=
          (ih _ (erase_ssubset hi)).2 _
      _ ≤ weight k (T.erase i) * (Real.exp (1 / k) * Z S U a V) :=
          mul_le_mul_of_nonneg_left hs (weight_pos _ _).le
      _ = _ := by rw [← mul_assoc, weight_erase k hit]

theorem Small.positive (h : Small S U a k) (V : Finset ι) : 0 < Z S U a V :=
  (h.positive_deletion V).1

theorem Small.deletion (h : Small S U a k) (V T : Finset ι) :
    Z S U a (V \ T) ≤ weight k T * Z S U a V :=
  (h.positive_deletion V).2 T

theorem Small.ratio (h : Small S U a k) (V : Finset ι) (i : ι) :
    Real.exp (-(1 / k)) ≤ Z S U a V / Z S U a (V.erase i) := by
  have hdel := h.deletion V {i}
  rw [sdiff_singleton_eq_erase, weight, card_singleton, Nat.cast_one] at hdel
  rw [le_div_iff₀ (h.positive _), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact hdel

end Battery.Positive
