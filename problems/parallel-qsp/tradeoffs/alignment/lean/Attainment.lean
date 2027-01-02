import Profiles

/-!
# Sharpness at every real budget

The first list is constant. The second list has a raised prefix.
The height is capped at one, and any unused mass is shared equally.
-/

noncomputable section
open Finset
namespace Alignment

variable {k j : ℕ} {S : ℝ}

def height (S : ℝ) (j : ℕ) : ℝ := if (j:ℝ) ≤ S then 1 else S/j

def witness (k : ℕ) (S : ℝ) (j i : ℕ) : ℝ :=
  mark j i * height S j + (S-min (j:ℝ) S)/k

theorem height_bounds (hS : 0 ≤ S) (j : ℕ) : 0 ≤ height S j ∧ height S j ≤ 1 := by
  unfold height
  split
  · exact ⟨zero_le_one,le_rfl⟩
  next h =>
    have u := lt_of_not_ge h
    exact ⟨div_nonneg hS (Nat.cast_nonneg _),(div_le_one (lt_of_le_of_lt hS u)).mpr u.le⟩

theorem height_mass (hS : 0 ≤ S) (j : ℕ) :
    (j:ℝ)*height S j = min (j:ℝ) S := by
  unfold height
  split
  next h => rw [min_eq_left h,mul_one]
  next h =>
    have u := lt_of_not_ge h
    rw [min_eq_right u.le, mul_div_cancel₀ _ (lt_of_le_of_lt hS u).ne']

theorem constant_ordered (k : ℕ) (hS : 0 ≤ S) :
    Ordered k (fun _ => S/k) := by
  refine ⟨fun _ _ => div_nonneg hS (Nat.cast_nonneg _),?_⟩
  intro i j _ _
  exact ⟨le_rfl, by simp⟩

theorem witness_ordered (k j : ℕ) (hS : 0 ≤ S) : Ordered k (witness k S j) := by
  obtain ⟨a,b⟩ := height_bounds hS j
  have c : 0 ≤ (S-min (j:ℝ) S)/k :=
    div_nonneg (sub_nonneg.mpr (min_le_right _ _)) (Nat.cast_nonneg _)
  constructor
  · intro i _
    exact add_nonneg (mul_nonneg (by unfold mark; split <;> norm_num) a) c
  · intro u v h _
    unfold witness mark
    by_cases hu : u < j
    · rw [if_pos hu,one_mul]
      by_cases hv : v < j
      · rw [if_pos hv,one_mul,sub_self]
        exact ⟨le_rfl,zero_le_one⟩
      · rw [if_neg hv,zero_mul,zero_add]
        exact ⟨le_add_of_nonneg_left a, by linarith only [b]⟩
    · rw [if_neg hu,if_neg (by omega : ¬ v < j),sub_self]
      exact ⟨le_rfl,zero_le_one⟩

theorem constant_total (hk : 0 < k) (S : ℝ) :
    total k (fun _ => S/k) = S := by
  rw [total,sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _
    (Nat.cast_pos.mpr hk : (0:ℝ) < k).ne']

theorem witness_total (hk : 0 < k) (hS : 0 ≤ S) (hj : j ≤ k) :
    total k (witness k S j) = S := by
  unfold total witness
  rw [sum_add_distrib,← sum_mul,mark_sum hj,height_mass hS,
    sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _
      (Nat.cast_pos.mpr hk : (0:ℝ) < k).ne']
  ring

theorem witness_gain (hk : 0 < k) (hS : 0 ≤ S) (hj : j ≤ k) :
    D k (witness k S j) (fun _ => S/k) = gain k S j := by
  have h := (height_bounds hS j).1
  have a : 0 ≤ min (j:ℝ) S := le_min (Nat.cast_nonneg _) hS
  have e : ∀ i ∈ range k, max 0 (witness k S j i - S/k) =
      mark j i * (height S j * factor k j) := by
    intro i _
    unfold witness mark
    by_cases b : i < j
    · rw [if_pos b,one_mul,one_mul]
      have v : height S j + (S-min (j:ℝ) S)/k - S/k = height S j * factor k j := by
        rw [← height_mass hS]
        unfold factor
        ring
      rw [v,max_eq_right (mul_nonneg h (factor_nonneg hk hj))]
    · rw [if_neg b,zero_mul,zero_mul,zero_add,max_eq_left]
      exact sub_nonpos.mpr
        (div_le_div_of_nonneg_right (sub_le_self _ a) (Nat.cast_nonneg k))
  unfold D gain
  rw [sum_congr rfl e,← sum_mul,mark_sum hj,← mul_assoc,height_mass hS]

theorem attained (hk : 0 < k) (hS : 0 ≤ S) :
    ∃ f g, Ordered k f ∧ Ordered k g ∧ total k f = S ∧ total k g = S ∧
      S - overlap k f g = E k S := by
  obtain ⟨j,hj,v⟩ := E_attained k S
  have h := witness_total hk hS hj
  refine ⟨witness k S j,fun _ => S/k,witness_ordered _ _ hS,
    constant_ordered _ hS,h,constant_total hk _,?_⟩
  have a := witness_gain hk hS hj
  rw [D_eq,h] at a
  exact a.trans v.symm

end Alignment
