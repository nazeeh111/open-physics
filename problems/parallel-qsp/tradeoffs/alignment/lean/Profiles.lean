import Envelope

/-!
# Ordered profiles and their positive difference

Only the first k entries of a profile matter. The two canonical forms
are a unit prefix shifted by a constant and a prefix with one plateau
of intermediate height. Each is normalized to have total S.
-/

noncomputable section
open Finset
namespace Alignment

def Ordered (k : ℕ) (f : ℕ → ℝ) : Prop :=
  (∀ i < k, 0 ≤ f i) ∧
  ∀ i j, i ≤ j → j < k → f j ≤ f i ∧ f i - f j ≤ 1

def total (k : ℕ) (f : ℕ → ℝ) : ℝ := ∑ i ∈ range k, f i

def D (k : ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range k, max 0 (f i - g i)

def overlap (k : ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range k, min (f i) (g i)

def mark (j i : ℕ) : ℝ := if i < j then 1 else 0

def step (k : ℕ) (S : ℝ) (j i : ℕ) : ℝ := mark j i + (S-j)/k

def level (S : ℝ) (a b : ℕ) : ℝ := (S-a)/((b:ℝ)-a)

def terrace (S : ℝ) (a b i : ℕ) : ℝ :=
  if i < a then 1 else if i < b then level S a b else 0

def Canonical (k : ℕ) (S : ℝ) (f : ℕ → ℝ) : Prop :=
  (∃ j ≤ k, (j:ℝ) ≤ S ∧ f = step k S j) ∨
  (∃ a b : ℕ, (a:ℝ) ≤ S ∧ S < b ∧ b ≤ k ∧ f = terrace S a b)

variable {k j a b : ℕ} {S : ℝ} {f g : ℕ → ℝ}

theorem total_nonneg (hf : Ordered k f) : 0 ≤ total k f :=
  sum_nonneg fun i hi => hf.1 i (mem_range.mp hi)

theorem overlap_swap (k : ℕ) (f g : ℕ → ℝ) : overlap k f g = overlap k g f :=
  sum_congr rfl fun _ _ => min_comm _ _

theorem D_eq (k : ℕ) (f g : ℕ → ℝ) :
    D k f g = total k f - overlap k f g := by
  unfold D total overlap
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  rcases le_total (f i) (g i) with h|h
  · rw [min_eq_left h, sub_self, max_eq_left (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]

theorem D_swap (h : total k f = total k g) : D k f g = D k g f := by
  rw [D_eq, D_eq, h, overlap_swap]

theorem D_second (f : ℕ → ℝ) {p q : ℕ → ℝ}
    (h : ∀ i < k, p i ≤ q i) : D k f q ≤ D k f p :=
  sum_le_sum fun i hi => max_le_max le_rfl (sub_le_sub_left (h i (mem_range.mp hi)) _)

theorem mark_sum (h : j ≤ k) : ∑ i ∈ range k, mark j i = (j:ℝ) := by
  have z : (range k).filter (fun i => i < j) = range j := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  unfold mark
  rw [← sum_filter, z, sum_const, card_range, nsmul_eq_mul, mul_one]

theorem step_sum (hk : 0 < k) (S : ℝ) (h : j ≤ k) :
    total k (step k S j) = S := by
  have K : (0:ℝ) < k := Nat.cast_pos.mpr hk
  unfold total step
  rw [sum_add_distrib, mark_sum h, sum_const, card_range, nsmul_eq_mul]
  field_simp

theorem indices (ha : (a:ℝ) ≤ S) (hb : S < b) : a < b := by
  exact_mod_cast lt_of_le_of_lt ha hb

theorem level_nonneg (ha : (a:ℝ) ≤ S) (hb : S < b) : 0 ≤ level S a b :=
  div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (ha.trans hb.le))

theorem level_le_one (ha : (a:ℝ) ≤ S) (hb : S < b) : level S a b ≤ 1 :=
  (div_le_one (sub_pos.mpr (lt_of_le_of_lt ha hb))).mpr (sub_le_sub_right hb.le _)

theorem level_average (ha : (a:ℝ) ≤ S) (hb : S < b) : level S a b ≤ S/b := by
  have B : (0:ℝ) < b := lt_of_le_of_lt ((Nat.cast_nonneg _).trans ha) hb
  unfold level
  apply (div_le_div_iff₀ (sub_pos.mpr (lt_of_le_of_lt ha hb)) B).mpr
  linarith only [mul_nonneg (Nat.cast_nonneg a) (sub_nonneg.mpr hb.le)]

theorem level_lower (ha : (a:ℝ) ≤ S) (hb : S < b) (hk : b ≤ k) :
    (S-a)/k ≤ level S a b :=
  div_le_div_of_nonneg_left (sub_nonneg.mpr ha)
    (sub_pos.mpr (lt_of_le_of_lt ha hb))
    ((sub_le_self _ (Nat.cast_nonneg a)).trans (by exact_mod_cast hk))

theorem terrace_expand (S : ℝ) (hab : a ≤ b) (i : ℕ) :
    terrace S a b i = mark a i + (mark b i - mark a i) * level S a b := by
  unfold terrace mark
  by_cases ha : i < a
  · simp [ha, ha.trans_le hab]
  · by_cases hb : i < b <;> simp [ha,hb]

theorem terrace_sum (ha : (a:ℝ) ≤ S) (hb : S < b) (hk : b ≤ k) :
    total k (terrace S a b) = S := by
  have h := (indices ha hb).le
  have v := sub_pos.mpr (lt_of_le_of_lt ha hb)
  unfold total
  simp_rw [terrace_expand S h]
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, mark_sum hk, mark_sum (h.trans hk)]
  unfold level
  field_simp

theorem canonical_sum (hk : 0 < k) (hf : Canonical k S f) : total k f = S := by
  rcases hf with ⟨j,hj,_,rfl⟩ | ⟨a,b,ha,hb,h,rfl⟩
  · exact step_sum hk _ hj
  · exact terrace_sum ha hb h

theorem block_sum (ha : a ≤ k) (hb : b ≤ k) (w : ℝ) :
    ∑ i ∈ range k, (mark b i - mark a i)*w = ((b:ℝ)-a)*w := by
  rw [← sum_mul, sum_sub_distrib, mark_sum ha, mark_sum hb]

theorem block_bound {w : ℝ} (ha : a ≤ b) (hb : b ≤ k) (hw : 0 ≤ w)
    (h₁ : ∀ i < a, f i ≤ g i)
    (h₂ : ∀ i, a ≤ i → i < b → f i - g i ≤ w)
    (h₃ : ∀ i, b ≤ i → i < k → f i ≤ g i) :
    D k f g ≤ ((b:ℝ)-a)*w := by
  rw [← block_sum (ha.trans hb) hb]
  refine sum_le_sum ?_
  intro i hi
  unfold mark
  by_cases a' : i < a
  · rw [if_pos a', if_pos (a'.trans_le ha), sub_self, zero_mul]
    exact max_le le_rfl (sub_nonpos.mpr (h₁ i a'))
  rw [if_neg a']
  by_cases b' : i < b
  · rw [if_pos b', sub_zero, one_mul]
    exact max_le hw (h₂ i (le_of_not_gt a') b')
  · rw [if_neg b', sub_zero, zero_mul]
    exact max_le le_rfl (sub_nonpos.mpr (h₃ i (le_of_not_gt b') (mem_range.mp hi)))

theorem complement_bound {w : ℝ} (ha : a ≤ b) (hb : b ≤ k) (hw : 0 ≤ w)
    (h₁ : ∀ i < k, f i - g i ≤ w)
    (h₂ : ∀ i, a ≤ i → i < b → f i ≤ g i) :
    D k f g ≤ ((k:ℝ)-((b:ℝ)-a))*w := by
  have v : ∑ i ∈ range k, (w - (mark b i - mark a i)*w) =
      ((k:ℝ)-((b:ℝ)-a))*w := by
    rw [sum_sub_distrib, block_sum (ha.trans hb) hb, sum_const, card_range, nsmul_eq_mul,
      sub_mul (k:ℝ)]
  rw [← v]
  refine sum_le_sum ?_
  intro i hi
  have u := max_le hw (h₁ i (mem_range.mp hi))
  unfold mark
  by_cases a' : i < a
  · rw [if_pos a', if_pos (a'.trans_le ha), sub_self, zero_mul, sub_zero]
    exact u
  rw [if_neg a']
  by_cases b' : i < b
  · rw [if_pos b', sub_zero, one_mul, sub_self]
    exact max_le le_rfl (sub_nonpos.mpr (h₂ i (le_of_not_gt a') b'))
  · rw [if_neg b', sub_zero, zero_mul, sub_zero]
    exact u

end Alignment
