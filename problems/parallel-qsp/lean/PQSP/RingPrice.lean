import PQSP.Pivot

/-! Two independent measurements of every bin and the resulting capacity
bound. Inputs are exact lower measurements. The analytic propagation and
cosine enclosures are separate from these discrete statements. -/

noncomputable section
namespace PQSP.RingPrice
open Finset

variable {ι κ : Type*}

def clip (H : ℕ) (t x : ℝ) := min t (max x (1 / t^(H-1)))

lemma clip_nonneg (H : ℕ) (t x : ℝ) (ht : 1 ≤ t) :
    0 ≤ clip H t x := by
  have h : 0 < t := by linarith
  exact le_min h.le (le_max_of_le_right (by positivity))

section
variable [DecidableEq ι]

/-- If any entry was increased by the lower cap, its product with
all other clipped entries is at most one. -/
theorem one_bin (s : Finset ι) (H : ℕ) (w : ι → ℝ) (t : ℝ)
    (ht : 1 ≤ t) (size : s.card ≤ H) :
    (∏ i ∈ s, clip H t (w i)) ≤ max 1 (∏ i ∈ s, w i) := by
  have pos : 0 < t := by linarith
  by_cases h : ∀ i ∈ s, 1 / t^(H-1) ≤ w i
  · refine le_max_of_le_right (prod_le_prod (fun i _ => clip_nonneg _ _ _ ht) ?_)
    intro i hi
    exact (min_le_right _ _).trans (max_le le_rfl (h i hi))
  push_neg at h
  obtain ⟨a, ha, low⟩ := h
  refine le_max_of_le_left ?_
  rw [← mul_prod_erase s _ ha]
  have upper : (∏ i ∈ s.erase a, clip H t (w i)) ≤ t^(H-1) := by
    calc
      _ ≤ ∏ _i ∈ s.erase a, t :=
        prod_le_prod (fun i _ => clip_nonneg _ _ _ ht)
          (fun i _ => min_le_left _ _)
      _ = t^(s.erase a).card := prod_const t
      _ ≤ t^(H-1) := pow_le_pow_right₀ ht (by rw [card_erase_of_mem ha]; omega)
  have first : clip H t (w a) ≤ 1 / t^(H-1) :=
    (min_le_right _ _).trans (max_le low.le le_rfl)
  calc
    _ ≤ (1 / t^(H-1)) * t^(H-1) :=
      mul_le_mul first upper (prod_nonneg fun i _ => clip_nonneg _ _ _ ht) (by positivity)
    _ = 1 := div_mul_cancel₀ 1 (by positivity)

variable [DecidableEq κ]

/-- Both tests are per bin. Zeros in the second test are allowed,
as are empty bins and capacity slack. -/
theorem all_bins (s : Finset ι) (bins : Finset κ) (place : ι → κ)
    (c w : ι → ℝ) (cost : κ → ℝ) (H : ℕ) (t : ℝ) (ht : 1 ≤ t)
    (covered : ∀ i ∈ s, place i ∈ bins)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (size : ∀ b ∈ bins, (s.filter fun i => place i = b).card ≤ H)
    (tests : ∀ b ∈ bins, let f := s.filter fun i => place i = b
        (∏ i ∈ f, c i) ≤ cost b ∧ (∏ i ∈ f, c i * w i) ≤ cost b) :
    (∏ i ∈ s, c i) * (∏ i ∈ s, clip H t (w i)) ≤ ∏ b ∈ bins, cost b := by
  rw [← prod_mul_distrib, ← prod_fiberwise_of_maps_to covered]
  refine prod_le_prod ?_ ?_
  · intro b _
    exact prod_nonneg fun i hi =>
      mul_nonneg (hc i (mem_filter.mp hi).1) (clip_nonneg _ _ _ ht)
  intro b hb
  let f := s.filter fun i => place i = b
  have A : 0 ≤ ∏ i ∈ f, c i := prod_nonneg fun i hi => hc i (mem_filter.mp hi).1
  have test := tests b hb
  change (∏ i ∈ f, c i) ≤ cost b ∧ (∏ i ∈ f, c i * w i) ≤ cost b at test
  rw [prod_mul_distrib] at test ⊢
  refine le_trans (mul_le_mul_of_nonneg_left (one_bin f H w t ht (size b hb)) A) ?_
  rcases le_total 1 (∏ i ∈ f, w i) with h | h
  · rw [max_eq_right h]
    exact test.2
  · rw [max_eq_left h, mul_one]
    exact test.1

end

/-- At most |e| bins meet the exceptions. The remaining objects form
an admissible list for the sorted lower estimate below. -/
theorem free_count [DecidableEq κ] (s e : Finset ι) (place : ι → κ) (H : ℕ)
    (size : ∀ b, (s.filter fun i => place i = b).card ≤ H) :
    s.card - e.card * H ≤ (s.filter fun i => place i ∉ e.image place).card := by
  let p (i : ι) := place i ∈ e.image place
  have covered : ∀ i ∈ s.filter p, place i ∈ e.image place :=
    fun _ hi => (mem_filter.mp hi).2
  have b : (s.filter p).card ≤ e.card * H := by
    calc
      _ = ∑ _i ∈ s.filter p, (1 : ℕ) := by simp
      _ = ∑ j ∈ e.image place, ∑ _i ∈ (s.filter p).filter (fun i => place i = j), (1 : ℕ) :=
        (sum_fiberwise_of_maps_to covered (fun _ => (1 : ℕ))).symm
      _ ≤ ∑ _j ∈ e.image place, H := by
        apply sum_le_sum
        intro j _
        simp only [sum_const, smul_eq_mul, mul_one]
        exact (card_le_card (filter_subset_filter _ (filter_subset p s))).trans (size j)
      _ = (e.image place).card * H := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ card_image_le
  have h : (s.filter p).card + (s.filter fun i => ¬ p i).card = s.card :=
    by simpa using sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  change s.card - e.card * H ≤ (s.filter fun i => ¬ p i).card
  omega

/-- Let s be the cheapest required number of objects. Any free list of
at least this size has at least its log price. Only extra entries must
be nonnegative. -/
theorem sorted (u s free : Finset ι) (w : ι → ℝ) (t : ℝ)
    (st : s ⊆ u) (ft : free ⊆ u) (size : s.card ≤ free.card)
    (ht : 0 ≤ t) (inside : ∀ i ∈ s, w i ≤ t)
    (outside : ∀ i ∈ u, i ∉ s → t ≤ w i) :
    ∑ i ∈ s, w i ≤ ∑ i ∈ free, w i := by
  let f (i : ι) := max 0 (t-w i)
  have bound : ∑ i ∈ free, f i ≤ ∑ i ∈ s, f i := by
    calc
      _ ≤ ∑ i ∈ u, f i :=
        sum_le_sum_of_subset_of_nonneg ft (fun i _ _ => le_max_left _ _)
      _ = ∑ i ∈ s, f i := by
        symm
        exact sum_subset st fun i hi hn => max_eq_left (sub_nonpos.mpr (outside i hi hn))
  have l : ∑ i ∈ s, f i = (s.card : ℝ)*t - ∑ i ∈ s, w i := by
    calc
      _ = ∑ i ∈ s, (t-w i) := sum_congr rfl fun i hi =>
        max_eq_right (sub_nonneg.mpr (inside i hi))
      _ = _ := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have r : (free.card : ℝ)*t - ∑ i ∈ free, w i ≤ ∑ i ∈ free, f i := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    exact sum_le_sum fun i _ => le_max_right _ _
  have c := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr size) ht
  linarith

/-- Reverse sorting keeps every pairwise spread below the worse input. -/
theorem combine (a b c d U : ℝ) (hab : a ≤ b) (hcd : d ≤ c)
    (hx : b-a ≤ U) (hy : c-d ≤ U) :
    |(a+c)-(b+d)| ≤ U := by
  exact abs_le.mpr (by constructor <;> linarith)

end PQSP.RingPrice
