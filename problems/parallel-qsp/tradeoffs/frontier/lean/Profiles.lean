import RealBounds

/-!
# Finite mixtures and the overlap formula

These estimates take the two endpoint profiles as input.
They apply to finite weighted tables, with no limiting argument.
-/

noncomputable section
open Finset
namespace Frontier

variable {k : ℕ}

/-- A finite convex combination of the k prefix vertices.
The behavior of a profile outside the first k positions is irrelevant. -/
def Profile (k : ℕ) (u : ℕ → ℝ) : Prop :=
  ∃ p : ℕ → ℝ, (∀ c ∈ range k, 0 ≤ p c) ∧
    (∑ c ∈ range k, p c = 1) ∧
    ∀ r ∈ range k, u r = ∑ c ∈ range k, p c * vertex k c r

theorem vertex_profile {c : ℕ} (hc : c < k) : Profile k (vertex k c) := by
  refine ⟨fun i => if c = i then 1 else 0, ?_, ?_, ?_⟩
  · intro i _
    dsimp only
    split <;> norm_num
  · simp [hc]
  · intro r _
    simp [ite_mul, hc]

theorem zero_profile (hk : 0 < k) : Profile k (fun _ => 0) := by
  have e : vertex k 0 = fun _ => 0 := by
    funext r
    simp [vertex]
  rw [← e]
  exact vertex_profile hk

theorem envelope_extension (a : ℕ → ℝ) {u : ℕ → ℝ} (hu : Profile k u)
    {C : ℝ} (h : ∀ c ∈ range k, envelope k a (vertex k c) ≤ C) :
    envelope k a u ≤ C := by
  obtain ⟨p, hn, ht, he⟩ := hu
  have t (r : ℕ) (hr : r ∈ range k) :
      max (a r) (u r) ≤ ∑ c ∈ range k, p c * max (a r) (vertex k c r) := by
    refine max_le ?_ ?_
    · have q : a r = ∑ c ∈ range k, p c * a r := by rw [← sum_mul, ht, one_mul]
      exact q.le.trans (sum_le_sum fun c hc =>
        mul_le_mul_of_nonneg_left (le_max_left _ _) (hn c hc))
    · rw [he r hr]
      exact sum_le_sum fun c hc =>
        mul_le_mul_of_nonneg_left (le_max_right _ _) (hn c hc)
  refine (sum_le_sum t).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ c ∈ range k, p c * C := by
      refine sum_le_sum fun c hc => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h c hc) (hn c hc)
    _ = C := by rw [← sum_mul, ht, one_mul]

theorem one_profile (hk : 0 < k) {u : ℕ → ℝ} (hu : Profile k u) :
    envelope k (beta k) u ≤ B k :=
  envelope_extension _ hu (fun _ hc => single_upper hk (mem_range.mp hc).le)

theorem two_profiles (hk : 0 < k) {u v : ℕ → ℝ}
    (hu : Profile k u) (hv : Profile k v) :
    joined k u v ≤ D k := by
  refine envelope_extension (fun r => max (beta k r) (u r)) hv ?_
  intro c hc
  change joined k u (vertex k c) ≤ D k
  rw [joined_swap]
  refine envelope_extension _ hu ?_
  intro d hd
  exact pair_upper hk (mem_range.mp hc).le (mem_range.mp hd).le

theorem vertex_ceiling (hk : 0 < k) {c : ℕ} (hc : c ≤ k) (r : ℕ) :
    vertex k c r ≤ 2 * beta k r := by
  have hkr : (0:ℝ) < k := Nat.cast_pos.mpr hk
  unfold vertex
  by_cases h : r < c
  · rw [if_pos h]
    have a : (c:ℝ)/k ≤ 1 := (div_le_one hkr).mpr (by exact_mod_cast hc)
    exact (sub_nonpos.mpr a).trans (mul_nonneg (by norm_num) (beta_nonneg k r))
  · rw [if_neg h, sub_zero]
    have q : 2 * beta k r = (r:ℝ)/k := by
      unfold beta
      field_simp
      ring
    rw [q]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_of_not_gt h) hkr.le

theorem profile_ceiling (hk : 0 < k) {u : ℕ → ℝ} (hu : Profile k u)
    {r : ℕ} (hr : r ∈ range k) : u r ≤ 2*beta k r := by
  obtain ⟨p, hn, ht, he⟩ := hu
  rw [he r hr]
  calc
    _ ≤ ∑ c ∈ range k, p c * (2*beta k r) :=
      sum_le_sum fun c hc =>
        mul_le_mul_of_nonneg_left (vertex_ceiling hk (mem_range.mp hc).le r) (hn c hc)
    _ = _ := by rw [← sum_mul, ht, one_mul]

/-- Passing from an order-weighted excess to ordinary length. -/
theorem order_excess {N b v : ℝ} (hN : 1 ≤ N) (hv : v ≤ 2*b) :
    max 0 (((N+1)/2)*v - N*b) ≤ max 0 (v-b) := by
  apply max_le_max le_rfl
  have h := mul_nonneg (sub_nonneg.mpr hN) (sub_nonneg.mpr hv)
  linarith

theorem profile_excess (hk : 0 < k) {u : ℕ → ℝ} (hu : Profile k u)
    {r : ℕ} (hr : r ∈ range k) {N : ℝ} (hN : 1 ≤ N) :
    max 0 (((N+1)/2)*u r - N*beta k r) ≤ max 0 (u r - beta k r) :=
  order_excess hN (profile_ceiling hk hu hr)

theorem joined_zero (k : ℕ) (u : ℕ → ℝ) :
    joined k u (fun _ => 0) = envelope k (beta k) u := by
  unfold joined envelope
  refine sum_congr rfl fun r _ => ?_
  exact max_eq_left ((beta_nonneg k r).trans (le_max_left _ _))

theorem joined_empty (hk : 0 < k) :
    joined k (fun _ => 0) (fun _ => 0) = interior k := by
  rw [joined_zero, ← interior_sum hk]
  unfold envelope
  exact sum_congr rfl fun _ _ => max_eq_left (beta_nonneg _ _)

end Frontier
