import TwoEnds

/-!
# Returning to the real envelopes

The maxima in the integer modules were scaled by twice the width.
Here the thresholds use the paper's original real normalization.
We also compare the one-end optimum with the elementary half split.
-/

noncomputable section
open Finset
namespace Frontier

variable {k : ℕ}

/-- The interior allowance, indexed by r = j−1. -/
def beta (k r : ℕ) : ℝ := r / (2*(k:ℝ))

/-- The prefix vertex v_j(c), indexed by r = j−1. -/
def vertex (k c r : ℕ) : ℝ := (c:ℝ)/k - if r < c then 1 else 0

def envelope (k : ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ r ∈ range k, max (a r) (b r)

def joined (k : ℕ) (a b : ℕ → ℝ) : ℝ :=
  envelope k (fun r => max (beta k r) (a r)) b

/-- The unscaled one-end envelope on an individual vertex. -/
def singleValue (k c : ℕ) : ℝ := envelope k (beta k) (vertex k c)

/-- The unscaled two-end envelope on two individual vertices. -/
def pairValue (k c d : ℕ) : ℝ := joined k (vertex k c) (vertex k d)

/-- Sum of the interior allowances, before division by the width. -/
def interior (k : ℕ) : ℝ := ((k:ℝ)-1)/4

/-- The manuscript's fixed-width coefficient B_k. -/
def B (k : ℕ) : ℝ :=
  (((cut k:ℝ)*(cut k-1))/4 + (cut k:ℝ)*(k-cut k))/k

/-- The two-end coefficient before division by the width. -/
def D (k : ℕ) : ℝ := ((k*(3*k-1)/4 : ℕ) : ℝ)/(2*k)

/-- The elementary half-split coefficient h_k. -/
def halfSplit (k : ℕ) : ℝ := ((k*k/4 : ℕ) : ℝ)/k

theorem beta_nonneg (k r : ℕ) : 0 ≤ beta k r :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

theorem two_width (hk : 0 < k) : (0:ℝ) < 2*(k:ℝ) :=
  mul_pos (by norm_num) (Nat.cast_pos.mpr hk)

theorem term_identity (hk : 0 < k) {c : ℕ} (hc : c ≤ k) (r : ℕ) :
    2*(k:ℝ)*max (beta k r) (vertex k c r) = (term c r : ℝ) := by
  have hkr : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have e : 2*(k:ℝ)*beta k r = r := by
    unfold beta
    field_simp
  by_cases h : r < c
  · have w : vertex k c r ≤ 0 := by
      unfold vertex
      rw [if_pos h, sub_nonpos]
      exact (div_le_one hkr).mpr (by exact_mod_cast hc)
    rw [max_eq_left (w.trans (beta_nonneg k r)), e]
    unfold term step
    rw [if_neg (not_le.mpr h), max_eq_left (Int.natCast_nonneg _), Int.cast_natCast]
  · have w : 2*(k:ℝ)*vertex k c r = 2*(c:ℝ) := by
      unfold vertex
      rw [if_neg h, sub_zero]
      field_simp
      ring
    unfold term step
    rw [if_pos (le_of_not_gt h), Int.cast_max, mul_max_of_nonneg _ _ (two_width hk).le, e, w]
    push_cast
    rfl

theorem single_scale (hk : 0 < k) {c : ℕ} (hc : c ≤ k) :
    2*(k:ℝ)*singleValue k c = (one k c:ℝ) := by
  unfold singleValue envelope one
  rw [mul_sum, Int.cast_sum]
  exact sum_congr rfl fun r _ => term_identity hk hc r

theorem joined_swap (k : ℕ) (a b : ℕ → ℝ) : joined k a b = joined k b a := by
  unfold joined envelope
  refine sum_congr rfl fun r _ => ?_
  rw [max_assoc, max_comm (a r) (b r), ← max_assoc]

theorem pair_scale (hk : 0 < k) {c d : ℕ} (hc : c ≤ k) (hd : d ≤ k) :
    2*(k:ℝ)*pairValue k c d = (two k c d:ℝ) := by
  unfold pairValue joined envelope two
  rw [mul_sum, Int.cast_sum]
  refine sum_congr rfl fun r _ => ?_
  have e : max (max (beta k r) (vertex k c r)) (vertex k d r) =
      max (max (beta k r) (vertex k c r)) (max (beta k r) (vertex k d r)) := by
    rw [← max_assoc, max_eq_left (le_max_left _ _)]
  rw [e, mul_max_of_nonneg _ _ (two_width hk).le, term_identity hk hc,
    term_identity hk hd, pairTerm, Int.cast_max]

theorem interior_sum (hk : 0 < k) :
    ∑ r ∈ range k, beta k r = interior k := by
  have e : (2:ℝ)*(∑ r ∈ range k, (r:ℝ)) = (k:ℝ)*(k-1) := by
    have h := congrArg (fun z : ℤ => (z:ℝ)) (doubled_ramp k)
    push_cast at h
    exact h
  have hkr : (k:ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  unfold beta interior
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul]
  field_simp
  linarith

theorem single_optimum (hk : 0 < k) : singleValue k (cut k) = B k := by
  have a : (2:ℝ)*(one k (cut k):ℝ) =
      (cut k:ℝ)*(cut k-1) + 4*cut k*((k:ℝ)-cut k) := by
    have h := congrArg (fun z : ℤ => (z:ℝ)) (cut_value k)
    unfold quadratic at h
    push_cast at h
    exact h
  rw [← single_scale hk (cut_range hk).le] at a
  have hkr : (k:ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  unfold B
  field_simp
  linarith

theorem single_upper (hk : 0 < k) {c : ℕ} (hc : c ≤ k) :
    singleValue k c ≤ B k := by
  rw [← single_optimum hk]
  apply le_of_mul_le_mul_left _ (two_width hk)
  rw [single_scale hk hc, single_scale hk (cut_range hk).le]
  exact Int.cast_mono (one_le hc)

theorem single_equal (hk : 0 < k) {c : ℕ} (hc : c < k) :
    singleValue k c = B k ↔ c = cut k ∨ (c = cut k + 1 ∧ 3*cut k + 2 = 2*k) := by
  rw [← single_optimum hk, ← maximizers hc]
  rw [← mul_right_inj' (two_width hk).ne', single_scale hk hc.le,
      single_scale hk (cut_range hk).le, Int.cast_inj]

/-- The full normalized maximum at every positive width. -/
theorem B_maximum (hk : 0 < k) :
    (range k).sup' (nonempty_range_iff.mpr hk.ne') (singleValue k) = B k := by
  refine le_antisymm (sup'_le _ _ fun _ h => single_upper hk (mem_range.mp h).le) ?_
  rw [← single_optimum hk]
  exact le_sup' _ (mem_range.mpr (cut_range hk))

theorem top_floor (hk : 0 < k) : top k = ((k*(3*k-1)/4 : ℕ) : ℤ) := by
  unfold top
  rw [Int.natCast_ediv, Int.natCast_mul, Int.natCast_sub (by omega)]
  push_cast
  rfl

theorem pair_upper (hk : 0 < k) {c d : ℕ} (hc : c ≤ k) (hd : d ≤ k) :
    pairValue k c d ≤ D k := by
  apply le_of_mul_le_mul_left _ (two_width hk)
  rw [pair_scale hk hc hd, D, mul_div_cancel₀ _ (two_width hk).ne']
  have h := two_le hc hd
  rw [top_floor hk] at h
  have a := Int.cast_mono (R:=ℝ) h
  rw [Int.cast_natCast] at a
  exact a

theorem pair_optimum (hk : 0 < k) : pairValue k (first k) (second k) = D k := by
  apply mul_left_cancel₀ (two_width hk).ne'
  rw [pair_scale hk (first_lt hk).le (second_lt hk).le, two_attained, top_floor hk,
      Int.cast_natCast, D, mul_div_cancel₀ _ (two_width hk).ne']

theorem D_maximum (hk : 0 < k) :
    (range k).sup' (nonempty_range_iff.mpr hk.ne') (fun c =>
      (range k).sup' (nonempty_range_iff.mpr hk.ne') (pairValue k c)) = D k := by
  apply le_antisymm
  · exact sup'_le _ _ fun _ hc => sup'_le _ _ fun _ hd =>
      pair_upper hk (mem_range.mp hc).le (mem_range.mp hd).le
  · rw [← pair_optimum hk]
    refine le_trans ?_ (le_sup' _ (mem_range.mpr (first_lt hk)))
    exact le_sup' _ (mem_range.mpr (second_lt hk))

theorem interior_le_B (hk : 0 < k) : interior k ≤ B k := by
  rw [← interior_sum hk, ← single_optimum hk]
  exact sum_le_sum fun _ _ => le_max_left _ _

theorem B_le_D (hk : 0 < k) : B k ≤ D k := by
  rw [← single_optimum hk]
  refine le_trans ?_ (pair_upper hk (cut_range hk).le (cut_range hk).le)
  unfold singleValue pairValue joined envelope
  exact sum_le_sum fun _ _ => le_max_left _ _


/-- The elementary half-split numerator as an integer product. -/
theorem half_product (k : ℕ) :
    ((k*k/4 : ℕ) : ℤ) = (first k : ℤ) * ((k:ℤ)-first k) := by
  have e : (k:ℤ)-2*first k = 0 ∨ (k:ℤ)-2*first k = 1 := by unfold first; omega
  have a : (k:ℤ)*k = 4*((first k : ℤ) * ((k:ℤ)-first k)) + ((k:ℤ)-2*first k)^2 := by
    ring
  rw [Int.natCast_ediv, Int.natCast_mul]
  norm_num
  rcases e with e|e <;> rw [e] at a <;> norm_num at a <;> omega

theorem half_le_B (hk : 0 < k) : halfSplit k ≤ B k := by
  have h := (first_lt hk).le
  have e := saturated k (first k) h (by unfold first; omega)
  have p := consecutive_nonneg ((first k : ℤ)-1)
  rw [sub_add_cancel, mul_comm] at p
  have q : 2*((k*k/4 : ℕ) : ℤ) ≤ one k (first k) := by
    rw [half_product]
    unfold quadratic at e
    linarith
  have q' := Int.cast_mono (R:=ℝ) q
  rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at q'
  refine le_trans ?_ (single_upper hk h)
  apply le_of_mul_le_mul_left _ (two_width hk)
  rw [single_scale hk h]
  unfold halfSplit
  rw [mul_assoc, mul_div_cancel₀ _ (Nat.cast_pos.mpr hk : (0:ℝ)<k).ne']
  exact q'

/-- A finite identity for the normalized one-end coefficient. -/
theorem B_normalized (hk : 0 < k) :
    B k / k = 1/3 - 1/(6*(k:ℝ)) - (if k%3 = 1 then 1 else 0)/(6*(k:ℝ)^2) := by
  have hkr : (k:ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have h := congrArg (fun z : ℤ => (z:ℝ)) (correction k)
  unfold quadratic at h
  dsimp only at h
  rw [Int.cast_sub, Int.cast_ite] at h
  push_cast at h
  unfold B
  by_cases e : k%3 = 1
  · rw [if_pos e] at h ⊢
    have f := congrArg (fun z : ℝ => z*(k:ℝ)^3) h
    dsimp only at f
    field_simp
    linarith
  · rw [if_neg e] at h ⊢
    have f := congrArg (fun z : ℝ => z*(k:ℝ)) h
    dsimp only at f
    field_simp
    linarith

end Frontier
