import PQSP.Pivot

/-! Count the two sets of peaks on either side of zero. Peeling a
minimum depth avoids a layer-cake integral. -/
noncomputable section
open Finset
namespace Tradeoffs.Exchange

def bonus (k : ℕ) : ℕ := (k+1)^2/8

private lemma quadratic (k t : ℕ) :
    ((k:ℝ)+1)*t - 2*(t:ℝ)^2 ≤ bonus k := by
  have hh : (k+1)*t ≤ bonus k + 2*t^2 := by
    have h : 8*((k+1)*t) ≤ (k+1)^2+8*(2*t^2) := by
      zify
      nlinarith only [sq_nonneg ((k:ℤ)+1-4*t)]
    unfold bonus
    omega
  rw [sub_le_iff_le_add]
  exact_mod_cast hh

variable {ι : Type}

theorem one_side (k : ℕ) (s : Finset ι) :
    ∀ (u : ι → ℝ) (L : ℝ), 0 ≤ L → (∀ i ∈ s, 0 ≤ u i ∧ u i ≤ L) →
    (∑ i ∈ s, (((k:ℝ)+1)*u i - 2*∑ j ∈ s, min (u i) (u j))) ≤ bonus k * L := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro u L hL hu
    rcases s.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty]
      positivity
    obtain ⟨i,hi,hm⟩ := exists_min_image s u h
    let v (j : ι) := u j - u i
    have hv (j) (hj : j ∈ s) : 0 ≤ v j ∧ v j ≤ L-u i :=
      ⟨sub_nonneg.mpr (hm j hj), sub_le_sub_right (hu j hj).2 _⟩
    let a (j : ι) := ((k:ℝ)+1)*v j - 2*∑ t ∈ s, min (v j) (v t)
    have he : v i = 0 := sub_self _
    have ha : a i = 0 := by
      have e : (∑ j ∈ s, min (v i) (v j)) = 0 :=
        sum_eq_zero fun j hj => by rw [he,min_eq_left (hv j hj).1]
      unfold a
      rw [e,he]
      ring
    have hc : (∑ j ∈ s, a j) ≤ bonus k * (L-u i) := by
      rw [← add_sum_erase s a hi,ha,zero_add]
      refine le_trans (le_of_eq ?_) (ih _ (erase_ssubset hi) v (L-u i)
        (sub_nonneg.mpr (hu i hi).2) (fun j hj => hv _ (mem_of_mem_erase hj)))
      refine sum_congr rfl fun j hj => ?_
      have e : min (v j) (v i) = 0 := by rw [he,min_eq_right (hv j (mem_of_mem_erase hj)).1]
      unfold a
      rw [← add_sum_erase s (fun t => min (v j) (v t)) hi,e,zero_add]
    have heq (j) : ((k:ℝ)+1)*u j - 2*∑ t ∈ s, min (u j) (u t) =
        a j + (((k:ℝ)+1)-2*s.card) * u i := by
      have em (t) : min (u j) (u t) = min (v j) (v t) + u i := by
        unfold v
        rw [min_sub_sub_right,sub_add_cancel]
      simp_rw [em]
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      unfold a
      rw [show u j = v j + u i from (sub_add_cancel ..).symm]
      ring
    simp_rw [heq]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    linarith only [hc,mul_le_mul_of_nonneg_right (quadratic k s.card) (hu i hi).1]

variable {k : ℕ}

def penalty (side : Fin k → Bool) (u : Fin k → ℝ) (i j : Fin k) :=
  if i = j then (0:ℝ) else
    u i - (if side j = side i then 2 * min (u i) (u j) else 0)

theorem two_sides (side : Fin k → Bool) (u : Fin k → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ L) :
    ∑ i, ∑ j, penalty side u i j ≤ 2 * (bonus k:ℝ) * L := by
  let s (b : Bool) := univ.filter fun i => side i = b
  have hrow (i : Fin k) :
      (∑ j, penalty side u i j) =
      ((k:ℝ)+1)*u i - 2*∑ j ∈ s (side i), min (u i) (u j) := by
    let a (j : Fin k) := u i - (if side j = side i then 2*min (u i) (u j) else 0)
    have h (j : Fin k) : penalty side u i j = a j + if i=j then u i else 0 := by
      by_cases he : i = j
      · subst j
        simp [penalty,a]
        ring
      · simp [he,penalty,a]
    simp_rw [h]
    rw [sum_add_distrib]
    unfold a s
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
        ← sum_filter,← mul_sum]
    simp
    ring
  have each (b : Bool) :
      (∑ i ∈ s b, ∑ j, penalty side u i j) ≤ bonus k * L := by
    refine le_trans (le_of_eq ?_) (one_side k (s b) u L hL (fun i _ => hu i))
    exact sum_congr rfl fun i hi => by rw [hrow, (mem_filter.mp hi).2]
  rw [← sum_fiberwise univ side (fun i => ∑ j, penalty side u i j),Fintype.sum_bool]
  change (∑ i ∈ s true, ∑ j, penalty side u i j) +
    (∑ i ∈ s false, ∑ j, penalty side u i j) ≤ _
  linarith only [each true,each false]

end Tradeoffs.Exchange
