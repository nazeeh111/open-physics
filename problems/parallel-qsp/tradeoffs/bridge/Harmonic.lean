import PQSP.Ranks
import PQSP.Inflate

/-! A linear radius incurs a harmonic sum. Keeping the first k terms
in the quadratic product gives a logarithm of q, uniformly in k. -/
noncomputable section
open Finset PQSP.Exchange
namespace Tradeoffs.Exchange

def loss (q : ℕ) : ℝ := 1 + Real.log (1+(q:ℝ))
lemma loss_one (q : ℕ) : 1 ≤ loss q := by
  have : 0 ≤ Real.log (1+(q:ℝ)) := Real.log_nonneg (by simp)
  unfold loss
  linarith

private lemma add_step (x : ℝ) (hx : 0 < x) :
    1/(x+1) ≤ Real.log (x+1) - Real.log x := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [Real.log_div hx.ne' (by positivity)] at h
  have e : 1/(x+1)+x/(x+1) = 1 := by
    rw [← add_div,add_comm (1:ℝ),div_self (by positivity)]
  linarith

variable {ι : Type}

private lemma reciprocal_sum (s : Finset ι) (d : ι → ℝ) (m : ℝ) (hm : 0 < m) :
    (∑ i ∈ s, 1/(m+((lower s d i).card:ℝ))) ≤
        Real.log (m+s.card) - Real.log m := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨i,hi,hmx⟩ := exists_max_image s d h
    have he : lower s d i = s := filter_eq_self.mpr hmx
    let t := s.erase i
    have ht : t ⊂ s := erase_ssubset hi
    have hf : s.card = t.card + 1 := (card_erase_add_one hi).symm
    have hsmall : (∑ j ∈ t, 1/(m+((lower s d j).card:ℝ))) ≤
        ∑ j ∈ t, 1/(m+((lower t d j).card:ℝ)) := by
      refine sum_le_sum fun j _ => ?_
      have hc : (lower t d j).card ≤ (lower s d j).card :=
        card_le_card (filter_subset_filter _ ht.1)
      gcongr
    rw [← add_sum_erase s _ hi,he,hf]
    push_cast
    rw [← add_assoc]
    exact le_trans (add_le_add (add_step _ (by positivity)) (hsmall.trans (ih t ht)))
      (le_of_eq (by ring))

lemma harmonic_bound (s : Finset ι) (d : ι → ℝ) {k q : ℕ}
    (hn : s.card = k*q) (hk : 0 < k) :
    (∏ i ∈ s, Real.exp ((k:ℝ)/loss q * (1/((k:ℝ)+(lower s d i).card)))) ≤
             Real.exp 1 ^ k := by
  have hp := loss_one q
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have h := reciprocal_sum s d k hk'
  have hl : Real.log ((k:ℝ)+s.card) - Real.log k ≤ loss q := by
    rw [hn,Nat.cast_mul,show (k:ℝ)+k*q=k*(1+(q:ℝ)) by ring,
      Real.log_mul hk'.ne' (by positivity)]
    unfold loss
    linarith
  rw [← Real.exp_sum, ← Real.exp_nat_mul,← mul_sum]
  refine Real.exp_le_exp.mpr ?_
  refine le_trans (mul_le_mul_of_nonneg_left (h.trans hl)
    (div_nonneg hk'.le (by linarith))) ?_
  rw [div_mul_cancel₀ _ (by linarith : loss q ≠ 0),mul_one]

lemma linear_charge {j k L : ℝ} (hj : 0 < j) (hk : 0 < k) (hL : 1 ≤ L) :
    1 + k/(12*L*j) ≤ (1+k^2/(4*j^2)) * Real.exp (k/L*(1/(k+j))) := by
  have ht : 0 < L := by linarith
  have hs : 0 ≤ k/L*(1/(k+j)) := by positivity
  rcases le_total j k with h|h
  · have hv : k/(12*L*j) ≤ k^2/(4*j^2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hk.le hj.le),
        mul_le_mul_of_nonneg_right hL (mul_nonneg (sq_nonneg k) hj.le),
        mul_nonneg (sq_nonneg k) hj.le]
    exact le_trans (add_le_add le_rfl hv) (le_mul_of_one_le_right
      (by positivity) (Real.one_le_exp_iff.mpr hs))
  · refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le
       (le_add_of_nonneg_right (by positivity : 0 ≤ k^2/(4*j^2))))
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [add_comm,div_mul_div_comm,mul_one]
    refine add_le_add ?_ le_rfl
    exact div_le_div_of_nonneg_left hk.le (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left h ht.le,mul_pos ht hj])

end Tradeoffs.Exchange
