import Tradeoffs.Outcomes
import Mathlib.Data.Nat.Choose.Sum

/-! A second moment obstruction for the calibrated count statistic. -/
noncomputable section
open Polynomial Finset
namespace Tradeoffs

def plusCoin : ℝ[X] := C (1/2) * (1+X)
def minusCoin : ℝ[X] := C (1/2) * (1-X)

private theorem coin_pow (p : ℝ[X]) (n : ℕ) (hd : p.natDegree ≤ 1)
    (ht : |p.coeff 1| = 1/2) :
    (p^n).natDegree ≤ n ∧ |(p^n).coeff n| = (1/2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    constructor
    · exact natDegree_mul_le.trans (Nat.add_le_add ih.1 hd)
    rw [coeff_mul_add_eq_of_natDegree_le ih.1 hd, abs_mul, ih.2, ht, pow_succ]

def countTerm (k i : ℕ) : ℝ[X] :=
  C (k.choose i : ℝ) * (plusCoin ^ i * minusCoin ^ (k-i))

def fair (k i : ℕ) : ℝ := (k.choose i : ℝ) * (1/2:ℝ)^k

theorem fair_sum (k : ℕ) : ∑ i ∈ range (k+1), fair k i = 1 := by
  unfold fair
  rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
      ← mul_pow]
  norm_num

theorem count_top (k i : ℕ) (hi : i ≤ k) :
    (countTerm k i).natDegree ≤ k ∧ |(countTerm k i).coeff k| = fair k i := by
  have hz : (1:ℝ[X]).coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by simp)
  have a := coin_pow plusCoin i ((natDegree_C_mul_le _ _).trans
      ((natDegree_add_le _ _).trans (by simp))) (by
        unfold plusCoin
        rw [coeff_C_mul, coeff_add, hz]
        norm_num)
  have b := coin_pow minusCoin (k-i) ((natDegree_C_mul_le _ _).trans
      ((natDegree_sub_le _ _).trans (by simp))) (by
        unfold minusCoin
        rw [coeff_C_mul, coeff_sub, hz]
        norm_num)
  have he := coeff_mul_add_eq_of_natDegree_le a.1 b.1
  rw [Nat.add_sub_of_le hi] at he
  constructor
  · apply (natDegree_C_mul_le _ _).trans
    exact natDegree_mul_le.trans ((Nat.add_le_add a.1 b.1).trans (by omega))
  rw [countTerm, coeff_C_mul, he, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_mul, a.2, b.2, ← pow_add, Nat.add_sub_of_le hi]
  rfl

def countResponse (k : ℕ) (g : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ range (k+1), C (g i) * countTerm k i

theorem count_eval (k : ℕ) (g : ℕ → ℝ) (x : ℝ) :
    (countResponse k g).eval x = ∑ i ∈ range (k+1), g i *
      ((k.choose i : ℝ) * (((1/2:ℝ)*(1+x))^i * ((1/2:ℝ)*(1-x))^(k-i))) := by
  simp [countResponse, countTerm, plusCoin, minusCoin, eval_finset_sum]

theorem count_second_moment {k : ℕ} (hk : 0 < k) (g : ℕ → ℝ)
    {ε : ℝ} (he : ε ≤ 1/2)
    (h : ∀ x : ℝ, |x| ≤ 1 → |(wave k).eval x - (countResponse k g).eval x| ≤ ε) :
    ((1/2-ε) * 2^(k-1))^2 ≤ ∑ i ∈ range (k+1), fair k i * (g i)^2 := by
  let b := (1/2-ε) * 2^(k-1)
  have bp : 0 ≤ b := mul_nonneg (sub_nonneg.mpr he) (by positivity)
  have hd : (countResponse k g).natDegree ≤ k := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (count_top k i (Nat.le_of_lt_succ (mem_range.mp hi))).1
  have hm : b ≤ ∑ i ∈ range (k+1), fair k i * |g i| := by
    have hb := wave_approx hk hd h
    unfold countResponse at hb
    rw [finset_sum_coeff] at hb
    refine (hb.trans (abs_sum_le_sum_abs _ _)).trans ?_
    apply sum_le_sum
    intro i hi
    rw [coeff_C_mul, abs_mul, (count_top k i (Nat.le_of_lt_succ (mem_range.mp hi))).2, mul_comm]
  have hh : ∑ i ∈ range (k+1), (2*b*(fair k i * |g i|) - b^2*(fair k i))
      ≤ ∑ i ∈ range (k+1), fair k i * (g i)^2 := by
    apply sum_le_sum
    intro i _
    have hn : 0 ≤ fair k i := by unfold fair; positivity
    have hc := mul_nonneg hn (sq_nonneg (|g i| - b))
    rw [sub_sq, sq_abs] at hc
    linarith
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, fair_sum, mul_one] at hh
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left hm bp] : b^2 ≤ _) hh

end Tradeoffs
