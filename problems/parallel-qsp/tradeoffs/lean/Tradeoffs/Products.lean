import Tradeoffs.Outcomes

/-! A single success product, and arbitrary signed linear combinations.
The assumptions on the factors hold on the signal interval only. -/

noncomputable section
open Polynomial Finset
namespace Tradeoffs

theorem product_top {k d : ℕ} (hd : 0 < d) (f : Fin k → ℝ[X])
    (hdeg : ∀ i, (f i).natDegree ≤ d)
    (hprob : ∀ i, ∀ x : ℝ, |x| ≤ 1 → (f i).eval x ∈ Set.Icc (0:ℝ) 1) :
    (∏ i, f i).natDegree ≤ k*d ∧
      |(∏ i, f i).coeff (k*d)| ≤ (2^(d-1)/2)^k := by
  constructor
  · refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin k, d := sum_le_sum fun i _ => hdeg i
      _ = _ := by simp
  · have he := coeff_prod_of_natDegree_le (univ : Finset (Fin k)) f d
      (fun i _ => hdeg i)
    rw [card_univ, Fintype.card_fin] at he
    rw [he, Finset.abs_prod]
    calc
      _ ≤ ∏ _i : Fin k, ((2:ℝ)^(d-1)/2) := by
        apply prod_le_prod (fun i _ => abs_nonneg _)
        exact fun i _ => success_top hd (hdeg i) (hprob i)
      _ = _ := by simp [div_pow]

def linearCombination {r k : ℕ} (a : Fin r → ℝ) (f : Fin r → Fin k → ℝ[X]) : ℝ[X] :=
  ∑ j, C (a j) * ∏ i, f j i

/-- At saturation, signed products of success probabilities pay at least
(1 - 2 ε) 4^(k - 1) in total absolute weight to approximate T_(kq)^2. -/
theorem signed_cost {r k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (a : Fin r → ℝ) (f : Fin r → Fin k → ℝ[X])
    (hdeg : ∀ j i, (f j i).natDegree ≤ d)
    (hprob : ∀ j i, ∀ x : ℝ, |x| ≤ 1 → (f j i).eval x ∈ Set.Icc (0:ℝ) 1)
    {ε : ℝ} (h : ∀ x : ℝ, |x| ≤ 1 →
       |(wave (k*d)).eval x - (linearCombination a f).eval x| ≤ ε) :
    (1 - 2 * ε) * 4^(k-1) ≤ ∑ j, |a j| := by
  have htop (j : Fin r) := product_top hd (f j) (hdeg j) (hprob j)
  have hdeg' : (linearCombination a f).natDegree ≤ k*d :=
    natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_le _ _).trans (htop j).1
  have hb := wave_approx (Nat.mul_pos hk hd) hdeg' h
  unfold linearCombination at hb
  rw [finset_sum_coeff] at hb
  have hu : (1/2 - ε) * 2^(k*d-1) ≤ (∑ j, |a j|) * (2^(d-1)/2)^k := by
    rw [sum_mul]
    refine (hb.trans (abs_sum_le_sum_abs _ _)).trans ?_
    apply sum_le_sum
    intro i _
    rw [coeff_C_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (htop i).2 (abs_nonneg _)
  have e : k*d-1 = k-1 + (d-1)*k := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm d k]
    have := Nat.mul_le_mul_left k hd
    omega
  rw [e, pow_add, pow_mul, div_pow] at hu
  have he : (2:ℝ)^k = 2^(k-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [he, ← mul_assoc, ← mul_div_assoc, le_div_iff₀ (by positivity)] at hu
  have hw := le_of_mul_le_mul_right
    (show ((1/2 - ε)*2^(k-1)*(2^(k-1)*2)) * ((2:ℝ)^(d-1))^k ≤
        (∑ j, |a j|) * (2^(d-1))^k from by
      rw [mul_right_comm _ (2^(k-1)*2)]; exact hu)
    (by positivity)
  rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]
  linarith

/-- K is the product of factor scales, so the response is K² times a
product of success probabilities. -/
theorem direct_cost {k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (K : ℝ) (f : Fin k → ℝ[X])
    (hdeg : ∀ i, (f i).natDegree ≤ 2*q)
    (hprob : ∀ i, ∀ x : ℝ, |x| ≤ 1 → (f i).eval x ∈ Set.Icc (0:ℝ) 1)
    {ε : ℝ} (h : ∀ x : ℝ, |x| ≤ 1 →
       |(cheb (k*q)).eval x ^ 2 - K^2 * ∏ i, (f i).eval x| ≤ ε) :
    (1 - 2 * ε) * 4^(k-1) ≤ K^2 := by
  have h' : ∀ x : ℝ, |x| ≤ 1 →
      |(wave (k*(2*q))).eval x -
        (linearCombination (r:=1) (fun _ => K^2) (fun _ => f)).eval x| ≤ ε := by
    intro x hx
    rw [show k*(2*q) = 2*(k*q) by ring, wave_square]
    simpa [linearCombination, eval_prod] using h x hx
  simpa [abs_of_nonneg (sq_nonneg K)] using
    signed_cost hk (show 0 < 2*q by omega) (fun _ : Fin 1 => K^2)
      (fun _ => f) (fun _ => hdeg) (fun _ => hprob) h'

end Tradeoffs
