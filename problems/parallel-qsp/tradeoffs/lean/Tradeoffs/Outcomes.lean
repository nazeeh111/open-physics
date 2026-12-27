import Tradeoffs.Extremal
import Mathlib.Algebra.Polynomial.BigOperators

/-! Lower bounds for a scalar calibration by polynomial experiments.
A branch may use any finite number of local outcomes. -/

noncomputable section
open Polynomial Finset
namespace Tradeoffs

structure Effects {r : ℕ} (d : ℕ) (p : Fin r → ℝ[X]) : Prop where
  degree : ∀ i, (p i).natDegree ≤ d
  pos : ∀ x : ℝ, |x| ≤ 1 → ∀ i, 0 ≤ (p i).eval x
  mass : ∀ x : ℝ, |x| ≤ 1 → ∑ i, (p i).eval x = 1

theorem Effects.top {d r : ℕ} {p : Fin r → ℝ[X]} (h : Effects d p) (hd : 0 < d) :
    ∑ i, |(p i).coeff d| ≤ 2^(d-1) := by
  let a (i : Fin r) : ℝ := if 0 ≤ (p i).coeff d then 1 else -1
  let f := ∑ i, C (a i) * p i
  have he : f.coeff d = ∑ i, |(p i).coeff d| := by
    dsimp only [f]
    rw [finset_sum_coeff]
    apply sum_congr rfl
    intro i _
    rw [coeff_C_mul]
    dsimp only [a]
    split
    · rename_i hi
      rw [one_mul, abs_of_nonneg hi]
    · rename_i hi
      rw [neg_one_mul, abs_of_neg (lt_of_not_ge hi)]
  have hf : f.natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (h.degree i)
  have hb (x : ℝ) (hx : |x| ≤ 1) : |f.eval x| ≤ 1 := by
    dsimp only [f]
    rw [eval_finset_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← h.mass x hx]
    apply sum_le_sum
    intro i _
    have hai : |a i| = 1 := by dsimp only [a]; split <;> simp
    rw [eval_mul, eval_C, abs_mul, hai, one_mul, abs_of_nonneg (h.pos x hx i)]
  have b := coeff_bound hd f hf hb
  rw [one_mul] at b
  rw [← he]
  exact (le_abs_self _).trans b

/-- A depth-zero tree is a bounded scalar. A branch can select the next
local probability family using past results. Mix allows randomized choices. -/
inductive Experiment (d : ℕ) (A : ℝ) : ℕ → ℝ[X] → Prop
  | leaf (a : ℝ) (ha : |a| ≤ A) : Experiment d A 0 (C a)
  | branch {k r} (p g : Fin r → ℝ[X]) (hp : Effects d p)
      (hg : ∀ i, Experiment d A k (g i)) :
      Experiment d A (k + 1) (∑ i, p i * g i)
  | mix {k r} (p : Fin r → ℝ) (g : Fin r → ℝ[X]) (hp : ∀ i, 0 ≤ p i)
      (hs : ∑ i, p i = 1) (hg : ∀ i, Experiment d A k (g i)) :
      Experiment d A k (∑ i, C (p i) * g i)

theorem Experiment.top {d k : ℕ} {A : ℝ} {p : ℝ[X]}
    (h : Experiment d A k p) (hd : 0 < d) (ha : 0 ≤ A) :
    p.natDegree ≤ k*d ∧ |p.coeff (k*d)| ≤ A * (2^(d-1))^k := by
  induction h with
  | leaf a hb => simpa using hb
  | @branch k r p g hp _ ih =>
    rw [Nat.succ_mul, Nat.add_comm (k*d)]
    constructor
    · refine natDegree_sum_le_of_forall_le _ _ ?_
      exact fun i _ => natDegree_mul_le.trans (Nat.add_le_add (hp.degree i) (ih i).1)
    · rw [finset_sum_coeff]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ i, |(p i).coeff d| * (A * (2^(d-1))^k) := by
          apply sum_le_sum
          intro i _
          rw [coeff_mul_add_eq_of_natDegree_le (hp.degree i) (ih i).1, abs_mul]
          exact mul_le_mul_of_nonneg_left (ih i).2 (abs_nonneg _)
        _ ≤ 2^(d-1) * (A * (2^(d-1))^k) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hp.top hd) (by positivity)
        _ = _ := by rw [pow_succ]; ring
  | @mix k r p g hp hs _ ih =>
    constructor
    · exact natDegree_sum_le_of_forall_le _ _
        fun i _ => (natDegree_C_mul_le _ _).trans (ih i).1
    · rw [finset_sum_coeff]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ i, p i * (A * (2^(d-1))^k) := by
          apply sum_le_sum
          intro i _
          rw [coeff_C_mul, abs_mul, abs_of_nonneg (hp i)]
          exact mul_le_mul_of_nonneg_left (ih i).2 (hp i)
        _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

def wave (n : ℕ) : ℝ[X] := C (1/2) * (cheb n + 1)

theorem wave_square (n : ℕ) : wave (2*n) = cheb n ^ 2 := by
  have he := Chebyshev.T_mul_T ℝ (n:ℤ) (n:ℤ)
  rw [sub_self, Chebyshev.T_zero] at he
  unfold wave cheb
  rw [Nat.cast_mul, Nat.cast_ofNat, two_mul, ← he]
  have h : C (1/2:ℝ) * 2 = (1:ℝ[X]) := by
    rw [show (2:ℝ[X]) = C (2:ℝ) by
      rw [show (2:ℝ) = 1+1 by norm_num, map_add, map_one, one_add_one_eq_two], ← map_mul]
    norm_num
  rw [← mul_assoc, ← mul_assoc, h, one_mul, pow_two]

theorem wave_approx {n : ℕ} (hn : 0 < n) {p : ℝ[X]} (hd : p.natDegree ≤ n)
    {ε : ℝ} (h : ∀ x : ℝ, |x| ≤ 1 → |(wave n).eval x - p.eval x| ≤ ε) :
    (1/2-ε)*2^(n-1) ≤ |p.coeff n| := by
  have hdeg : (wave n).natDegree ≤ n := by
    apply (natDegree_C_mul_le _ _).trans
    exact (natDegree_add_le _ _).trans (max_le (cheb_top n).1 (by simp))
  have hz : (1:ℝ[X]).coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by simpa using hn)
  have hh : (wave n).coeff n = (1/2)*2^(n-1) := by
    rw [wave, coeff_C_mul, coeff_add, (cheb_top n).2, hz, add_zero]
  have hv := coeff_bound hn (wave n - p)
    ((natDegree_sub_le _ _).trans (max_le hdeg hd))
    (fun x hx => by simpa only [eval_sub] using h x hx)
  rw [coeff_sub, hh] at hv
  linarith [le_abs_self (p.coeff n), (abs_le.mp hv).2]

theorem experiment_cost {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    {p : ℝ[X]} {ε A : ℝ} (ha : 0 ≤ A) (prog : Experiment d A k p)
    (h : ∀ x : ℝ, |x| ≤ 1 → |(wave (k*d)).eval x - p.eval x| ≤ ε) :
    (1/2-ε)*2^(k-1) ≤ A := by
  obtain ⟨hdeg,ht⟩ := prog.top hd ha
  have b := (wave_approx (Nat.mul_pos hk hd) hdeg h).trans ht
  have e : k*d-1 = k-1 + (d-1)*k := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm d k]
    have := Nat.mul_le_mul_left k hd
    omega
  rw [e,pow_add,pow_mul,← mul_assoc] at b
  exact le_of_mul_le_mul_right b (by positivity)

/-- One success effect has half the two-outcome leading coefficient budget. -/
theorem success_top {n : ℕ} (hn : 0 < n) {f : ℝ[X]} (hd : f.natDegree ≤ n)
    (hp : ∀ x : ℝ, |x| ≤ 1 → f.eval x ∈ Set.Icc (0:ℝ) 1) :
    |f.coeff n| ≤ 2^(n-1) / 2 := by
  have he := coeff_bound hn (C 2 * f - 1)
    ((natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hd)
      (by simp))) (B := 1) (by
        intro x hx
        rw [eval_sub, eval_mul, eval_C, eval_one]
        exact abs_le.mpr ⟨by linarith [(hp x hx).1], by linarith [(hp x hx).2]⟩)
  have hz : (1:ℝ[X]).coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by simpa using hn)
  rw [coeff_sub, coeff_C_mul, hz, sub_zero, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  linarith

end Tradeoffs
