import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Positive truncations of the single temporal plaquette factor.
For real normalized matrix coordinates a,b use the nonnegative features
sqrt(beta/2) * (2 ± a). We check all real quadratic forms on finite
families. The error estimate uses an exponential moment. -/
namespace YangMills.Count
noncomputable section
open Finset Filter Topology

def terms (n : ℕ) (x : ℝ) := ∑ k ∈ range n, x^k / (k.factorial : ℝ)

lemma terms_limit (x : ℝ) : Tendsto (fun n => terms n x) atTop (𝓝 (Real.exp x)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp ℝ x).tendsto_sum_nat

/-- Uniform relative loss. n is the first omitted count.
The factor 6 in place of 2e is convenient for this proof. -/
theorem relative {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : 6*x ≤ n) :
    (1-(1/2:ℝ)^n)*Real.exp x ≤ terms n x ∧ terms n x ≤ Real.exp x := by
  refine ⟨?_,Real.sum_le_exp_of_nonneg hx n⟩
  have h : (4:ℝ)^n * (Real.exp x - terms n x) ≤ Real.exp (4*x) := by
    apply le_of_tendsto (((terms_limit x).sub_const (terms n x)).const_mul ((4:ℝ)^n))
    filter_upwards [eventually_ge_atTop n] with m hm
    change (4:ℝ)^n * (terms m x - terms n x) ≤ Real.exp (4*x)
    unfold terms
    rw [sum_range_sub_sum_range hm,mul_sum]
    calc
      _ ≤ ∑ k ∈ range m with n ≤ k, (4*x)^k / (k.factorial:ℝ) := by
        apply sum_le_sum
        intro k hk
        rw [← mul_div_assoc, mul_pow]
        have hnk := (mem_filter.mp hk).2
        gcongr
        norm_num
      _ ≤ ∑ k ∈ range m, (4*x)^k / (k.factorial:ℝ) := by
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ ≤ _ := Real.sum_le_exp_of_nonneg (by positivity) _
  have hhalf : Real.exp (1/2) ≤ 2 := by
    have h' := Real.exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
    norm_num at h'
    exact h'
  have hz : Real.exp (4*x) ≤ (2:ℝ)^n * Real.exp x := by
    rw [show 4*x=3*x+x by ring,Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact (Real.exp_le_exp.mpr (show 3*x ≤ n*(1/2:ℝ) by linarith)).trans (by
      rw [Real.exp_nat_mul]; gcongr)
  have hl : (4:ℝ)^n * (Real.exp x - terms n x) ≤ (4:ℝ)^n * ((1/2:ℝ)^n * Real.exp x) := by
    rw [← mul_assoc, ← mul_pow, show (4:ℝ)*(1/2)=2 by norm_num]
    exact h.trans hz
  linarith [le_of_mul_le_mul_left hl (show 0 < (4:ℝ)^n by positivity)]

variable {I V : Type*} [Fintype I] [Fintype V]

def form (A : I → I → ℝ) (b : I → ℝ) := ∑ i, ∑ j, b i * b j * A i j

def dot (X : I → V → ℝ) (i j : I) := ∑ v, X i v * X j v

theorem power_form (X : I → V → ℝ) (n : ℕ) (b : I → ℝ) :
    0 ≤ form (fun i j => (dot X i j)^n) b := by
  induction n generalizing b with
  | zero =>
    simpa only [form, pow_zero, mul_one, ← mul_sum, ← sum_mul, sq] using
      sq_nonneg (∑ i, b i)
  | succ n ih =>
    calc
      _ ≤ ∑ v, form (fun i j => (dot X i j)^n) (fun i => b i * X i v) :=
        sum_nonneg (fun v _ => ih _)
      _ = _ := by
        unfold form
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        change (∑ v, b i * X i v * (b j * X j v) * (dot X i j)^n) =
          b i * b j * (dot X i j)^(n+1)
        rw [pow_succ, show dot X i j = ∑ v, X i v * X j v by rfl]
        simp only [mul_sum]
        apply sum_congr rfl
        intro v _
        ring

lemma partial_form (X : I → V → ℝ) (b : I → ℝ) (n : ℕ) :
    form (fun i j => terms n (dot X i j)) b =
      ∑ k ∈ range n, form (fun i j => (dot X i j)^k) b / (k.factorial : ℝ) := by
  simp only [terms,form,div_eq_mul_inv,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm (s:=range n)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s:=range n)]

theorem dominated (X : I → V → ℝ) (b : I → ℝ) (n : ℕ) :
    0 ≤ form (fun i j => terms n (dot X i j)) b ∧
    form (fun i j => terms n (dot X i j)) b ≤ form (fun i j => Real.exp (dot X i j)) b := by
  have hp (k : ℕ) :
      0 ≤ form (fun i j => (dot X i j)^k) b / (k.factorial : ℝ) :=
    div_nonneg (power_form _ _ _) (by positivity)
  constructor
  · rw [partial_form]
    exact sum_nonneg (fun k _ => hp k)
  · have lim : Tendsto (fun m => form (fun i j => terms m (dot X i j)) b)
        atTop (𝓝 (form (fun i j => Real.exp (dot X i j)) b)) := by
      exact tendsto_finset_sum _ (fun i _ => tendsto_finset_sum _ (fun j _ =>
        (terms_limit (dot X i j)).const_mul _))
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [partial_form,partial_form]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun k _ _ => hp k)

/-- Summing the two count polarities removes the terms of degree one. -/
theorem polarities (beta : ℝ) (hb : 0 ≤ beta) (x y : V → ℝ) :
    (∑ v, ((Real.sqrt (beta/2) * (2+x v))*(Real.sqrt (beta/2)*(2+y v)) +
           (Real.sqrt (beta/2) * (2-x v))*(Real.sqrt (beta/2)*(2-y v)))) =
      beta * (4 * (Fintype.card V:ℝ) + ∑ v, x v * y v) := by
  calc
    _ = ∑ v, beta * (4 + x v * y v) := by
      apply sum_congr rfl
      intro v _
      have h := Real.sq_sqrt (show 0 ≤ beta/2 by positivity)
      calc
        _ = (Real.sqrt (beta/2))^2 * (8 + 2 * (x v * y v)) := by ring
        _ = _ := by rw [h]; ring
    _ = _ := by
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ]
      ring

end
end YangMills.Count
#print axioms YangMills.Count.relative
#print axioms YangMills.Count.dominated
#print axioms YangMills.Count.polarities
