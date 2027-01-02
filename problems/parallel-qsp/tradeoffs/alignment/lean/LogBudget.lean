import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A finite bound on the sum of the order errors

The first three charges are evaluated exactly. A nonnegative
telescoping majorant bounds all remaining charges. The logarithmic
tail is estimated separately, using the power series below one.
-/

noncomputable section
open Finset Real
namespace Alignment
namespace Vanish

def loss (y : ℝ) : ℝ := -log (1-y)/2

def term (y : ℝ) (t : ℕ) : ℝ := y^(t+1) / (2*((t:ℝ)+1))

def trunc (y : ℝ) (d : ℕ) : ℝ := ∑ t ∈ range d, term y t

def charge (t : ℕ) : ℝ := ((t:ℝ)+2)^2*(3/4)^t / (2*((t:ℝ)+1))

def future (t : ℕ) : ℝ := (2*(t:ℝ)+25/2)*(3/4)^t

theorem pay_later {t : ℕ} (ht : 3 ≤ t) :
    charge t + future (t+1) ≤ future t := by
  have v : (3:ℝ) ≤ t := by exact_mod_cast ht
  have k := mul_nonneg (sub_nonneg.mpr v) (pow_nonneg (by norm_num : (0:ℝ) ≤ 3/4) t)
  have p : 0 < 2*((t:ℝ)+1) := by linarith only [v]
  unfold charge future
  rw [Nat.cast_add,Nat.cast_one,pow_succ (3/4:ℝ) t,← le_sub_iff_add_le]
  apply (div_le_iff₀ p).mpr
  linarith only [k]

theorem charge_budget (d : ℕ) : ∑ t ∈ range d, charge t ≤ 13 := by
  rcases lt_or_ge d 3 with h|h
  · have v : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases v with rfl|rfl|rfl <;> norm_num [sum_range_succ,charge]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  have e : ∀ n : ℕ, (∑ t ∈ range (3+n), charge t) + future (3+n) ≤ 13 := by
    intro n
    induction n with
    | zero => norm_num [sum_range_succ,charge,future]
    | succ n ih =>
      rw [← Nat.add_assoc,sum_range_succ,add_assoc]
      exact (add_le_add_left (pay_later (show 3 ≤ 3+n by omega)) _).trans ih
  have v : 0 ≤ future (3+m) :=
    mul_nonneg (by positivity) (pow_nonneg (by norm_num) _)
  exact (le_add_of_nonneg_right v).trans (e m)

theorem log_series {y : ℝ} (h : 0 ≤ y) (u : y ≤ 3/4) :
    HasSum (term y) (loss y) := by
  have a : |y| < 1 := by rw [abs_of_nonneg h]; linarith only [u]
  have b := (hasSum_pow_div_log_of_abs_lt_one a).mul_right (1/2)
  have e : (fun t : ℕ => y^(t+1)/((t:ℝ)+1) * (1/2)) = term y := by
    funext t
    unfold term
    have p : (0:ℝ) < (t:ℝ)+1 := Nat.cast_add_one_pos _
    field_simp
    exact Or.inl (mul_comm _ _)
  rw [e] at b
  simpa only [loss,mul_one_div] using b

theorem term_tail {d : ℕ} {y M : ℝ} (hd : 1 ≤ d)
    (h : 0 ≤ y) (u : y ≤ 3/4) (w : y ≤ M) (n : ℕ) :
    term y (n+d) ≤ (M*(3/4)^d/4)*(3/4)^n := by
  have p := pow_nonneg h (n+d+1)
  have a : y^(n+d+1) ≤ (3/4)^(n+d)*M := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ h u _) w h (pow_nonneg (by norm_num) _)
  have f : (1:ℝ) ≤ (↑(n+d) : ℝ) := by
    exact_mod_cast (show 1 ≤ n+d by omega)
  unfold term
  refine le_trans (div_le_div_of_nonneg_left p (by norm_num : (0:ℝ) < 4)
    (by linarith only [f])) ?_
  refine le_trans (div_le_div_of_nonneg_right a (by norm_num : (0:ℝ) ≤ 4)) ?_
  rw [pow_add]
  exact le_of_eq (by ring)

theorem log_remainder {y M : ℝ} (h : 0 ≤ y) (u : y ≤ 3/4) (w : y ≤ M)
    {d : ℕ} (hd : 1 ≤ d) :
    0 ≤ loss y - trunc y d ∧ loss y - trunc y d ≤ M*(3/4)^d := by
  have tail : HasSum (fun n => term y (n+d)) (loss y - trunc y d) := by
    apply (hasSum_nat_add_iff (f := term y) d).mpr
    rw [trunc,sub_add_cancel]
    exact log_series h u
  have g := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)).mul_left (M*(3/4)^d/4)
  constructor
  · refine hasSum_le (f := fun _ : ℕ => (0:ℝ)) ?_ hasSum_zero tail
    intro i
    unfold term
    exact div_nonneg (pow_nonneg h _) (by positivity)
  · refine (hasSum_le (term_tail hd h u w) tail g).trans_eq ?_
    ring

end Vanish
end Alignment
