import PQSP.Transfer

/-! Choosing the number of dyadic levels and making the polynomial explicit. -/
noncomputable section
namespace PQSP

def levels (n : ℕ) := n.log2 + 3
def radius (n : ℕ) : ℝ := 1 + 1/(n:ℝ)
def charge (n : ℕ) : ℝ := 15309 * levels n
def envelope (n : ℕ) : ℝ := Real.exp 2 * (8*(n:ℝ))^122472

theorem levels_lower (n : ℕ) : 4*(n:ℝ) ≤ 2^levels n := by
  have h : 4*n ≤ 2^levels n := by
    unfold levels
    rw [show n.log2 + 3 = (n.log2 + 1)+2 by omega, pow_add]
    have : n < 2^(n.log2+1) := Nat.lt_log2_self
    omega
  exact_mod_cast h

theorem levels_upper {n : ℕ} (hn : 0 < n) : (2:ℝ)^levels n ≤ 8*n := by
  have h : 2^levels n ≤ 8*n := by
    unfold levels
    rw [pow_add]
    have := Nat.log2_self_le hn.ne'
    omega
  exact_mod_cast h

theorem radius_bounds {n : ℕ} (hn : 0 < n) : 1 < radius n ∧ radius n ≤ 2 := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have b : 1 / (n:ℝ) ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) h
    |>.trans (by norm_num)
  unfold radius
  exact ⟨by simp [hn],by linarith⟩

theorem radius_power {n : ℕ} (hn : 0 < n) : (radius n^2)^n ≤ Real.exp 2 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : radius n ≤ Real.exp (1/(n:ℝ)) := by
    unfold radius
    rw [add_comm]
    exact Real.add_one_le_exp _
  calc
    _ ≤ (Real.exp (1/(n:ℝ))^2)^n := by
      have h0 : 0 ≤ radius n := by unfold radius; positivity
      gcongr
    _ = Real.exp 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp

private theorem half_log_two : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

theorem expense {n : ℕ} (hn : 0 < n) :
    Real.exp (4*charge n)*(radius n^2)^n ≤ envelope n := by
  have small : Real.exp (4*charge n) ≤ (8*(n:ℝ))^122472 := by
    have h1 : Real.exp (1/2) ≤ 2 := (Real.exp_le_exp.mpr half_log_two).trans_eq (Real.exp_log (by norm_num))
    have h2 : Real.exp ((levels n:ℝ) * (1/2)) ≤ 8*(n:ℝ) := by
      rw [Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le h1 _).trans (levels_upper hn)
    have he : Real.exp (4*charge n) = Real.exp ((levels n:ℝ) * (1/2))^122472 := by
      rw [← Real.exp_nat_mul]
      unfold charge
      congr 1
      push_cast
      ring
    rw [he]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h2 _
  rw [mul_comm]
  exact mul_le_mul (radius_power hn) small (Real.exp_pos _).le (Real.exp_pos _).le

end PQSP
