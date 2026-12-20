import CQC.TailProfile

/-! Numerical entropy endpoints and the gain between them. The strict
logarithmic inequalities follow from integer powers checked in the kernel. -/

noncomputable section
namespace CQC.Tail
open Finset CQC.Entropy Real

theorem binary_lt_rat {n a b : ℕ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=n) {k m : ℕ} (hk : 0 < k)
    (hc : n^(k*n) < 2^m * a^(k*a) * b^(k*b)) :
    binary (a/(n:ℝ)) < m/((k:ℝ)*n) := by
  have h1 : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (0:ℝ) < a := by exact_mod_cast ha
  have h3 : (0:ℝ) < b := by exact_mod_cast hb
  have h4 : (0:ℝ) < k := by exact_mod_cast hk
  have ht : (a:ℝ)+b = n := by exact_mod_cast hab
  have ht' : 1 - a/(n:ℝ) = b/n := by
    field_simp
    linarith only [ht]
  have he : (n:ℝ)^(k*n) < 2^m * (a:ℝ)^(k*a) * (b:ℝ)^(k*b) := by
    exact_mod_cast hc
  have hl := Real.log_lt_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at hl
  push_cast at hl
  unfold binary term
  rw [ht',Real.log_div h2.ne' h1.ne',Real.log_div h3.ne' h1.ne']
  have hd : ∀ u v : ℝ, -(u/n*v)*(k*n) = -((k:ℝ)*u*v) := by
    intro u v
    field_simp
    ring
  rw [← add_div,div_lt_div_iff₀ log2pos (mul_pos h4 h1),add_mul,hd,hd]
  linarith only [hl,congrArg (fun x => (k:ℝ)*x*Real.log n) ht]

theorem entropy_seven : binary (7/100) < 183/500 := by
  have h := binary_lt_rat (n:=100) (a:=7) (b:=93) (k:=5) (m:=183)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem entropy_four : binary (1/25) < 61/250 := by
  have h := binary_lt_rat (n:=25) (a:=1) (b:=24) (k:=10) (m:=61)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem entropy_one : binary (1/80) < 1/10 := by
  have h := binary_lt_rat (n:=80) (a:=1) (b:=79) (k:=1) (m:=8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem rate {e t : ℝ} (he : 0 ≤ e) (het : e ≤ t) (ht : 0 < t) (h : t ≤ 1/9) :
    binary e - 3*e ≤ binary t - 3*t := by
  have ht' : 0 < 1 - t := by linarith
  have hd := classical_nonneg (p:=![e,1-e]) (q:=![t,1-t])
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i _; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_two])
  simp only [classicalD,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hd
  have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^3)
    (show (2:ℝ)^3 ≤ (1-t)/t by rw [le_div_iff₀ ht]; linarith)
  rw [Real.log_pow,Real.log_div ht'.ne' ht.ne'] at hl
  push_cast at hl
  have hx := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr het)
  have hp := log2pos
  unfold binary term
  rw [← add_div,← add_div,div_sub' hp.ne',div_sub' hp.ne',
    div_le_div_iff_of_pos_right hp]
  linarith only [hx,hd]

theorem at_four {e : ℝ} (h : 0 ≤ e) (he : e ≤ 1/25) :
    137/100 + binary e - charge e < 3/2 := by
  have hr := rate h he (by norm_num) (by norm_num)
  rw [charge,min_eq_left (by linarith : 57/20*e ≤ 12/5*e + 9/500)]
  linarith only [hr,he,entropy_four]

theorem at_seven {e : ℝ} (h : 0 ≤ e) (he : e ≤ 7/100) :
    137/100 + binary e - charge e < 31/20 := by
  rcases le_total e (1/25) with hs|hs
  · exact (at_four h hs).trans (by norm_num)
  have hr := rate h he (by norm_num) (by norm_num)
  rw [charge,min_eq_right (by linarith : 12/5*e + 9/500 ≤ 57/20*e)]
  linarith only [hr,he,entropy_seven]

end CQC.Tail
