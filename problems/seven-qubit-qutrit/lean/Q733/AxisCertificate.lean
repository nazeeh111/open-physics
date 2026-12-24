import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Certificate margins and norm estimates. The signed moment sums are
assembled independently by integer arithmetic outside Lean. -/
namespace Q733.AxisCertificate
noncomputable section
open Finset
set_option maxHeartbeats 650000

theorem triangle {ι : Type*} (S : Finset ι) (x r : ι → ℝ)
    (a u T F : ℝ) (ht : 0 < T) (hx : ∀ i ∈ S, |x i| ≤ 1)
    (hf : T*F ≤ u + ∑ i ∈ S, r i * x i)
    (h : u + ∑ i ∈ S, |r i| < a*T) : F < a := by
  have hi (i : ι) (h₁ : i ∈ S) : r i * x i ≤ |r i| := by
    calc
      _ ≤ |r i * x i| := le_abs_self _
      _ = |r i| * |x i| := abs_mul _ _
      _ ≤ |r i| * 1 := mul_le_mul_of_nonneg_left (hx i h₁) (abs_nonneg _)
      _ = _ := mul_one _
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [sum_le_sum hi,hf,h]

theorem weighted {ι : Type*} (S : Finset ι) (n x s : ι → ℝ)
    (hn : ∀ i ∈ S, 0 < n i) :
    (∑ i ∈ S, s i*x i)^2 ≤
      (∑ i ∈ S, (s i)^2/n i) * (∑ i ∈ S, n i * (x i)^2) := by
  have hi (i : ι) (h : i ∈ S) :
      s i / Real.sqrt (n i) * (Real.sqrt (n i) * x i) = s i * x i := by
    have t := Real.sqrt_pos.mpr (hn i h)
    field_simp
    ring
  have a (i : ι) (h : i ∈ S) :
      (s i / Real.sqrt (n i))^2 = (s i)^2/n i := by
    rw [div_pow, Real.sq_sqrt (hn i h).le]
  have b (i : ι) (h : i ∈ S) :
      (Real.sqrt (n i)*x i)^2 = n i*(x i)^2 := by
    rw [mul_pow,Real.sq_sqrt (hn i h).le]
  have H := sum_mul_sq_le_sq_mul_sq S (fun i => s i / Real.sqrt (n i))
    (fun i => Real.sqrt (n i)*x i)
  rw [sum_congr rfl hi,sum_congr rfl a,sum_congr rfl b] at H
  exact H

theorem projection_overlap {e t u : ℝ} (he : 0 ≤ e)
    (ht : 0 ≤ t) (hu : t ≤ 1/3) (hp : u ≤ e/128) :
    t^3*u ≤ (e/1152)*t := by
  have h := mul_le_mul_of_nonneg_left hp (pow_nonneg ht 3)
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hu 2) (mul_nonneg he ht)
  linarith only [a,h]

theorem impurity {u w e : ℝ} (hs : u ≤ w)
    (hr : (w + 3473995759706202)^2 ≤
      8104962848948356027894597129282662101594264 / (3456*3397386240))
    (hC : u^2 ≤ (12621424347183987655802764632371792349384480075776 / 405)*(e/147456)) :
    3/10^11 < e := by
  have h : w < -(3/4)*3473995759706202 := by
    by_contra! h
    have hx : (3473995759706202/4 : ℝ) ≤ w+3473995759706202 := by linarith only [h]
    linarith only [hr,pow_le_pow_left₀ (by norm_num) hx 2]
  have k : (3/4)*3473995759706202 ≤ -u := by linarith only [h,hs]
  linarith only [hC,pow_le_pow_left₀ (by norm_num) k 2]

theorem axes_total :
    (3 : ℤ) *
      (33331815659252280914326264114108685829118395792972979969352084583263319481358123173898489117961
       + 114255888246185576265702251513074743823092146420992360531155445185507477446116112117963) < 10 * 10^94 := by
  decide +kernel

theorem minus_total :
    (5 : ℤ) *
      (851977607622798715645078967361027574350009512624788803267450281050124182976707887411271715154883
       + 2599395306689489799358504919691772488551163180874766889646106234006577595467074212165735) < 426 * 10^94 := by
  decide +kernel

theorem plus_total :
    (5 : ℤ) *
      (766259233012304733452821311851014577672533975200384331780186828859683673216712724835853314283471
       + 2222192561779736955027669398882377008839376078361628777729604662449984100754510241914891) < 384 * 10^94 := by
  decide +kernel

theorem mixed_total :
    (100 : ℤ) *
      (4283617630679866816778323149615645424734500818988452231896864598697614136539650458303914227697494
       + 12523161587700961330480854044878710076495987727533747428302503645041683400164811295565946) < 42837 * 10^94 := by
  decide +kernel

end
end Q733.AxisCertificate
