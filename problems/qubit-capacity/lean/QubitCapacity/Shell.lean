import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Approximating independent Pauli noise by one shell

`pauli_discrepancy` and `pauli_discrepancy_uniform` work for any input and all
rates from zero through one. They use natural logarithms and two explicit
information assumptions, `FlagDataProcessing` and `PauliInvariant`. No matrix
entropy theorem is asserted in this file. The proof derives the adjacent
estimates from an exact insertion coupling and uses the first two binomial
moments to bound the accumulated error. The scalar form is `discrepancy`.

`exists_positive_iff_shell` also assumes that the input can be repeated with
at least additive information under independent noise. Its shell witness
must exceed the square-root error allowance.
-/

open Real Finset

namespace QubitCapacity.Shell

/-- The mass of the shell of weight `k` under independent noise of total rate `q`. -/
def weight (n : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  q ^ k * (1 - q) ^ (n - k) * (n.choose k : ℝ)

theorem weight_nonneg (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (k : ℕ) :
    0 ≤ weight n q k := by
  have : 0 ≤ 1 - q := sub_nonneg.mpr hq'
  unfold weight
  positivity

theorem weight_sum (n : ℕ) (q : ℝ) :
    ∑ k ∈ range (n + 1), weight n q k = 1 := by
  unfold weight
  rw [← add_pow, add_sub_cancel, one_pow]

theorem weight_shift (n k : ℕ) (q : ℝ) :
    weight (n + 1) q (k + 1) * (↑(k + 1) : ℝ) =
      ↑(n + 1) * q * weight n q k := by
  have h : (↑(n + 1) : ℝ) * ↑(n.choose k) =
      ↑((n + 1).choose (k + 1)) * ↑(k + 1) := by
    exact_mod_cast Nat.succ_mul_choose_eq n k
  unfold weight
  rw [Nat.succ_sub_succ_eq_sub, pow_succ, mul_assoc _ (↑(_ : ℕ) : ℝ), ← h]
  ring

theorem weight_mean (n : ℕ) (q : ℝ) :
    ∑ k ∈ range (n + 1), weight n q k * k = n * q := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero, weight_shift, ← mul_sum, weight_sum, mul_one]

theorem weight_factorial_moment (n : ℕ) (q : ℝ) :
    ∑ k ∈ range (n + 1), weight n q k * k * (k - 1 : ℝ) =
      n * (n - 1 : ℝ) * q ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, weight_shift]
    calc
      _ = (↑(n + 1) : ℝ) * q * (∑ k ∈ range (n + 1), weight n q k * k) := by
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro k _
        rw [Nat.cast_add_one k]
        ring
      _ = _ := by rw [weight_mean, Nat.cast_succ]; ring

theorem weight_variance (n : ℕ) (q : ℝ) :
    ∑ k ∈ range (n + 1), weight n q k * (k - n * q : ℝ) ^ 2 =
      n * q * (1 - q) := by
  calc
    _ = (∑ k ∈ range (n + 1), weight n q k * k * (k - 1 : ℝ)) +
        (1 - 2 * n * q) * (∑ k ∈ range (n + 1), weight n q k * k) +
        (n * q) ^ 2 * (∑ k ∈ range (n + 1), weight n q k) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    _ = _ := by rw [weight_factorial_moment, weight_mean, weight_sum]; ring

/- The two one-sided deviations have the same mean before taking square roots.
Bounding them separately preserves the factor 1/2. -/

private theorem sqrt_variation_point {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * √b * max (√a - √b) 0 ≤ |a - b| + (a - b) ∧
    2 * √b * max (√b - √a) 0 ≤ |a - b| - (a - b) := by
  rcases le_total a b with h | h
  · have hs := sqrt_le_sqrt h
    rw [max_eq_right (sub_nonpos.mpr hs), max_eq_left (sub_nonneg.mpr hs),
      abs_of_nonpos (sub_nonpos.mpr h)]
    constructor
    · linarith
    · nlinarith [sq_sqrt ha, sq_sqrt hb, mul_nonneg (sqrt_nonneg a) (sub_nonneg.mpr hs)]
  · have hs := sqrt_le_sqrt h
    rw [max_eq_left (sub_nonneg.mpr hs), max_eq_right (sub_nonpos.mpr hs),
      abs_of_nonneg (sub_nonneg.mpr h)]
    constructor
    · nlinarith [sq_sqrt ha, sq_sqrt hb, mul_nonneg (sqrt_nonneg a) (sub_nonneg.mpr hs)]
    · linarith

private theorem abs_mean_le {ι : Type*} (s : Finset ι) (p f : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (ht : ∑ i ∈ s, p i = 1) :
    ∑ i ∈ s, p i * |f i| ≤ √(∑ i ∈ s, p i * (f i) ^ 2) := by
  have hp' : ∑ i ∈ s, (√(p i)) ^ 2 = 1 :=
    (sum_congr rfl (fun i hi => sq_sqrt (hp i hi))).trans ht
  have hf : ∑ i ∈ s, (√(p i) * |f i|) ^ 2 = ∑ i ∈ s, p i * (f i) ^ 2 := by
    refine sum_congr rfl ?_
    intro i hi
    rw [mul_pow, sq_sqrt (hp i hi), sq_abs]
  calc
    _ = ∑ i ∈ s, √(p i) * (√(p i) * |f i|) := by
      refine sum_congr rfl ?_
      intro i hi
      rw [← mul_assoc, mul_self_sqrt (hp i hi)]
    _ ≤ _ := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => √(p i)) (fun i => √(p i) * |f i|)
      rw [hp', hf, sqrt_one, one_mul] at h
      exact h

/-- If a nonnegative random variable has mean `μ` and variance `μ * v`, the
expected upward and downward deviations of its square root from `√μ` are both
at most `√v / 2`. This includes the degenerate case `μ = 0`. -/
theorem sqrt_variation {ι : Type*} (s : Finset ι) (p f : ι → ℝ) (μ v : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (ht : ∑ i ∈ s, p i = 1) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hμ : 0 ≤ μ) (hm : ∑ i ∈ s, p i * f i = μ)
    (hv : ∑ i ∈ s, p i * (f i - μ) ^ 2 = μ * v) :
    (∑ i ∈ s, p i * max (√(f i) - √μ) 0) ≤ √v / 2 ∧
    (∑ i ∈ s, p i * max (√μ - √(f i)) 0) ≤ √v / 2 := by
  rcases hμ.eq_or_lt with h | h
  · rw [← h] at hm ⊢
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun i hi => mul_nonneg (hp i hi) (hf i hi))).mp hm
    have hpos : 0 ≤ √v / 2 := by positivity
    constructor
    · refine le_trans (le_of_eq (sum_eq_zero ?_)) hpos
      intro i hi
      rcases mul_eq_zero.mp (hz i hi) with hpi | hfi
      · rw [hpi, zero_mul]
      · simp [hfi]
    · refine le_trans (le_of_eq (sum_eq_zero ?_)) hpos
      intro i hi
      rcases mul_eq_zero.mp (hz i hi) with hpi | hfi
      · rw [hpi, zero_mul]
      · simp [hfi]
  have hdev := abs_mean_le s p (fun i => f i - μ) hp ht
  rw [hv, sqrt_mul hμ] at hdev
  have hzero : ∑ i ∈ s, p i * (f i - μ) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hm, ht, one_mul, sub_self]
  have hfac : 0 < 2 * √μ := by positivity
  constructor
  · apply (mul_le_mul_left hfac).mp
    calc
      _ = ∑ i ∈ s, p i * (2 * √μ * max (√(f i) - √μ) 0) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ s, p i * (|f i - μ| + (f i - μ)) := by
        exact sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (sqrt_variation_point (hf i hi) hμ).1 (hp i hi)
      _ ≤ _ := by
        simp only [mul_add, sum_add_distrib, hzero, add_zero]
        linarith
  · apply (mul_le_mul_left hfac).mp
    calc
      _ = ∑ i ∈ s, p i * (2 * √μ * max (√μ - √(f i)) 0) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ s, p i * (|f i - μ| - (f i - μ)) := by
        exact sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (sqrt_variation_point (hf i hi) hμ).2 (hp i hi)
      _ ≤ _ := by
        rw [show (∑ i ∈ s, p i * (|f i - μ| - (f i - μ))) =
             (∑ i ∈ s, p i * |f i - μ|) - ∑ i ∈ s, p i * (f i - μ) from by
              rw [← sum_sub_distrib]
              exact sum_congr rfl fun i _ => mul_sub _ _ _, hzero, sub_zero]
        linarith

/-- Adjacent shell estimates, in nats. The two logarithms are distinct. -/
def Adjacent (n : ℕ) (I : ℕ → ℝ) : Prop :=
  ∀ k < n, -log (3 * n / ((k : ℝ) + 1)) ≤ I (k + 1) - I k ∧
    I (k + 1) - I k ≤ log (n / ((n : ℝ) - k))

private noncomputable def scale (u : ℝ) : ℝ := 4 * √u / exp 1

private theorem scale_nonneg (u : ℝ) : 0 ≤ scale u := by
  unfold scale
  positivity

private theorem log_sqrt_bound {x : ℝ} (hx : 0 < x) : log x ≤ 2 * √x / exp 1 := by
  have h := Real.exp_one_mul_le_exp (x := log √x)
  rw [exp_log (sqrt_pos.mpr hx), log_sqrt hx.le] at h
  apply (le_div_iff₀ (exp_pos _)).mpr
  linarith

private theorem log_step {M a b : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (h : b = a + 1) :
    log (M / b) ≤ scale M * (√b - √a) := by
  have hb : 0 < b := by linarith
  have hdiff : 1 ≤ 2 * √b * (√b - √a) := by
    nlinarith [sq_sqrt ha, sq_sqrt hb.le, sq_nonneg (√b - √a)]
  calc
    _ ≤ 2 * √(M / b) / exp 1 := log_sqrt_bound (div_pos hM hb)
    _ = 2 * √M / exp 1 / √b := by rw [sqrt_div hM.le]; ring
    _ ≤ _ := by
      apply (div_le_iff₀ (sqrt_pos.mpr hb)).mpr
      unfold scale
      calc
        _ = 2 * √M / exp 1 * 1 := (mul_one _).symm
        _ ≤ 2 * √M / exp 1 * (2 * √b * (√b - √a)) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ = _ := by ring

/-- Sum each of the two adjacent bounds in its own direction. -/
private theorem increment {n : ℕ} {I : ℕ → ℝ} (hn : 0 < n) (hadj : Adjacent n I)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) :
    I j - I k ≤ scale (3 * n) * (√k - √j) ∧
    I k - I j ≤ scale n * (√((n : ℝ) - j) - √((n : ℝ) - k)) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have hkn : k < n := hk
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    obtain ⟨h₁, h₂⟩ := ih hkn.le
    obtain ⟨hs, ht⟩ := hadj k hkn
    have hl := log_step (show 0 < 3 * (n : ℝ) from by positivity)
      (Nat.cast_nonneg k) (show (k : ℝ) + 1 = k + 1 from rfl)
    have hu := log_step hn' (sub_nonneg.mpr hk')
      (show (n : ℝ) - k = n - ((k : ℝ) + 1) + 1 from by ring)
    rw [Nat.cast_add_one]
    constructor <;> linarith

/-- Crossing from the floor to the next integer costs at most one logarithm.
All further steps can be measured from the real mean. -/
private theorem pointwise {n : ℕ} {I : ℕ → ℝ} (hn : 0 < n) (hadj : Adjacent n I)
    {μ : ℝ} (hμ : 0 ≤ μ) (hμ' : μ ≤ n) {k : ℕ} (hk : k ≤ n) :
    I k - I ⌊μ⌋₊ ≤ log (3 * n) + scale (3 * n) * max (√μ - √k) 0 +
                    scale n * max (√((n : ℝ) - μ) - √((n : ℝ) - k)) 0 ∧
    I ⌊μ⌋₊ - I k ≤ log (3 * n) + scale (3 * n) * max (√k - √μ) 0 +
                    scale n * max (√((n : ℝ) - k) - √((n : ℝ) - μ)) 0 := by
  let m := ⌊μ⌋₊
  have hmn : m ≤ n := (Nat.floor_mono hμ').trans_eq (Nat.floor_natCast n)
  have hm : (m : ℝ) ≤ μ := Nat.floor_le hμ
  have hm' : μ < (m : ℝ) + 1 := Nat.lt_floor_add_one μ
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 ≤ log (3 * n) := log_nonneg (by linarith)
  have h₁ := scale_nonneg (3 * n)
  have h₂ := scale_nonneg n
  rcases le_or_gt k m with hkm | hmk
  · obtain ⟨hu, hd⟩ := increment hn hadj hkm hmn
    have hl := mul_le_mul_of_nonneg_left
      ((sub_le_sub_left (sqrt_le_sqrt (sub_le_sub_left hm (n : ℝ))) √((n : ℝ) - k)).trans
        (le_max_left _ 0)) h₂
    have hr := mul_le_mul_of_nonneg_left
      ((sub_le_sub_right (sqrt_le_sqrt hm) √k).trans (le_max_left _ 0)) h₁
    constructor
    · have hz := mul_nonneg h₂ (le_max_right (√((n : ℝ) - μ) - √((n : ℝ) - k)) 0)
      linarith
    · have hz := mul_nonneg h₁ (le_max_right (√k - √μ) 0)
      linarith
  · have hmn' := hmk.trans_le hk
    have hmn'' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn'
    obtain ⟨hsl, hsu⟩ := hadj m hmn'
    have hden : 0 < (n : ℝ) - m := by linarith
    have hml := log_le_log (show 0 < 3 * n / ((m : ℝ) + 1) from by positivity)
      ((div_le_iff₀ (by positivity)).mpr
        (show 3 * (n : ℝ) ≤ 3 * n * ((m : ℝ) + 1) from by nlinarith [Nat.cast_nonneg (α := ℝ) m]))
    have hmu := log_le_log (show 0 < (n : ℝ) / ((n : ℝ) - m) from by positivity)
      ((div_le_iff₀ hden).mpr
        (show (n : ℝ) ≤ 3 * n * ((n : ℝ) - m) from by nlinarith))
    obtain ⟨hd, hu⟩ := increment hn hadj (show m + 1 ≤ k from hmk) hk
    rw [Nat.cast_add_one] at hd hu
    have hl := mul_le_mul_of_nonneg_left
      ((sub_le_sub_left (sqrt_le_sqrt hm'.le) √k).trans (le_max_left _ 0)) h₁
    have hr := mul_le_mul_of_nonneg_left
      ((sub_le_sub_right (sqrt_le_sqrt (sub_le_sub_left hm'.le (n : ℝ))) √((n : ℝ) - k)).trans
        (le_max_left _ 0)) h₂
    constructor
    · have hz := mul_nonneg h₁ (le_max_right (√μ - √k) 0)
      linarith
    · have hz := mul_nonneg h₂ (le_max_right (√((n : ℝ) - k) - √((n : ℝ) - μ)) 0)
      linarith

private theorem mean_upper {n : ℕ} {p F G H : ℕ → ℝ} {u v x y b : ℝ}
    (hp : ∀ i ∈ range (n + 1), 0 ≤ p i)
    (ht : ∑ i ∈ range (n + 1), p i = 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hF : ∀ i ≤ n, F i ≤ b + u * G i + v * H i)
    (hG : ∑ i ∈ range (n + 1), p i * G i ≤ x)
    (hH : ∑ i ∈ range (n + 1), p i * H i ≤ y) :
    ∑ i ∈ range (n + 1), p i * F i ≤ b + u * x + v * y := by
  calc
    _ ≤ ∑ i ∈ range (n + 1), p i * (b + u * G i + v * H i) :=
      sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hF i (Nat.le_of_lt_succ (mem_range.mp hi))) (hp i hi)
    _ = b * (∑ i ∈ range (n + 1), p i) +
        u * (∑ i ∈ range (n + 1), p i * G i) +
        v * (∑ i ∈ range (n + 1), p i * H i) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
      rw [ht, mul_one]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hG hu))
        (mul_le_mul_of_nonneg_left hH hv)

private theorem scale_mean_le (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    scale (3 * n) * (√(1 - q) / 2) + scale n * (√q / 2) ≤ 4 * √n / exp 1 := by
  have hcomb : √3 * √(1 - q) + √q ≤ 2 := by
    nlinarith [sq_sqrt (show 0 ≤ (3 : ℝ) from by norm_num),
      sq_sqrt (sub_nonneg.mpr hq'), sq_sqrt hq, sq_nonneg (√(1 - q) - √3 / 2),
      sq_nonneg (√q - 1 / 2)]
  unfold scale
  rw [sqrt_mul (show 0 ≤ (3 : ℝ) from by norm_num)]
  calc
    _ = 2 * √n / exp 1 * (√3 * √(1 - q) + √q) := by ring
    _ ≤ 2 * √n / exp 1 * 2 := mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = _ := by ring

/-- An estimate for any distribution on the weights with the designated first
two moments. Independence is not needed here. -/
theorem moment_bound {n : ℕ} {q : ℝ} {I p : ℕ → ℝ}
    (hn : 0 < n) (hq : 0 ≤ q) (hq' : q ≤ 1) (hadj : Adjacent n I)
    (hp : ∀ k ∈ range (n + 1), 0 ≤ p k) (ht : ∑ k ∈ range (n + 1), p k = 1)
    (hm : ∑ k ∈ range (n + 1), p k * k = n * q)
    (hv : ∑ k ∈ range (n + 1), p k * (k - n * q : ℝ) ^ 2 = n * q * (1 - q)) :
    |(∑ k ∈ range (n + 1), p k * I k) - I ⌊n * q⌋₊| ≤ log (3 * n) + 4 * √n / exp 1 := by
  have hμ : 0 ≤ n * q := by positivity
  have hμ' : n * q ≤ (n : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg n) hq'
  have hm' : ∑ k ∈ range (n + 1), p k * ((n : ℝ) - k) = n - n * q := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ht, hm, one_mul]
  have hv' : ∑ k ∈ range (n + 1), p k * (((n : ℝ) - k) - (n - n * q)) ^ 2 =
      (n - n * q) * q := by
    calc
      _ = ∑ k ∈ range (n + 1), p k * (k - n * q : ℝ) ^ 2 :=
        sum_congr rfl fun k _ => by ring
      _ = _ := by rw [hv]; ring
  obtain ⟨hg, hg'⟩ := sqrt_variation (range (n + 1)) p (fun k => k) (n * q) (1 - q)
    hp ht (fun k _ => Nat.cast_nonneg k) hμ hm hv
  obtain ⟨hh, hh'⟩ := sqrt_variation (range (n + 1)) p (fun k => (n : ℝ) - k) (n - n * q) q
    hp ht (fun k hk => sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hk))))
    (sub_nonneg.mpr hμ') hm' hv'
  have hsum : ∑ k ∈ range (n + 1), p k * I ⌊n * q⌋₊ = I ⌊n * q⌋₊ := by
    rw [← sum_mul, ht, one_mul]
  have upper := mean_upper (F := fun k => I k - I ⌊n * q⌋₊) hp ht (scale_nonneg (3 * n))
    (scale_nonneg n) (fun _ hk => (pointwise hn hadj hμ hμ' hk).1) hg' hh'
  have lower := mean_upper (F := fun k => I ⌊n * q⌋₊ - I k) hp ht (scale_nonneg (3 * n))
    (scale_nonneg n) (fun _ hk => (pointwise hn hadj hμ hμ' hk).2) hg hh
  simp only [mul_sub, sum_sub_distrib, hsum] at upper lower
  have hscale := scale_mean_le n hq hq'
  rw [abs_le]
  constructor <;> linarith

/-- The scalar estimate needed for replacing independent noise by the shell at
the floor of its expected weight. The hypotheses isolate the two information
inequalities. The binomial moment computation is part of the proof. -/
theorem discrepancy {n : ℕ} {q J : ℝ} {I : ℕ → ℝ}
    (hn : 0 < n) (hq : 0 ≤ q) (hq' : q ≤ 1) (hadj : Adjacent n I)
    (hmix : 0 ≤ (∑ k ∈ range (n + 1), weight n q k * I k) - J)
    (hloss : (∑ k ∈ range (n + 1), weight n q k * I k) - J ≤ log (n + 1 : ℝ)) :
    |J - I ⌊n * q⌋₊| ≤ 4 * √n / exp 1 + log (3 * n) + log (n + 1 : ℝ) := by
  have h := moment_bound hn hq hq' hadj (fun k _ => weight_nonneg n hq hq' k)
    (weight_sum n q) (weight_mean n q) (weight_variance n q)
  rw [abs_le] at h ⊢
  have : 0 ≤ log (n + 1 : ℝ) := log_nonneg (by simp)
  constructor <;> linarith

private theorem exp_one_lower : (21 : ℝ) / 8 ≤ exp 1 := by
  have h := pow_le_pow_left₀ (show 0 ≤ (1 : ℝ) / 16 + 1 from by norm_num)
    (Real.add_one_le_exp (1 / 16)) 16
  rw [← Real.exp_nat_mul] at h
  norm_num at h
  linarith

/-- A pure square-root error bound, uniform in the rate and the input. -/
theorem discrepancy_uniform {n : ℕ} {q J : ℝ} {I : ℕ → ℝ}
    (hn : 0 < n) (hq : 0 ≤ q) (hq' : q ≤ 1) (hadj : Adjacent n I)
    (hmix : 0 ≤ (∑ k ∈ range (n + 1), weight n q k * I k) - J)
    (hloss : (∑ k ∈ range (n + 1), weight n q k * I k) - J ≤ log (n + 1 : ℝ)) :
    |J - I ⌊n * q⌋₊| ≤ 4 * √n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₁ := log_sqrt_bound (show 0 < 3 * (n : ℝ) from by positivity)
  have h₂ := log_sqrt_bound (show 0 < (n : ℝ) + 1 from by positivity)
  have hx : √(3 * n) ≤ 7 / 4 * √n := by
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr (by norm_num)) (sqrt_nonneg _)
  have hy : √((n : ℝ) + 1) ≤ 3 / 2 * √n := by
    have h := sqrt_le_sqrt (show (n : ℝ) + 1 ≤ 2 * n from by linarith)
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr (by norm_num)) (sqrt_nonneg _))
  apply (discrepancy hn hq hq' hadj hmix hloss).trans
  calc
    _ ≤ (4 * √n + 2 * √(3 * n) + 2 * √((n : ℝ) + 1)) / exp 1 := by
      rw [add_div, add_div]
      linarith
    _ ≤ _ := by
      apply (div_le_iff₀ (exp_pos _)).mpr
      linarith [mul_le_mul_of_nonneg_left exp_one_lower (sqrt_nonneg (n : ℝ))]

/-!
### Exact shell coupling

Letters are Pauli operators modulo phase. A label is a site and a nonidentity
letter. Multiplication by that letter at that site is an involution. For
weight `k` the allowed labels insert a new error. At weight `k+1` they remove
an error already present. We count both sets of edges.
-/

abbrev Pauli := Fin 2 × Fin 2
abbrev ErrorLetter := {p : Pauli // p ≠ 0}
abbrev Word (n : ℕ) := Fin n → Pauli
abbrev Label (n : ℕ) := Fin n × ErrorLetter

variable {n : ℕ}

/-- Number of sites on which the word is different from the identity. -/
def wt (w : Word n) : ℕ := (univ.filter fun i => w i ≠ 0).card

theorem wt_le (w : Word n) : wt w ≤ n := by
  simpa [wt] using card_le_univ (univ.filter fun i => w i ≠ 0)

/-- All Pauli words of the prescribed weight. -/
def shell (n k : ℕ) : Finset (Word n) := univ.filter fun w => wt w = k

theorem mem_shell (w : Word n) (k : ℕ) : w ∈ shell n k ↔ wt w = k := by
  simp [shell]

/-- In the two-bit group subtraction agrees with addition. -/
def toggle (t : Label n) (w : Word n) : Word n :=
  fun i => if i = t.1 then t.2.val - w i else w i

theorem toggle_eq_add (t : Label n) (w : Word n) (i : Fin n) :
    toggle t w i = if i = t.1 then t.2.val + w i else w i := by
  have h : ∀ p : Pauli, -p = p := by decide
  simp only [toggle, sub_eq_add_neg, h]

theorem toggle_involutive (t : Label n) : Function.Involutive (toggle t) := by
  intro w
  funext i
  by_cases h : i = t.1 <;> simp [toggle, h]

private def insertLabels (w : Word n) : Finset (Label n) :=
  (univ.filter fun i => w i = 0) ×ˢ univ

private def removeLabels (w : Word n) : Finset (Label n) :=
  univ.filter fun t => w t.1 = t.2.val

private theorem card_errors : Fintype.card ErrorLetter = 3 := by decide

private theorem card_labels (n : ℕ) : Fintype.card (Label n) = n * 3 := by
  rw [Fintype.card_prod, Fintype.card_fin, card_errors]

private theorem insert_degree (w : Word n) : (insertLabels w).card = (n - wt w) * 3 := by
  have h : n = (univ.filter fun i => w i = 0).card + wt w := by
    have h' := Finset.sum_ite (s := univ) (p := fun i => w i = 0) (hp := inferInstance)
      (fun _ => (1 : ℕ)) (fun _ => (1 : ℕ))
    simpa [wt] using h'
  rw [insertLabels, card_product, card_univ, card_errors]
  congr 1
  exact (Nat.sub_eq_of_eq_add h).symm

private theorem remove_degree (w : Word n) : (removeLabels w).card = wt w := by
  refine card_bij (fun t _ => t.1) ?_ ?_ ?_
  · intro t ht
    have h := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _, h.symm ▸ t.2.property⟩
  · intro t ht u hu htu
    apply Prod.ext htu
    apply Subtype.ext
    exact ((mem_filter.mp ht).2.symm.trans (congrArg w htu)).trans (mem_filter.mp hu).2
  · intro i hi
    exact ⟨(i, ⟨w i, (mem_filter.mp hi).2⟩), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩

theorem wt_toggle {w : Word n} {t : Label n} (h : w t.1 = 0) :
    wt (toggle t w) = wt w + 1 := by
  let s := univ.filter fun i => w i ≠ 0
  have hn : t.1 ∉ s := by simp [s, h]
  have he : (univ.filter fun i => toggle t w i ≠ 0) = insert t.1 s := by
    ext i
    by_cases hi : i = t.1
    · simp [hi, toggle, h, t.2.property]
    · simp [hi, toggle, s]
  unfold wt
  rw [he, card_insert_of_not_mem hn]

private theorem edge_equiv (w : Word n) (k : ℕ) (t : Label n) :
    w ∈ shell n k ∧ t ∈ insertLabels w ↔
    toggle t w ∈ shell n (k + 1) ∧ t ∈ removeLabels (toggle t w) := by
  have h : t ∈ removeLabels (toggle t w) ↔ w t.1 = 0 := by simp [removeLabels, toggle]
  have h' : t ∈ insertLabels w ↔ w t.1 = 0 := by simp [insertLabels]
  rw [mem_shell, mem_shell, h, h']
  by_cases hz : w t.1 = 0
  · rw [wt_toggle hz, Nat.add_right_cancel_iff]
  · simp [hz]

private theorem sum_degrees {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {S : Finset α} {L : α → Finset β}
    {d : ℕ} (h : ∀ w ∈ S, (L w).card = d) :
    ∑ w, ∑ t, (if w ∈ S ∧ t ∈ L w then 1 else 0 : ℕ) = S.card * d := by
  calc
    _ = ∑ w, if w ∈ S then d else 0 := by
      refine sum_congr rfl ?_
      intro w _
      by_cases hw : w ∈ S
      · simp [hw, ← sum_filter, h w hw]
      · simp [hw]
    _ = _ := by rw [← sum_filter]; simp

/-- The two uniform edge descriptions have equal numbers of edges. -/
theorem degree_balance (n k : ℕ) :
    (shell n k).card * ((n - k) * 3) = (shell n (k + 1)).card * (k + 1) := by
  have h₁ : ∀ w ∈ shell n k, (insertLabels w).card = (n - k) * 3 :=
    fun w hw => by rw [insert_degree, (mem_shell w k).mp hw]
  have h₂ : ∀ w ∈ shell n (k + 1), (removeLabels w).card = k + 1 :=
    fun w hw => by rw [remove_degree, (mem_shell w (k+1)).mp hw]
  rw [← sum_degrees h₁, ← sum_degrees h₂, sum_comm, sum_comm (s := univ) (t := univ)
    (f := fun w t => if w ∈ shell n (k + 1) ∧ t ∈ removeLabels w then 1 else (0 : ℕ))]
  refine sum_congr rfl ?_
  intro t _
  apply Fintype.sum_equiv ((toggle_involutive t).toPerm (toggle t))
  intro w
  change (if w ∈ shell n k ∧ t ∈ insertLabels w then 1 else 0) =
    (if toggle t w ∈ shell n (k + 1) ∧ t ∈ removeLabels (toggle t w) then 1 else 0)
  simp only [edge_equiv]

private theorem zero_shell (n : ℕ) : (shell n 0).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨fun _ => 0, ?_⟩
  ext w
  rw [mem_shell, mem_singleton]
  constructor
  · intro h
    have he := filter_eq_empty_iff.mp (card_eq_zero.mp h)
    exact funext fun i => not_not.mp (he (mem_univ i))
  · intro h
    simp [h, wt]

theorem card_shell (n k : ℕ) : (shell n k).card = n.choose k * 3 ^ k := by
  induction k with
  | zero => simp [zero_shell]
  | succ k ih =>
    apply Nat.mul_right_cancel (Nat.succ_pos k)
    calc
      _ = (shell n k).card * ((n - k) * 3) := (degree_balance n k).symm
      _ = n.choose k * (n - k) * 3 ^ (k + 1) := by rw [ih, pow_succ]; ring
      _ = _ := by rw [← Nat.choose_succ_right_eq, Nat.succ_eq_add_one]; ring

theorem shell_pos {k : ℕ} (hk : k ≤ n) : 0 < (shell n k).card := by
  rw [card_shell]
  exact Nat.mul_pos (Nat.choose_pos hk) (by positivity)

/-!
### Information assumptions

`F` is the coherent information, in nats, for a fixed input and a variable
classical Pauli error law. We isolate two facts about quantum information.
The first is the flag inequality from strong subadditivity and data processing.
The second is invariance under a fixed Pauli rotation of the output.
-/

section Flags

variable {W T : Type} [Fintype W] [Fintype T]

/-- Marginal mass of a flag value under the joint law of a word and a flag. -/
def flagMass (P : W → T → ℝ) (t : T) : ℝ := ∑ w, P w t

/-- Average information conditional on the flag. Terms of mass zero have
coefficient zero, so the chosen convention for their conditional law is immaterial. -/
noncomputable def withFlag (F : (W → ℝ) → ℝ) (P : W → T → ℝ) : ℝ :=
  ∑ t, flagMass P t * F (fun w => P w t / flagMass P t)

/-- Revealing a classical flag changes coherent information by a nonnegative
amount bounded by the mutual information of the word and the flag. The sums
on the right are the flag entropy and its entropy conditional on the word. -/
def FlagDataProcessing (F : (W → ℝ) → ℝ) : Prop :=
  ∀ {T : Type} [Fintype T] (P : W → T → ℝ) (r : W → ℝ),
    (∀ w t, 0 ≤ P w t) → (∀ w, ∑ t, P w t = r w) → (∑ w, r w = 1) →
    0 ≤ withFlag F P - F r ∧
    withFlag F P - F r ≤
      (∑ t, flagMass P t * (-log (flagMass P t))) -
      ∑ w, ∑ t, P w t * log (r w / P w t)

private theorem entropy_term {N x : ℝ} (hN : 0 < N) (hx : 0 ≤ x) :
    x * (-log x) ≤ x * (log N - 1) + 1 / N := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul, zero_add]
    positivity
  have hlog := log_le_sub_one_of_pos (show 0 < 1 / (N * x) from by positivity)
  rw [log_div one_ne_zero (by positivity), log_one, log_mul hN.ne' h.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog h.le
  rw [mul_sub x (1 / (N * x)), show x * (1 / (N * x)) = 1 / N from by field_simp; ring] at hmul
  linarith

theorem entropy_le_log_card (m : T → ℝ) (hc : 0 < Fintype.card T)
    (hm : ∀ t, 0 ≤ m t) (ht : ∑ t, m t = 1) :
    ∑ t, m t * (-log (m t)) ≤ log (Fintype.card T) := by
  have hN : 0 < (Fintype.card T : ℝ) := by exact_mod_cast hc
  calc
    _ ≤ ∑ t, (m t * (log (Fintype.card T) - 1) + 1 / Fintype.card T) :=
      sum_le_sum fun t _ => entropy_term hN (hm t)
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ht, one_mul, sum_const, card_univ, nsmul_eq_mul,
        mul_one_div, div_self hN.ne', sub_add_cancel]

/-- With `d` equally likely flags conditional on each word, the information
loss is at most the logarithm of the number of possible flags divided by `d`. -/
private theorem regular_flags {F : (W → ℝ) → ℝ} (hF : FlagDataProcessing F)
    {P : W → T → ℝ} {r : W → ℝ} {d : ℕ}
    (hc : 0 < Fintype.card T) (hd : 0 < d)
    (hp : ∀ w t, 0 ≤ P w t) (hr : ∀ w, ∑ t, P w t = r w)
    (ht : ∑ w, r w = 1) (hreg : ∀ w t, P w t ≠ 0 → r w = d * P w t) :
    0 ≤ withFlag F P - F r ∧ withFlag F P - F r ≤ log (Fintype.card T / (d : ℝ)) := by
  have htot : ∑ t, flagMass P t = 1 := by
    unfold flagMass
    rw [sum_comm]
    exact (sum_congr rfl (fun w _ => hr w)).trans ht
  have hcond : ∑ w, ∑ t, P w t * log (r w / P w t) = log d := by
    calc
      _ = ∑ w, r w * log d := by
        refine sum_congr rfl ?_
        intro w _
        rw [← hr w, sum_mul]
        refine sum_congr rfl ?_
        intro t _
        by_cases h : P w t = 0
        · simp [h]
        · rw [hr, hreg w t h, mul_div_cancel_right₀ _ h]
      _ = _ := by rw [← sum_mul, ht, one_mul]
  have hcard := entropy_le_log_card (flagMass P) hc
    (fun t => sum_nonneg fun w _ => hp w t) htot
  obtain ⟨hlo, hhi⟩ := hF P r hp hr ht
  rw [hcond] at hhi
  rw [log_div (Nat.cast_ne_zero.mpr hc.ne') (Nat.cast_ne_zero.mpr hd.ne')]
  exact ⟨hlo, hhi.trans (sub_le_sub_right hcard _)⟩

end Flags

/-- A fixed Pauli multiplied into all errors is a unitary change of the output. -/
def PauliInvariant (F : (Word n → ℝ) → ℝ) : Prop :=
  ∀ (t : Label n) (r : Word n → ℝ), (∀ w, 0 ≤ r w) → (∑ w, r w = 1) →
    F (fun w => r (toggle t w)) = F r

private theorem withFlag_toggle {F : (Word n → ℝ) → ℝ} (hF : PauliInvariant F)
    {P Q : Word n → Label n → ℝ} (hq : ∀ w t, 0 ≤ Q w t)
    (h : ∀ w t, P w t = Q (toggle t w) t) : withFlag F P = withFlag F Q := by
  unfold withFlag
  refine sum_congr rfl ?_
  intro t _
  have he : flagMass P t = flagMass Q t :=
    Fintype.sum_equiv ((toggle_involutive t).toPerm (toggle t)) _ _ (fun w => h w t)
  rw [he]
  by_cases hz : flagMass Q t = 0
  · simp [hz]
  have hn : 0 ≤ flagMass Q t := sum_nonneg fun w _ => hq w t
  have hnorm : ∑ w, Q w t / flagMass Q t = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hz
  have hp := hF t (fun w => Q w t / flagMass Q t)
    (fun w => div_nonneg (hq w t) hn) hnorm
  simp only [h]
  rw [hp]

/-- Uniform distribution on the shell. It is used only for weights at most `n`. -/
noncomputable def fixedWeight (n k : ℕ) (w : Word n) : ℝ :=
  if w ∈ shell n k then 1 / (shell n k).card else 0

theorem fixedWeight_nonneg (n k : ℕ) (w : Word n) : 0 ≤ fixedWeight n k w := by
  unfold fixedWeight
  split <;> positivity

theorem fixedWeight_total {k : ℕ} (hk : k ≤ n) : ∑ w, fixedWeight n k w = 1 := by
  unfold fixedWeight
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
    mul_one_div, div_self (Nat.cast_ne_zero.mpr (shell_pos hk).ne')]

private noncomputable def edgeLaw (k : ℕ) (L : Word n → Finset (Label n)) (d : ℕ)
    (w : Word n) (t : Label n) : ℝ :=
  if w ∈ shell n k ∧ t ∈ L w then 1 / ↑((shell n k).card * d) else 0

private theorem edge_nonneg (k : ℕ) (L : Word n → Finset (Label n)) (d : ℕ)
    (w : Word n) (t : Label n) : 0 ≤ edgeLaw k L d w t := by
  unfold edgeLaw
  split <;> positivity

private theorem edge_equal {k d : ℕ} {L : Word n → Finset (Label n)} (hd : 0 < d)
    {w : Word n} {t : Label n} (h : w ∈ shell n k ∧ t ∈ L w) :
    fixedWeight n k w = d * edgeLaw k L d w t := by
  rw [fixedWeight, if_pos h.1, edgeLaw, if_pos h, Nat.cast_mul, mul_one_div,
    mul_comm (↑(shell n k).card : ℝ)]
  rw [div_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hd.ne'), one_div]

private theorem edge_marginal {k d : ℕ} {L : Word n → Finset (Label n)}
    (hd : 0 < d) (hdeg : ∀ w ∈ shell n k, (L w).card = d) (w : Word n) :
    ∑ t, edgeLaw k L d w t = fixedWeight n k w := by
  by_cases hw : w ∈ shell n k
  · unfold edgeLaw fixedWeight
    simp only [hw, true_and, ite_true]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, hdeg w hw,
      Nat.cast_mul, mul_one_div, mul_comm (↑(shell n k).card : ℝ)]
    rw [div_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hd.ne'), one_div]
  · simp [edgeLaw, fixedWeight, hw]

private theorem edge_estimate {F : (Word n → ℝ) → ℝ} (hF : FlagDataProcessing F)
    {k d : ℕ} {L : Word n → Finset (Label n)} (hn : 0 < n) (hk : k ≤ n)
    (hd : 0 < d) (hdeg : ∀ w ∈ shell n k, (L w).card = d) :
    0 ≤ withFlag F (edgeLaw k L d) - F (fixedWeight n k) ∧
    withFlag F (edgeLaw k L d) - F (fixedWeight n k) ≤ log (Fintype.card (Label n) / (d : ℝ)) := by
  refine regular_flags hF (by rw [card_labels]; positivity) hd
    (edge_nonneg k L d) (edge_marginal hd hdeg) (fixedWeight_total hk) ?_
  intro w t h
  apply edge_equal hd
  by_contra hz
  exact h (if_neg hz)

/-- The adjacent estimates follow from a coupling that inserts a uniformly
chosen nonidentity Pauli at a uniformly chosen empty site. -/
theorem adjacent_from_flags {F : (Word n → ℝ) → ℝ}
    (hF : FlagDataProcessing F) (hinv : PauliInvariant F) :
    Adjacent n (fun k => F (fixedWeight n k)) := by
  intro k hk
  have hn : 0 < n := (Nat.zero_le k).trans_lt hk
  have h₁ : ∀ w ∈ shell n k, (insertLabels w).card = (n - k) * 3 :=
    fun w hw => by rw [insert_degree, (mem_shell w k).mp hw]
  have h₂ : ∀ w ∈ shell n (k + 1), (removeLabels w).card = k + 1 :=
    fun w hw => by rw [remove_degree, (mem_shell w (k+1)).mp hw]
  have hp := edge_estimate hF hn hk.le (Nat.mul_pos (Nat.sub_pos_of_lt hk) (by decide)) h₁
  have hq := edge_estimate hF hn (show k + 1 ≤ n from hk) (Nat.succ_pos k) h₂
  have he : withFlag F (edgeLaw k insertLabels ((n - k) * 3)) =
      withFlag F (edgeLaw (k + 1) removeLabels (k + 1)) := by
    apply withFlag_toggle hinv (edge_nonneg _ _ _)
    intro w t
    simp only [edgeLaw, edge_equiv, degree_balance]
  rw [he, card_labels, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk.le,
    mul_div_mul_right _ _ (by norm_num : (↑(3 : ℕ) : ℝ) ≠ 0)] at hp
  rw [card_labels, Nat.cast_mul, Nat.cast_ofNat, mul_comm (n : ℝ) 3, Nat.cast_add_one] at hq
  constructor <;> linarith

/-- Independent Pauli errors. Every particular nonidentity letter has mass
`q / 3`, and the identity has mass `1 - q`. -/
noncomputable def independent (n : ℕ) (q : ℝ) (w : Word n) : ℝ :=
  (q / 3) ^ wt w * (1 - q) ^ (n - wt w)

private def weightIndex (w : Word n) : Fin (n + 1) := ⟨wt w, Nat.lt_succ_of_le (wt_le w)⟩

private noncomputable def weightFlag (n : ℕ) (q : ℝ) (w : Word n) (t : Fin (n + 1)) : ℝ :=
  weight n q t.val * fixedWeight n t.val w

private theorem weightFlag_point (q : ℝ) (w : Word n) (t : Fin (n + 1)) :
    weightFlag n q w t = if weightIndex w = t then independent n q w else 0 := by
  by_cases h : weightIndex w = t
  · rw [if_pos h, ← h]
    change weight n q (wt w) * fixedWeight n (wt w) w = _
    rw [fixedWeight, if_pos ((mem_shell w _).mpr rfl), card_shell, weight, independent,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow]
    have hn : (↑(n.choose (wt w)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (wt_le w)).ne'
    field_simp; ring
  · have hn : w ∉ shell n t.val := fun hw => h (Fin.ext ((mem_shell w _).mp hw))
    rw [if_neg h, weightFlag, fixedWeight, if_neg hn, mul_zero]

private theorem weightFlag_row (q : ℝ) (w : Word n) :
    ∑ t, weightFlag n q w t = independent n q w := by
  simp only [weightFlag_point, Fintype.sum_ite_eq]

private theorem weightFlag_mass (q : ℝ) (t : Fin (n + 1)) :
    flagMass (weightFlag n q) t = weight n q t.val := by
  unfold flagMass weightFlag
  rw [← mul_sum, fixedWeight_total (Nat.le_of_lt_succ t.isLt), mul_one]

theorem independent_total (n : ℕ) (q : ℝ) : ∑ w, independent n q w = 1 := by
  calc
    _ = ∑ w, ∑ t, weightFlag n q w t := sum_congr rfl fun w _ => (weightFlag_row q w).symm
    _ = ∑ t : Fin (n+1), weight n q t.val := by
      rw [sum_comm]
      exact sum_congr rfl fun t _ => weightFlag_mass q t
    _ = _ := by rw [Fin.sum_univ_eq_sum_range (weight n q), weight_sum]

theorem independent_mixture {F : (Word n → ℝ) → ℝ} {q : ℝ}
    (hF : FlagDataProcessing F) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 ≤ (∑ k ∈ range (n + 1), weight n q k * F (fixedWeight n k)) - F (independent n q) ∧
    (∑ k ∈ range (n + 1), weight n q k * F (fixedWeight n k)) - F (independent n q)
      ≤ log (n + 1 : ℝ) := by
  have hp : ∀ w t, 0 ≤ weightFlag n q w t := fun w t =>
    mul_nonneg (weight_nonneg n hq hq' t.val) (fixedWeight_nonneg n t.val w)
  have hreg : ∀ w t, weightFlag n q w t ≠ 0 →
      independent n q w = (↑(1 : ℕ) : ℝ) * weightFlag n q w t := by
    intro w t h
    rw [weightFlag_point] at h ⊢
    split <;> simp_all
  have hpass := regular_flags hF (by rw [Fintype.card_fin]; positivity)
    (by decide : 0 < 1) hp (weightFlag_row q) (independent_total n q) hreg
  have he : withFlag F (weightFlag n q) =
      ∑ k ∈ range (n + 1), weight n q k * F (fixedWeight n k) := by
    unfold withFlag
    rw [sum_range]
    refine sum_congr rfl ?_
    intro t _
    rw [weightFlag_mass]
    by_cases h : weight n q t.val = 0
    · simp [h]
    · simp only [weightFlag, mul_div_cancel_left₀ _ h]
  rw [he, Fintype.card_fin, Nat.cast_add_one, Nat.cast_one, div_one] at hpass
  exact hpass

/-- The two standard information properties imply the explicit finite bound.
All arithmetic, counting and changes of law above are proved here. -/
theorem pauli_discrepancy {F : (Word n → ℝ) → ℝ} {q : ℝ}
    (hn : 0 < n) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hF : FlagDataProcessing F) (hinv : PauliInvariant F) :
    |F (independent n q) - F (fixedWeight n ⌊n * q⌋₊)| ≤
      4 * √n / exp 1 + log (3 * n) + log (n + 1 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := independent_mixture hF hq hq'
  exact discrepancy hn hq hq' (adjacent_from_flags hF hinv) hlo hhi

/-- Uniform version, including the empty word. All entropies are in nats. -/
theorem pauli_discrepancy_uniform {F : (Word n → ℝ) → ℝ} {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hF : FlagDataProcessing F) (hinv : PauliInvariant F) :
    |F (independent n q) - F (fixedWeight n ⌊n * q⌋₊)| ≤ 4 * √n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    have he : independent 0 q = fixedWeight 0 0 := by
      funext w
      have h := Nat.eq_zero_of_le_zero (wt_le w)
      simp [independent, fixedWeight, h, mem_shell, zero_shell]
    simp [he]
  · obtain ⟨hlo, hhi⟩ := independent_mixture hF hq hq'
    exact discrepancy_uniform hn hq hq' (adjacent_from_flags hF hinv) hlo hhi

private theorem amplification {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧ 8 * √((m * n : ℕ) : ℝ) < m * δ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (64 * (n : ℝ) / δ ^ 2)
  have hm' : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hm
  refine ⟨m, by exact_mod_cast hm', ?_⟩
  have hprod := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity)).mp hm) hm'
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul]
  linarith

/-- A finite positivity test. The family `X n` of admissible inputs can vary
with the length. The repetition hypothesis requires that every input can be
repeated `m` times with at least additive independent-noise information.
For coherent information, tensor powers of the same input give equality. -/
theorem exists_positive_iff_shell {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    {X : ℕ → Type*} (F : ∀ n, X n → (Word n → ℝ) → ℝ)
    (hF : ∀ n x, FlagDataProcessing (F n x)) (hinv : ∀ n x, PauliInvariant (F n x))
    (hrep : ∀ n > 0, ∀ (x : X n) (m : ℕ), 0 < m → ∃ y : X (m * n),
      m * F n x (independent n q) ≤ F (m * n) y (independent (m * n) q)) :
    (∃ n > 0, ∃ x : X n, 0 < F n x (independent n q)) ↔
    (∃ n > 0, ∃ x : X n, 4 * √n < F n x (fixedWeight n ⌊n * q⌋₊)) := by
  constructor
  · rintro ⟨n, hn, x, hx⟩
    obtain ⟨m, hm, hbig⟩ := amplification hx n
    obtain ⟨y, hy⟩ := hrep n hn x m hm
    refine ⟨m * n, Nat.mul_pos hm hn, y, ?_⟩
    have h := (abs_le.mp (pauli_discrepancy_uniform hq hq' (hF _ y) (hinv _ y))).2
    linarith
  · rintro ⟨n, hn, x, hx⟩
    refine ⟨n, hn, x, ?_⟩
    have h := (abs_le.mp (pauli_discrepancy_uniform hq hq' (hF _ x) (hinv _ x))).1
    linarith

end QubitCapacity.Shell
