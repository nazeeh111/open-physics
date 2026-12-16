import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Transfer counterexample for q = D-1. All lengths are natural numbers.
The spin realization, local positivity and the other q are separate.
-/
noncomputable section
open Filter Topology
namespace ResidualEntropy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Z (b : ℕ) (w : ι → ℕ) : ℕ := ∑ i, b^(w i)

def multiplicity (b : ℕ) (w : ι → ℕ) (j : ι) : ℕ :=
  ∑ i ∈ Finset.univ.erase j, b^(w i)

def spectrum (b m : ℕ) : Option (Fin m) → ℝ
  | none => b
  | some _ => 1

omit [DecidableEq ι] in
/-- Rectangle permutation and independence of the transfer from the time side. -/
theorem symmetric (b : ℕ) (w : ι → ℕ) (e : Equiv.Perm ι) :
    Z b (w ∘ e) = Z b w :=
  Equiv.sum_comp e (fun i => b^(w i))

theorem fixed_slice (b : ℕ) (w : ι → ℕ) (j : ι) (t : ℕ) :
    multiplicity b (Function.update w j t) j = multiplicity b w j := by
  apply Finset.sum_congr rfl
  intro i h
  rw [Function.update_of_ne (Finset.mem_erase.mp h).1]

theorem transfer (b : ℕ) (w : ι → ℕ) (j : ι) :
    ∑ i, (spectrum b (multiplicity b w j) i)^(w j) = (Z b w : ℝ) := by
  have h : b^(w j) + multiplicity b w j = Z b w :=
    Finset.add_sum_erase Finset.univ (fun i => b^(w i)) (Finset.mem_univ j)
  rw [← h, Fintype.sum_option]
  simp [spectrum]

theorem gap (b m : ℕ) (hb : 1 < b) (i : Fin m) :
    0 < spectrum b m (some i) ∧ spectrum b m (some i) < spectrum b m none ∧
    Real.log (spectrum b m none/spectrum b m (some i)) = Real.log b ∧
    0 < Real.log (b : ℝ) := by
  have h : 1 < (b : ℝ) := by exact_mod_cast hb
  simp [spectrum, h, Real.log_pos h]

def W (b m t : ℕ) : ℝ :=
  ∑ i, (spectrum b m i / spectrum b m none)^t

theorem heat (b m t : ℕ) (hb : 1 < b) :
    W b m t = 1 + (m : ℝ)/(b : ℝ)^t := by
  have bp : 0 < (b : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hb
  rw [W,Fintype.sum_option]
  simp [spectrum,bp.ne',div_eq_mul_inv]

theorem at_least_one (b : ℕ) (w : ι → ℕ) {i j : ι} (ij : i ≠ j) :
    b^(w i) ≤ multiplicity b w j :=
  Finset.single_le_sum (f := fun k => b^(w k)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨ij, Finset.mem_univ i⟩)

theorem log_heat (b n t m : ℕ) (hb : 1 < b) (hm : b^n ≤ m) :
    ((n:ℝ)-t)*Real.log b ≤ Real.log (W b m t) := by
  have bp : 0 < (b : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hb
  have h : (b:ℝ)^n ≤ m := by exact_mod_cast hm
  have hdiv := div_le_div_of_nonneg_right h (pow_pos bp t).le
  have hle : (b:ℝ)^n / (b:ℝ)^t ≤ 1 + (m:ℝ)/(b:ℝ)^t := by linarith
  have H := Real.log_le_log (by positivity) hle
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at H
  rw [heat b m t hb]
  linarith

/-- Uniform obstruction to a sublinear log W for inverse temperatures ≤ α n. -/
theorem slab (b n : ℕ) (w : ι → ℕ) {i j : ι} (ij : i ≠ j)
    (hb : 1 < b) (hn : 0 < n) (hw : w i = n)
    {α : ℝ} (hα : α < 1) (ht : (w j : ℝ) ≤ α*n) :
    0 < (1-α)*Real.log b ∧
    (1-α)*Real.log b ≤ Real.log (W b (multiplicity b w j) (w j))/n := by
  have h : 1 < (b : ℝ) := by exact_mod_cast hb
  have hp := Real.log_pos h
  have hcard := at_least_one b w ij
  rw [hw] at hcard
  constructor
  · exact mul_pos (sub_pos.mpr hα) hp
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right ht hp.le])
    (log_heat b n (w j) _ hb hcard)

/-- The two-dimensional residual pressure at fixed time is log b. -/
theorem residual (b t : ℕ) (hb : 1 < b) :
    Tendsto (fun n : ℕ => Real.log (W b (b^n) t) / n)
       atTop (𝓝 (Real.log b)) := by
  have h : 1 < (b : ℝ) := by exact_mod_cast hb
  have bp : 0 < (b : ℝ) := lt_trans zero_lt_one h
  have hc (c : ℝ) : Tendsto (fun n : ℕ => c / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lo : Tendsto (fun n : ℕ => Real.log b - t*Real.log b/(n:ℝ))
      atTop (𝓝 (Real.log b)) := by
    simpa using (tendsto_const_nhds (x := Real.log b)).sub (hc (t*Real.log b))
  have hi : Tendsto (fun n : ℕ => Real.log b + Real.log 2/(n:ℝ))
      atTop (𝓝 (Real.log b)) := by
    simpa using (tendsto_const_nhds (x := Real.log b)).add (hc (Real.log 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith [log_heat b n t (b^n) hb le_rfl]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have he : W b (b^n) t ≤ 2*(b:ℝ)^n := by
      rw [heat b _ t hb, Nat.cast_pow]
      have hdiv := div_le_self (pow_pos bp n).le (one_le_pow₀ h.le (n := t))
      linarith [one_le_pow₀ h.le (n := n)]
    have hp : 0 < W b (b^n) t := by rw [heat b _ t hb]; positivity
    have hl := Real.log_le_log hp he
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hl
    rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    linarith

theorem square_multiplicity (b n t : ℕ) :
    multiplicity b (fun i : Bool => if i then n else t) false = b^n := by
  have h : Finset.univ.erase false = ({true} : Finset Bool) := by decide
  rw [multiplicity, h, Finset.sum_singleton]
  rfl

theorem double_limit (b : ℕ) (hb : 1 < b) (t : ℕ) :
    Tendsto (fun n : ℕ =>
        Real.log (W b (multiplicity b (fun i : Bool => if i then n else t) false) t) / n)
       atTop (𝓝 (Real.log b)) ∧ 0 < Real.log (b : ℝ) := by
  simp only [square_multiplicity]
  exact ⟨residual b t hb,Real.log_pos (by exact_mod_cast hb)⟩

/-- Even allowing all natural times, no sequence with times ≤ α n can
make the normalized log trace converge to zero on equal transverse sides. -/
theorem no_third_law (b : ℕ) (hb : 1 < b)
    {i j : ι} (ij : i ≠ j) (t : ℕ → ℕ) {α : ℝ} (hα : α < 1)
    (ht : ∀ᶠ n : ℕ in atTop, (t n : ℝ) ≤ α*n) :
    ¬Tendsto (fun n : ℕ =>
       Real.log (W b (multiplicity b (Function.update (fun _ => n) j (t n)) j) (t n)) / n)
       atTop (𝓝 0) := by
  have hp : 0 < (1-α)*Real.log b := mul_pos (sub_pos.mpr hα)
    (Real.log_pos (by exact_mod_cast hb))
  intro h
  apply (not_le.mpr hp)
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht] with n hn hnt
  have cs := slab b n (Function.update (fun _ => n) j (t n)) ij hb hn
    (by simp [ij]) hα (by simpa using hnt)
  simpa only [Function.update_self] using cs.2

/-- Pressure limit of the q=1 formula in every dimension, obtained by
taking s n = n^(D-2) and c = D-1. -/
theorem line_limit (b t : ℕ) (hb : 1 < b)
    (s : ℕ → ℕ) (hs : ∀ n : ℕ, 0 < n → 1 ≤ s n)
    {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (fun n : ℕ =>
       Real.log (1+c*((b:ℝ)^n/(b:ℝ)^t)^(s n)) / ((n:ℝ)*(s n)))
      atTop (𝓝 (Real.log b)) := by
  have h : 1 < (b : ℝ) := by exact_mod_cast hb
  have bp : 0 < (b : ℝ) := lt_trans zero_lt_one h
  have hl := (Real.log_pos h).le
  have hp : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hu : 0 ≤ Real.log (1+c) := Real.log_nonneg (by linarith)
  have c0 (x : ℝ) : Tendsto (fun n : ℕ => x / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lo : Tendsto (fun n : ℕ => Real.log b - t*Real.log b/(n:ℝ))
      atTop (𝓝 (Real.log b)) := by
    simpa using (tendsto_const_nhds (x := Real.log b)).sub (c0 (t*Real.log b))
  have hi : Tendsto (fun n : ℕ => Real.log b + Real.log (1+c)/(n:ℝ))
      atTop (𝓝 (Real.log b)) := by
    simpa using (tendsto_const_nhds (x := Real.log b)).add (c0 (Real.log (1+c)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hz : 0 < (s n:ℝ) := by exact_mod_cast hs n hn
    have hv : 0 < ((b:ℝ)^n/(b:ℝ)^t)^(s n) := by positivity
    have hi' := Real.log_le_log hv
      (show ((b:ℝ)^n/(b:ℝ)^t)^(s n) ≤
         1+c*((b:ℝ)^n/(b:ℝ)^t)^(s n) by
         linarith [mul_le_mul_of_nonneg_right hc hv.le])
    rw [Real.log_pow,Real.log_div (by positivity) (by positivity),
        Real.log_pow,Real.log_pow] at hi'
    rw [le_div_iff₀ (by positivity),←mul_assoc,sub_mul,div_mul_cancel₀ _ hn'.ne']
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hz : 1 ≤ (s n:ℝ) := by exact_mod_cast hs n hn
    have hz' : 0 < (s n:ℝ) := by linarith
    have hd : (b:ℝ)^n/(b:ℝ)^t ≤ (b:ℝ)^n :=
      div_le_self (pow_pos bp n).le (one_le_pow₀ h.le)
    have hc' := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hd (s n)) hp.le
    have hb' : 1 ≤ ((b:ℝ)^n)^(s n) := one_le_pow₀ (one_le_pow₀ h.le)
    have he : 1+c*((b:ℝ)^n/(b:ℝ)^t)^(s n) ≤ (1+c)*((b:ℝ)^n)^(s n) := by linarith
    have hlog := Real.log_le_log (by positivity) he
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hlog
    rw [div_le_iff₀ (by positivity),←mul_assoc,add_mul,div_mul_cancel₀ _ hn'.ne']
    linarith [mul_le_mul_of_nonneg_left hz hu]

#print axioms symmetric
#print axioms fixed_slice
#print axioms transfer
#print axioms gap
#print axioms heat
#print axioms at_least_one
#print axioms log_heat
#print axioms slab
#print axioms residual
#print axioms square_multiplicity
#print axioms double_limit
#print axioms no_third_law
#print axioms line_limit
end ResidualEntropy
