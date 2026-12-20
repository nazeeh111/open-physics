import CQC.Holevo

/-! Entropy with the total mass in each of two spectral groups fixed.
All spectra and all scores are real. Empty groups and zero masses are allowed. -/

noncomputable section
namespace CQC.Tail
open Finset Real CQC.Entropy

variable {ι : Type*}

def partition (s : Finset ι) (t : ι → ℝ) :=
  ∑ i ∈ s, exp (t i * log 2)

def pressure (s : Finset ι) (t : ι → ℝ) :=
  log (partition s t) / log 2

def term (x : ℝ) : ℝ := -(x * log x) / log 2

def binary (e : ℝ) := term e + term (1-e)

theorem log2pos : 0 < log 2 := Real.log_pos (by norm_num)

theorem term_zero : term 0 = 0 := by simp [term]

theorem binary_zero : binary 0 = 0 := by simp [binary,term]

theorem weight_pos {s : Finset ι} (t : ι → ℝ) {i : ι} (hi : i ∈ s) :
    0 < partition s t :=
  sum_pos (fun _ _ => Real.exp_pos _) ⟨i,hi⟩

theorem atom {p m Z t : ℝ} (hp : 0 ≤ p) (hpm : p ≤ m) (hz : 0 < Z) :
    p * (log m + t * log 2 - log Z - log p) ≤ m * exp (t * log 2) / Z - p := by
  rcases hp.eq_or_lt with he|he
  · rw [← he,zero_mul,sub_zero]
    exact div_nonneg (mul_nonneg (le_trans hp hpm) (Real.exp_pos _).le) hz.le
  have hm := he.trans_le hpm
  have hpos := div_pos (mul_pos hm (Real.exp_pos (t * log 2))) hz
  have h := Real.log_le_sub_one_of_pos (div_pos hpos he)
  rw [Real.log_div hpos.ne' he.ne',
      Real.log_div (mul_pos hm (Real.exp_pos _)).ne' hz.ne',
      Real.log_mul hm.ne' (Real.exp_pos _).ne',Real.log_exp] at h
  exact (mul_le_mul_of_nonneg_left h hp).trans_eq (by
    rw [mul_sub,mul_div_cancel₀ _ he.ne',mul_one])

theorem group_bound (s : Finset ι) {p : ι → ℝ} (t : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    (∑ i ∈ s, (term (p i) + p i * t i)) ≤
      term (∑ i ∈ s, p i) + (∑ i ∈ s, p i) * pressure s t := by
  by_cases hs : s = ∅
  · simp [hs,term_zero]
  obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  have hz := weight_pos t hj
  let m := ∑ i ∈ s, p i
  have ha : ∀ i ∈ s, p i * (log m + t i * log 2 - log (partition s t) - log (p i)) ≤
      m * exp (t i * log 2) / partition s t - p i := by
    intro i hi
    exact atom (hp i) (single_le_sum (fun k _ => hp k) hi) hz
  have h := sum_le_sum ha
  rw [sum_sub_distrib (s:=s) (f:=fun i => m * exp (t i * log 2) / partition s t),
    ← sum_div,← mul_sum,show (∑ i ∈ s, exp (t i * log 2)) = partition s t from rfl,
    mul_div_cancel_right₀ _ hz.ne'] at h
  simp only [mul_sub,mul_add,← mul_assoc,sum_sub_distrib,sum_add_distrib,
    ← sum_mul,← show m = ∑ i ∈ s, p i from rfl] at h
  unfold term pressure
  rw [sum_add_distrib,← sum_div,sum_neg_distrib,div_add' _ _ _ log2pos.ne',
      ← mul_div_assoc,← add_div,div_le_div_iff_of_pos_right log2pos]
  change _ ≤ -(m * log m) + m * log (partition s t)
  linarith only [h]

variable [Fintype ι]

theorem mass_compl [DecidableEq ι] {p : ι → ℝ} (s : Finset ι)
    (hm : ∑ i, p i = 1) :
    ∑ i ∈ s, p i = 1 - ∑ i ∈ sᶜ, p i := by
  exact eq_sub_of_add_eq ((sum_add_sum_compl s p).trans hm)

theorem entropy_groups [DecidableEq ι] (s : Finset ι) {p : ι → ℝ} (t : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1) :
    let e := ∑ i ∈ sᶜ, p i
    bits p + ∑ i, p i * t i ≤
      binary e + ((1-e) * pressure s t + e * pressure sᶜ t) := by
  dsimp only
  have h := add_le_add (group_bound s t hp) (group_bound sᶜ t hp)
  rw [sum_add_sum_compl, mass_compl s hm, sum_add_distrib] at h
  have hb : ∑ i, term (p i) = bits p := by
    simp only [term,bits,entropy,← sum_div,sum_neg_distrib]
  rw [hb] at h
  unfold binary
  linarith only [h]

end CQC.Tail
