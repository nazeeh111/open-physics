import CQC.CoverBasis

/-! A relative version of the variance lower bound. All table entries
can be zero, including entire columns. The binary reference distribution
is only divided out for a mean strictly between minus one and one. -/

noncomputable section
namespace CQC.Cover.Relative
open CQC.Entropy CQC.Cover.Boundary CQC.Cover.Physical Finset

def entry (u a t : ℝ) := u * (Real.log u - Real.log a - Real.log t)

theorem log_bound {u a t : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (ht : 0 < t) :
    entry u a t ≤ u * (u / (a*t) - 1) := by
  rcases hu.eq_or_lt with h|h
  · simp [entry, ← h]
  have hv := Real.log_le_sub_one_of_pos (div_pos h (mul_pos ha ht))
  rw [Real.log_div h.ne' (mul_pos ha ht).ne', Real.log_mul ha.ne' ht.ne',
    ← sub_sub] at hv
  exact mul_le_mul_of_nonneg_left hv hu

theorem column_bound {u v x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : x^2 < 1) :
    (1-x^2)*(entry u ((1+x)/2) (u+v) + entry v ((1-x)/2) (u+v)) ≤
    column u v - 2*x*(u-v) + x^2*(u+v) := by
  rcases (add_nonneg hu hv).eq_or_lt with h|h
  · have a : u = 0 := by linarith
    have b : v = 0 := by linarith
    simp [entry, column, a, b]
  have a : 0 < 1+x := by nlinarith
  have b : 0 < 1-x := by nlinarith
  refine (mul_le_mul_of_nonneg_left (add_le_add (log_bound hu (half_pos a) h)
    (log_bound hv (half_pos b) h)) (sub_nonneg.mpr hx.le)).trans_eq ?_
  rw [show 1-x^2=(1+x)*(1-x) by ring]
  unfold column
  field_simp
  ring

theorem table_identity (p : Table) :
    information p = ∑ j, (entry (p 0 j) (firstMarg p 0) (p 0 j + p 1 j) +
      entry (p 1 j) (firstMarg p 1) (p 0 j + p 1 j)) := by
  have e (u : Fin 3 → ℝ) (a : ℝ) : (∑ j, u j * Real.log a) = (∑ j, u j) * Real.log a :=
    (sum_mul _ _ _).symm
  simp only [information, entropy, secondMarg, Fin.sum_univ_two, entry, mul_sub,
    sum_add_distrib, sum_sub_distrib, add_mul, e, firstMarg]
  ring

theorem measured_variance {p : Table} (h : ∀ i j, 0 ≤ p i j)
    (hm : ∑ i, ∑ j, p i j = 1) (hx : (mean p)^2 < 1) :
    (1 - (mean p)^2) * information p ≤ variance p := by
  have m : mean p = (∑ j, p 0 j) - ∑ j, p 1 j := by rw [mean, sum_sub_distrib]
  rw [Fin.sum_univ_two] at hm
  have a : firstMarg p 0 = (1+mean p)/2 := by unfold firstMarg; linarith
  have b : firstMarg p 1 = (1-mean p)/2 := by unfold firstMarg; linarith
  rw [table_identity, a, b, Finset.mul_sum]
  refine (sum_le_sum (fun j _ => column_bound (h 0 j) (h 1 j) hx)).trans_eq ?_
  rw [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_add_distrib,
    hm, show (∑ j, (p 0 j - p 1 j)) = mean p by rfl]
  unfold variance
  ring

theorem weighted_table {p : Table} (h : ∀ i j, 0 ≤ p i j)
    (hm : ∑ i, ∑ j, p i j = 1) (hx : (mean p)^2 < 1)
    {k c : ℝ} (hk : 0 ≤ k) (hc : k ≤ c*(1-(mean p)^2)) :
    k*information p ≤ c*variance p := by
  have hd : 0 < 1 - (mean p)^2 := sub_pos.mpr hx
  apply le_of_mul_le_mul_right _ hd
  calc
    _ = k * ((1 - mean p ^ 2) * information p) := by ring
    _ ≤ k * variance p := mul_le_mul_of_nonneg_left (measured_variance h hm hx) hk
    _ ≤ c * (1 - mean p ^ 2) * variance p :=
      mul_le_mul_of_nonneg_right hc (variance_nonnegative h hm)
    _ = _ := by ring

def rate (Q R : Setting) (M : Mat AB) :=
  (1/100000000000000 : ℝ) * smallMean Q R M ^ 2 * (1 - largeMean Q R M ^ 2)

theorem weight_pair (Q R : Setting) (M : Mat AB) :
    rate Q R M ≤ (1/100000000000000 : ℝ) * mean (bornTable R M)^2 *
      (1 - mean (bornTable Q M)^2) ∧
    rate Q R M ≤ (1/100000000000000 : ℝ) * mean (bornTable Q M)^2 *
      (1 - mean (bornTable R M)^2) := by
  unfold rate smallMean largeMean
  rcases le_total |mean (bornTable Q M)| |mean (bornTable R M)| with e|e
  · rw [min_eq_left e,max_eq_right e,sq_abs,sq_abs]
    have h := pow_le_pow_left₀ (abs_nonneg _) e 2
    rw [sq_abs, sq_abs] at h
    exact ⟨by linarith, le_rfl⟩
  · rw [min_eq_right e,max_eq_left e,sq_abs,sq_abs]
    have h := pow_le_pow_left₀ (abs_nonneg _) e 2
    rw [sq_abs, sq_abs] at h
    exact ⟨le_rfl, by linarith⟩

theorem total_mean (Q : Setting) {M : Mat AB} (h : State M) :
    mean (bornTable Q M) ^ 2 ≤ 1 := by
  have he : ∑ i, ∑ j, bornTable Q M i j = 1 := by rw [born_total, h.2, Complex.one_re]
  rw [Fin.sum_univ_two] at he
  have hz := sum_nonneg (s := univ) fun j _ => born_nonnegative Q h.1 0 j
  have ho := sum_nonneg (s := univ) fun j _ => born_nonnegative Q h.1 1 j
  rw [mean, sum_sub_distrib]
  nlinarith [mul_nonneg hz ho]

theorem large_bound (Q R : Setting) {M : Mat AB} (hs : State M) :
    largeMean Q R M ^ 2 ≤ 1 := by
  unfold largeMean
  rcases le_total |mean (bornTable Q M)| |mean (bornTable R M)| with h|h
  · rw [max_eq_right h, sq_abs]
    exact total_mean R hs
  · rw [max_eq_left h, sq_abs]
    exact total_mean Q hs

theorem rate_nonneg (Q R : Setting) {M : Mat AB} (h : State M) :
    0 ≤ rate Q R M :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (large_bound Q R h))

theorem relative_bound (Q R : Setting) {M : Mat AB} (hs : State M)
    (hv : (1/100000000000000:ℝ)*reserve Q R M ≤ Real.log 2 * defect Q R M) :
    (rate Q R M / (1 + rate Q R M)) * quantum M ≤ defect Q R M := by
  have hk := rate_nonneg Q R hs
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hp := (reserve_nonnegative Q R hs)
  have hd : 0 ≤ defect Q R M :=
    nonneg_of_mul_nonneg_right ((mul_nonneg (by norm_num) hp).trans hv) h2
  rcases hk.eq_or_lt with h|h
  · rw [← h,zero_div,zero_mul]
    exact hd
  have aux (U : Setting) : ∑ i, ∑ j, bornTable U M i j = 1 := by
    rw [born_total, hs.2, Complex.one_re]
  obtain ⟨ha,hb⟩ := weight_pair Q R M
  have hq : mean (bornTable Q M)^2 < 1 := by
    by_contra hh
    have he := le_of_not_gt hh
    exact (not_le_of_lt (h.trans_le ha))
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr he))
  have hr : mean (bornTable R M)^2 < 1 := by
    by_contra hh
    have he := le_of_not_gt hh
    exact (not_le_of_lt (h.trans_le hb))
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr he))
  have qa := weighted_table (born_nonnegative Q hs.1) (aux Q) hq hk ha
  have rb := weighted_table (born_nonnegative R hs.1) (aux R) hr hk hb
  have mid : rate Q R M * (information (bornTable Q M) + information (bornTable R M)) ≤
      Real.log 2 * defect Q R M := by
    unfold reserve at hv
    linarith only [qa, rb, hv]
  have sum : rate Q R M * (mutualBits (bornTable Q M) + mutualBits (bornTable R M)) ≤
      defect Q R M := by
    rw [mutualBits, mutualBits, ← add_div, ← mul_div_assoc, div_le_iff₀ h2, mul_comm _ (Real.log 2)]
    exact mid
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  unfold defect at sum ⊢
  linarith only [sum]

end CQC.Cover.Relative
