import CQC.CoverAxes

/-! The measured binary means, their order and the weights in the
quantitative inequality. An empty column contributes zero. -/
noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset Filter Topology
open CQC.Cover.Boundary
open scoped Matrix ComplexOrder Kronecker

theorem local_trace (M : Mat AB) (X : Mat A) :
    trace (M * (X ⊗ₖ (1 : Mat B))) = trace (redA M * X) := by
  rw [redA, Finset.sum_mul, trace_sum]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, one_apply, submatrix_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact sum_comm

theorem signs_trace (M : Mat AB) :
    trace (M * (signs ⊗ₖ (1 : Mat B))) = ∑ j, (M (0,j) (0,j) - M (1,j) (1,j)) := by
  rw [local_trace, trace, Fin.sum_univ_two, signs, Finset.sum_sub_distrib]
  simp only [diag_apply, Matrix.mul_diagonal, if_true, show (1:A) ≠ 0 by decide, if_false,
    mul_one, mul_neg_one, ← sub_eq_add_neg, redA, Matrix.sum_apply, submatrix_apply]

theorem local_axis (Q : Setting) :
    tensor Q * (signs ⊗ₖ (1 : Mat B)) * star (tensor Q) =
      axis Q.first ⊗ₖ (1 : Mat B) := by
  rw [tensor_star, tensor, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      onto, axis]

theorem born_mean (Q : Setting) (M : Mat AB) :
    mean (bornTable Q M) = bias (redA M) Q.first := by
  have v : trace (star (tensor Q) * M * tensor Q * (signs ⊗ₖ (1 : Mat B))) =
      trace (redA M * axis Q.first) := by
    rw [← local_trace M, ← local_axis Q, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      trace_mul_comm (star (tensor Q))]
    simp only [Matrix.mul_assoc]
  unfold bias mean bornTable
  rw [← v, signs_trace, Complex.re_sum]
  simp only [Complex.sub_re]

def smallMean (Q R : Setting) (M : Mat AB) :=
  min |mean (bornTable Q M)| |mean (bornTable R M)|

def largeMean (Q R : Setting) (M : Mat AB) :=
  max |mean (bornTable Q M)| |mean (bornTable R M)|

theorem mean_order (Q R : Setting) (M : Mat AB) :
    0 ≤ smallMean Q R M ∧ smallMean Q R M ≤ largeMean Q R M :=
  ⟨le_min (abs_nonneg _) (abs_nonneg _), min_le_max⟩

theorem mean_disk {Q R : Setting} (hq : paired Q R) {M : Mat AB} (h : Interior M) :
    smallMean Q R M ^ 2 + largeMean Q R M ^ 2 < 1 := by
  have hv := open_disk h.2.2.1 ((redA_trace M).trans h.2.1) hq.1
  simp only [smallMean, largeMean, born_mean]
  rcases le_total |bias (redA M) Q.first| |bias (redA M) R.first| with hvv|hvv
  · rw [min_eq_left hvv, max_eq_right hvv, sq_abs, sq_abs]
    exact hv
  · rw [min_eq_right hvv, max_eq_left hvv, sq_abs, sq_abs, add_comm]
    exact hv

theorem centered_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (a : ℝ) :
    0 ≤ column u v - 2*a*(u-v) + a^2*(u+v) := by
  rcases (add_nonneg hu hv).eq_or_lt with h|h
  · have x : u = 0 := by linarith
    have y : v = 0 := by linarith
    simp [x, y, column]
  · apply nonneg_of_mul_nonneg_left _ h
    unfold column
    rw [add_mul, sub_mul, div_mul_cancel₀ _ h.ne']
    nlinarith only [sq_nonneg (u-v-a*(u+v))]

theorem variance_nonnegative {p : Table} (hp : ∀ i j, 0 ≤ p i j)
    (hs : ∑ i, ∑ j, p i j = 1) : 0 ≤ variance p := by
  have h := sum_nonneg (s := univ) fun j _ =>
    centered_nonneg (hp 0 j) (hp 1 j) (mean p)
  rw [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_add_distrib] at h
  rw [Fin.sum_univ_two] at hs
  rw [hs, show (∑ j, (p 0 j - p 1 j)) = mean p by rfl] at h
  unfold variance
  linarith

def reserve (Q R : Setting) (M : Mat AB) :=
  mean (bornTable Q M) ^ 2 * variance (bornTable R M) +
  mean (bornTable R M) ^ 2 * variance (bornTable Q M)

theorem reserve_nonnegative (Q R : Setting) {M : Mat AB} (h : State M) :
    0 ≤ reserve Q R M := by
  have hv (S : Setting) : 0 ≤ variance (bornTable S M) :=
    variance_nonnegative (born_nonnegative S h.1) (by rw [born_total, h.2, Complex.one_re])
  exact add_nonneg (mul_nonneg (sq_nonneg _) (hv R)) (mul_nonneg (sq_nonneg _) (hv Q))

def mixPath (M : Mat AB) (n : ℕ) : Mat AB := mix M (1/6) (1/((n:ℝ)+1))

theorem path_full {M : Mat AB} (h : State M) (n : ℕ) : Interior (mixPath M n) := by
  apply mix_state h (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
  simp

theorem path_table (Q : Setting) (M : Mat AB) :
    Tendsto (fun n => bornTable Q (mixPath M n)) atTop (𝓝 (bornTable Q M)) := by
  have c : Continuous (fun t : ℝ => bornTable Q (mix M (1/6) t)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp_rw [born_mix]
    fun_prop
  simpa only [Function.comp_def, mixPath, mix_zero] using
    (c.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)

theorem path_mean (Q : Setting) (M : Mat AB) :
    Tendsto (fun n => mean (bornTable Q (mixPath M n))) atTop (𝓝 (mean (bornTable Q M))) := by
  have c : Continuous mean := by unfold mean; fun_prop
  exact c.continuousAt.tendsto.comp (path_table Q M)

theorem path_variance (Q : Setting) {M : Mat AB} (h : State M) :
    Tendsto (fun n => variance (bornTable Q (mixPath M n))) atTop
      (𝓝 (variance (bornTable Q M))) :=
  variance_limit (fun n => born_nonnegative Q (path_full h n).1.posSemidef) (path_table Q M)

theorem path_reserve (Q R : Setting) {M : Mat AB} (h : State M) :
    Tendsto (fun n => reserve Q R (mixPath M n)) atTop (𝓝 (reserve Q R M)) :=
  (((path_mean Q M).pow 2).mul (path_variance R h)).add
    (((path_mean R M).pow 2).mul (path_variance Q h))

theorem path_defect (Q R : Setting) {M : Mat AB} (h : State M) :
    Tendsto (fun n => defect Q R (mixPath M n)) atTop (𝓝 (defect Q R M)) := by
  simpa only [Function.comp_def, mixPath, mix_zero] using
    ((defect_curve Q R h.1).continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)

theorem quantitative_rank (Q R : Setting) (k : ℝ)
    (test : ∀ N, Interior N → k * reserve Q R N ≤ Real.log 2 * defect Q R N)
    {M : Mat AB} (h : State M) :
    k * reserve Q R M ≤ Real.log 2 * defect Q R M :=
  le_of_tendsto_of_tendsto' ((path_reserve Q R h).const_mul k)
    ((path_defect Q R h).const_mul (Real.log 2)) (fun n => test _ (path_full h n))

end CQC.Cover.Physical
