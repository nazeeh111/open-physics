import CQC.PlaneProjection

/-! If the two squared means sum to one, all positive-mass conditional
coordinates are constant. This argument uses neither an entropy
derivative at a pure state nor unbiasedness on the qutrit. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset CQC.Entropy CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem saturated_average {ι : Type*} [Fintype ι] {x z : ℝ} (w u v : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hu : ∑ i, w i*u i = x) (hv : ∑ i, w i*v i = z)
    (hd : ∀ i, u i^2+v i^2 ≤ 1) (hs : x^2+z^2 = 1) (g : ℝ → ℝ) :
    ∑ i, w i*g (u i) = g x := by
  have h1 : ∑ i, w i*(u i^2+v i^2) ≤ ∑ i, w i :=
    sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) (hd i)
  simp only [mul_add,sum_add_distrib,hw1] at h1
  have h2 : ∑ i, w i*(u i-x)^2 ≤ 0 := by
    simp only [sub_sq,mul_add,mul_sub,← mul_assoc,sum_add_distrib,
      sum_sub_distrib,mul_right_comm (w _) 2,← sum_mul,hu,hw1]
    linarith only [h1,hs,Hidden.mean_sq hw hw1 hv]
  have e (i : ι) : w i * g (u i) = w i * g x := by
    rcases (hw i).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    have he : u i = x := by
      by_contra hn
      exact (not_le.mpr (mul_pos h (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))))
        ((single_le_sum (f := fun j => w j*(u j-x)^2)
          (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (mem_univ i)).trans h2)
    rw [he]
  simp only [e,← sum_mul,hw1,one_mul]

theorem pure_readout {Q R : Setting} {M : Mat AB} (hp : unbiased Q.first R.first)
    (hs : State M) (he : mean (bornTable Q M)^2+mean (bornTable R M)^2 = 1) :
    mutualBits (bornTable Q M) = 0 ∧ variance (bornTable Q M) = 0 := by
  rw [mean_form,mean_form] at he
  have eq := saturated_average (weights Q.second M)
    (scores Q.first Q.second M) (scores R.first Q.second M)
    (ensemble hp Q.second hs).pos (weights_sum _ hs) (pol_sum _ _ hs)
    (pol_sum _ _ hs) (circle hp Q.second hs) he
  constructor
  · have h := table_info Q hs
    rw [Hidden.holevo] at h
    have e := eq (fun t => Hidden.energy (t^2))
    rw [e,sub_self,zero_div] at h
    exact (mul_eq_zero.mp h).resolve_left (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [variance_form]
  exact sub_eq_zero.mpr (eq (fun t => t^2))

theorem sum_means (Q R : Setting) (M : Mat AB) :
    smallMean Q R M^2 + largeMean Q R M^2 =
    mean (bornTable Q M)^2 + mean (bornTable R M)^2 := by
  unfold smallMean largeMean
  rcases le_total |mean (bornTable Q M)| |mean (bornTable R M)| with h|h
  · rw [min_eq_left h,max_eq_right h,sq_abs,sq_abs]
  rw [min_eq_right h,max_eq_left h,sq_abs,sq_abs,add_comm]

theorem mean_bound {Q R : Setting} {M : Mat AB} (hp : unbiased Q.first R.first) (hs : State M) :
    smallMean Q R M^2 + largeMean Q R M^2 ≤ 1 := by
  have h := length_bound hp (redA_psd hs.1)
  rw [mass,redA_trace,hs.2,Complex.one_re,one_pow] at h
  rw [sum_means,mean_form,mean_form]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans h

theorem pure_circle {Q R : Setting} {M : Mat AB} (hp : unbiased Q.first R.first)
    (hs : State M) (he : smallMean Q R M^2 + largeMean Q R M^2 = 1) :
    reserve Q R M = 0 ∧ defect Q R M = quantum M := by
  rw [sum_means] at he
  obtain ⟨q,a⟩ := pure_readout hp hs he
  obtain ⟨r,b⟩ := pure_readout (unbiased_reverse hp) hs (by rwa [add_comm])
  simp only [reserve,a,b,mul_zero,defect,q,r,add_zero,sub_zero,and_self]

end CQC.Cover.Physical.Bloch
