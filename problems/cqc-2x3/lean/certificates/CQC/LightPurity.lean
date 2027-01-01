import CQC.PlaneCircle

/-! From the purity of the qubit marginal to bounds on both measured
biases. There is no restriction on the imaginary Bloch coordinate. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Cover.Boundary
open scoped Matrix ComplexOrder
set_option maxHeartbeats 7000000

variable {Q R : Setting} {M : Mat AB}

theorem mean_purity (hp : unbiased Q.first R.first) (hs : State M) :
    smallMean Q R M ^ 2 + largeMean Q R M ^ 2 ≤
      2*(trace (redA M * redA M)).re - 1 := by
  have hm := redA_psd hs.1
  have coord := purity_coord Q.first hm
  rw [mass,redA_trace,hs.2,Complex.one_re,one_pow] at coord
  have a : Complex.normSq (off Q.first R.first (redA M)) =
      Complex.normSq (coordinates Q.first (redA M) 0 1) := by
    rw [off,map_mul,phase hp,mul_one]
  rw [← a,Complex.normSq_apply] at coord
  rw [sum_means,mean_form,mean_form,pol_other hp hm]
  linarith only [coord,sq_nonneg (off Q.first R.first (redA M)).im]

/-- This rational threshold suffices. The smaller bias is at most the root
mean square of the two biases. -/
theorem purity_limits (hp : unbiased Q.first R.first) (hs : State M)
    (hq : (trace (redA M * redA M)).re ≤ 1/2 + (22641509/100000000:ℝ)^2) :
    smallMean Q R M ≤ 22641509/100000000 ∧ largeMean Q R M ≤ 2/5 := by
  have ht := mean_purity hp hs
  have ord := mean_order Q R M
  have ho := pow_le_pow_left₀ ord.1 ord.2 2
  constructor
  · by_contra! h
    have eq : (22641509/100000000:ℝ)^2 < smallMean Q R M ^ 2 := by
      nlinarith only [h]
    linarith only [ht,hq,ho,eq]
  · by_contra! h
    have hx := sq_nonneg (smallMean Q R M)
    have eq : (2/5:ℝ)^2 < largeMean Q R M ^ 2 := by nlinarith only [h]
    linarith only [ht,hq,hx,eq]

end CQC.Cover.Physical.Bloch
#print axioms CQC.Cover.Physical.Bloch.mean_purity
#print axioms CQC.Cover.Physical.Bloch.purity_limits
