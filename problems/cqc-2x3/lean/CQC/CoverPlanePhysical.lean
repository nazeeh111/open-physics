import CQC.CoverPlanarGap
import CQC.CoverRim
import CQC.CoverSpread

/-! The supporting-plane estimate on actual density operators, in either order. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker InnerProductSpace ComplexConjugate

open CQC.Cover.Boundary CQC.Cover.Support CQC.Cover.Margin
variable {Q R : Setting} {M : Mat AB} {a b : ℝ}

theorem one_order (hp : unbiased Q.first R.first) (hs : State M)
    (h : margin a b) (hx : a ≤ smallMean Q R M) (hz : b ≤ largeMean Q R M) :
    2/100000000000000 *
      (mean (bornTable R M)^2 * variance (bornTable Q M)) ≤
      Real.log 2 * defect Q R M := by
  let L := columns Q R hp hs
  rw [born_mean,← column_variance hp hs]
  apply le_trans _ (surface_bound hp hs)
  rcases lt_or_ge (bias (redA M) Q.first ^ 2 + bias (redA M) R.first ^ 2) 1 with d|d
  · simp only [smallMean,largeMean,born_mean] at hx hz
    exact strong_sum (strong_of_sorted h hx hz d) L.pos L.mass L.first L.second
      (fun i => by linarith only [L.ball i,sq_nonneg (L.w i)])
  · have h1 := constant_average L d (fun u _ => u^2)
    have h2 := constant_average L d surface
    rw [h1,h2,sub_self,sub_self,mul_zero,mul_zero]

/-- This region uses only the qubit overlap condition and is closed under
taking singular limits. The inequalities on the sorted means are non-strict. -/
theorem plane_quantitative (hp : unbiased Q.first R.first) (hs : State M)
    (h : margin a b) (hx : a ≤ smallMean Q R M) (hz : b ≤ largeMean Q R M) :
    (1/100000000000000:ℝ) * reserve Q R M ≤ Real.log 2 * defect Q R M := by
  have hx' : a ≤ smallMean R Q M := by rw [smallMean,min_comm];exact hx
  have hz' : b ≤ largeMean R Q M := by rw [largeMean,max_comm];exact hz
  have hr := one_order (unbiased_reverse hp) hs h hx' hz'
  rw [defect,add_comm (mutualBits (bornTable R M))] at hr
  have hq := one_order hp hs h hx hz
  unfold defect at hq ⊢
  unfold reserve
  linarith only [hr,hq]

theorem plane_inequality (hp : unbiased Q.first R.first) (hs : State M)
    (h : margin a b) (hx : a ≤ smallMean Q R M) (hz : b ≤ largeMean Q R M) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M := by
  have h0 := (mul_nonneg (by norm_num) (reserve_nonnegative Q R hs)).trans
    (plane_quantitative hp hs h hx hz)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h0 (Real.log_pos (by norm_num : (1:ℝ) < 2)))

end CQC.Cover.Physical
