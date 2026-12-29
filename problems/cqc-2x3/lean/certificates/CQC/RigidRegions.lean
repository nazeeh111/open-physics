import CQC.RigidProduct
import CQC.SevenRows

/-! Bounds for the product of the measured informations at arbitrary
rank. The cap includes a fair smaller mean. Only the last theorem
requires the outstanding finite check. -/
noncomputable section
namespace CQC.Cover.Rigidity
open CQC.Cover.Boundary CQC.Cover.Physical CQC.Cover.Application
open CQC.Cover.Physical.Limits CQC.Cover.Boxes.Recorded CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem affine (Q : Setting) (M N : Mat AB) (t : ℝ) :
    mean (bornTable Q (blend M N t)) =
      (1-t)*mean (bornTable Q M) + t*mean (bornTable Q N) := by
  rw [born_mean,born_mean,born_mean,left_blend,blend]
  simp only [bias,Matrix.add_mul,Matrix.smul_mul,
    Matrix.trace_add,Matrix.trace_smul,Complex.add_re,Complex.smul_re,smul_eq_mul]

variable {Q R : Setting} {M : Mat AB}

/-- Approach a point on the fair axis from inside the cap at the
same larger mean. At the pole use the pure marginal directly. -/
theorem closed_cap (hp : paired Q R) (hs : State M)
    (hz : 1999/2000 ≤ largeMean Q R M) :
    1/500 * reserve Q R M ≤ Real.log 2 * defect Q R M := by
  rcases (mean_order Q R M).1.eq_or_lt with he|hx
  case inr => exact cap_quantitative hp hs hx hz
  rcases (Bloch.mean_bound hp.1 hs).eq_or_lt with h|h
  · obtain ⟨ha,hb⟩ := Bloch.pure_circle hp.1 hs h
    rw [ha,mul_zero,hb]
    exact mul_nonneg (Real.log_pos (by norm_num : (1:ℝ)<2)).le (subadditivity hs).1
  have hpz : 0 < largeMean Q R M := by linarith only [hz]
  have hg : 0 < (1-largeMean Q R M ^ 2)/2 := by
    linarith only [h,sq_nonneg (smallMean Q R M)]
  let w := min (Real.sqrt ((1-largeMean Q R M ^ 2)/2)) (largeMean Q R M)
  have hw : 0 < w := lt_min (Real.sqrt_pos.mpr hg) hpz
  have hd : w^2+largeMean Q R M ^ 2 < 1 := by
    have e := pow_le_pow_left₀ hw.le (min_le_left _ _) 2
    rw [Real.sq_sqrt hg.le] at e
    linarith only [e,hg]
  obtain ⟨u,v,hu,hpath⟩ := Entry.inward (Fair.either_zero he.symm) hw (min_le_right _ _)
  let N := seed (plane Q.first R.first u v)
  have hn : Interior N := seed_full (plane_hermitian _ _ _ _) (plane_trace _ _ _ _)
    (plane_square hp.1 u v) (hu.trans_lt hd)
  have hq : mean (bornTable Q N) = u := (seed_means hp u v).1
  have hr : mean (bornTable R N) = v := (seed_means hp u v).2
  refine le_of_tendsto_of_tendsto' ((reserve_limit hs hn Q R).const_mul (1/500))
    ((defect_limit hs hn Q R).const_mul (Real.log 2)) ?_
  intro n
  let t := 1/((n:ℝ)+1)
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := by
    unfold t
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
    simp
  have hm : smallMean Q R (Limits.path M N n) = t*w ∧
      largeMean Q R (Limits.path M N n) = largeMean Q R M := by
    unfold smallMean largeMean
    rw [Limits.path,affine Q,affine R,hq,hr]
    exact hpath t ht ht1
  have hi := Limits.interior hs hn n
  exact cap_quantitative hp ⟨hi.1.posSemidef,hi.2.1⟩ ((mul_pos ht hw).trans_eq hm.1.symm)
    (hz.trans_eq hm.2.symm)

theorem cap_bits (hp : paired Q R) (hs : State M)
    (hz : 1999/2000 ≤ largeMean Q R M) :
    (1/25000) * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M := by
  rw [show (1/25000:ℝ) = 1/500/50 by norm_num]
  exact outer_product hp hs (by linarith only [hz]) (by norm_num) (closed_cap hp hs hz)

theorem seven_lower {x z : ℝ} (h : Concrete.seven x z) : 1/5 ≤ z := by
  unfold Concrete.seven Concrete.six Concrete.four Concrete.Region SampleB01_0073.region at h
  rcases h with ((((h|h|h)|h)|h)|h) <;> linarith only [h.2.1]

theorem seven_bits (hp : paired Q R) (hs : State M)
    (region : Concrete.seven (smallMean Q R M) (largeMean Q R M)) :
    (1/20000000000) * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M := by
  rw [show (1/20000000000:ℝ) = 1/400000000/50 by norm_num]
  exact outer_product hp hs (seven_lower region) (by norm_num)
    (Concrete.on_seven hp hs region).1

theorem plane_bits (hp : paired Q R) (hs : State M)
    (hz : 1/5 ≤ largeMean Q R M)
    (ha : Plane.Above (smallMean Q R M) (largeMean Q R M)) :
    (1/5000000000000000) * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M := by
  rw [show (1/5000000000000000:ℝ) = 1/100000000000000/50 by norm_num]
  exact outer_product hp hs hz (by norm_num) (Plane.quantitative hp.1 hs ha)

theorem exterior_from_table (h : Concrete.passed = true) (hp : paired Q R) (hs : State M)
    (hz : 1/5 ≤ largeMean Q R M) :
    (1/5000000000000000) * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M := by
  rw [show (1/5000000000000000:ℝ) = 1/100000000000000/50 by norm_num]
  exact outer_product hp hs hz (by norm_num) (classified_from_table h hp hs).1

end CQC.Cover.Rigidity
#print axioms CQC.Cover.Rigidity.closed_cap
#print axioms CQC.Cover.Rigidity.cap_bits
#print axioms CQC.Cover.Rigidity.seven_lower
#print axioms CQC.Cover.Rigidity.seven_bits
#print axioms CQC.Cover.Rigidity.plane_bits
#print axioms CQC.Cover.Rigidity.exterior_from_table
