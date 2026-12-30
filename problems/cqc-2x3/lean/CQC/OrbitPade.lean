import CQC.HiddenRadial

/-! The lower rational approximation grows from one at the origin.
Its error has strictly positive derivative on the open radius. -/
noncomputable section
namespace CQC.Orbit
open CQC.MomentLift
set_option maxHeartbeats 1400000

theorem lower_ratio {r : ℝ} (h : 0 < r) (hs : r < 1) :
    r*(15-4*r^2)/(15-9*r^2) < A r := by
  have p := incOn (f := fun t => A t - t*(15-4*t^2)/(15-9*t^2))
      (d := fun t => 1/(1-t^2) - (225-45*t^2+36*t^4)/(15-9*t^2)^2)
      h (fun t ht => by
        have ht' : t < 1 := ht.2.trans_lt hs
        have hq : 15-9*t^2 ≠ 0 := by nlinarith [ht.1]
        have hd := hasDerivAt_id' t
        convert (hasDeriv_A ht.1 ht').sub
          ((hd.mul (((hd.pow 2).const_mul 4).const_sub 15)).div
            (((hd.pow 2).const_mul 9).const_sub 15) hq) using 1
        ring) (fun t ht => by
        have h₁ : 0 < 1-t^2 := by nlinarith [ht.1,ht.2.trans hs]
        have h₂ : 0 < 15-9*t^2 := by linarith only [h₁]
        rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos h₂) h₁]
        linarith only [pow_pos ht.1 6])
  simpa using p

theorem radial_lower {r : ℝ} (hr : 0 ≤ r) (hs : r < 1) :
    15-4*r^2 ≤ (15-9*r^2)*H r := by
  rcases hr.eq_or_lt with h|h
  · subst r; norm_num [H]
  have t := lower_ratio h hs
  rw [div_lt_iff₀ (show 0 < 15-9*r^2 by nlinarith only [h,hs])] at t
  rw [H, if_neg h.ne', ← mul_div_assoc, le_div_iff₀ h]
  linarith only [t]

theorem basic_lower {r : ℝ} (hr : 0 ≤ r) (hs : r < 1) :
    1 ≤ H r ∧ 1 ≤ (1-r^2/3)*H r := by
  have s : 1 ≤ (1-r^2/3)*H r := by
    rcases hr.eq_or_lt with h|h
    · subst r; norm_num [H]
    have t := Hidden.lower_A h hs
    rw [div_lt_iff₀ (show 0 < 3-r^2 by nlinarith only [h,hs])] at t
    rw [H, if_neg h.ne', ← mul_div_assoc, le_div_iff₀ h]
    linarith only [t]
  have hp : 0 < H r := by
    have a : 0 ≤ 1-r^2/3 := by nlinarith only [hr,hs]
    exact pos_of_mul_pos_right (zero_lt_one.trans_le s) a
  exact ⟨by linarith only [s,mul_nonneg (sq_nonneg r) hp.le],s⟩

end CQC.Orbit
#print axioms CQC.Orbit.lower_ratio
#print axioms CQC.Orbit.radial_lower
#print axioms CQC.Orbit.basic_lower
