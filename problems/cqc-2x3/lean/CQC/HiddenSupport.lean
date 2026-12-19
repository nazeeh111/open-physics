import CQC.HiddenDisk

/-! Positivity of the denominator, the sharp horizontal-axis
condition and a calculus lemma for line segments with an endpoint
where second derivatives are not assumed. -/

open Set Filter Topology CQC.MomentLift
noncomputable section
namespace CQC.Hidden

theorem f_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) :
    f s ≤ f t := by
  rcases hst.eq_or_lt with h|h
  · rw [h]
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f fp h
    (fun r hr => (cont_f (hs.trans hr.1) (hr.2.trans_lt ht)).continuousWithinAt)
    (fun r hr => deriv_f (hs.trans_lt hr.1) (hr.2.trans ht))
  have hp := fp_pos (hs.trans_lt hu.1) (hu.2.trans ht)
  rw [he,lt_div_iff₀ (sub_pos.mpr h),zero_mul] at hp
  exact (sub_pos.mp hp).le

theorem M_lower {u v c : ℝ} (hc : c < 1) (hs : u^2+v^2 < 1) :
    1-c ≤ M c u v := by
  have hv := sq_nonneg v
  have hst : v^2 ≤ u^2+v^2 := le_add_of_nonneg_left (sq_nonneg u)
  have hl := f_mono le_rfl hv (hst.trans_lt hs)
  have h₀ : f 0 = 1 := by norm_num [f,H]
  rw [h₀] at hl
  unfold M
  linarith only [f_mono hv hst hs,mul_nonneg (sub_pos.mpr hc).le (sub_nonneg.mpr hl)]

theorem M_pos {u v c : ℝ} (hc : c < 1) (hs : u^2+v^2 < 1) :
    0 < M c u v := (sub_pos.mpr hc).trans_le (M_lower hc hs)

theorem fp_sub {s t c : ℝ} (hc : c < 1) (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    0 < fp t - c*fp s := by
  have h := fp_pos hs (hst.trans_lt ht)
  linarith only [fp_le hs hst ht,mul_pos (sub_pos.mpr hc) h]

theorem M_axis {u v c : ℝ} (hc : c < 1) (hs : u^2+v^2 < 1) :
    M c u 0 ≤ M c u v := by
  by_cases hv : v = 0
  · rw [hv]
  let F := fun t => f (u^2+t)-c*f t
  let L := fun t => fp (u^2+t)-c*fp t
  have hp := sq_pos_of_ne_zero hv
  have hq : ∀ r ∈ Icc (0:ℝ) (v^2), ContinuousWithinAt F (Icc 0 (v^2)) r := by
    intro r hr
    have h := cont_f (add_nonneg (sq_nonneg u) hr.1) (by linarith only [hs,hr.2])
    have h' := cont_f hr.1 (by linarith only [hs,hr.2,sq_nonneg u])
    exact ((h.comp (f := fun x => u^2+x) (by fun_prop)).sub
      (continuousAt_const.mul h')).continuousWithinAt
  have hr : ∀ r ∈ Ioo (0:ℝ) (v^2), HasDerivAt F (L r) r := by
    intro r hr
    have h := deriv_f (add_pos_of_nonneg_of_pos (sq_nonneg u) hr.1)
      (by linarith only [hs,hr.2])
    have h' := deriv_f hr.1 (by linarith only [hs,hr.2,sq_nonneg u])
    have hu := h.comp r ((hasDerivAt_id' r).const_add (u^2))
    rw [mul_one] at hu
    exact hu.sub (h'.const_mul c)
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope F L hp hq hr
  have hl : 0 < L t := fp_sub hc ht.1 (le_add_of_nonneg_left (sq_nonneg _))
    (by linarith only [hs,ht.2])
  rw [h, lt_div_iff₀ (sub_pos.mpr hp),zero_mul] at hl
  simpa [M,F] using (sub_pos.mp hl).le

theorem axis_identity {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    fp s + 2*s*fpp s = (1-2*(1-s)*D s)/(1-s)^2 := by
  have h := sub_pos.mpr ht
  unfold fp fpp E
  field_simp
  ring

theorem axis_test {u c : ℝ} (hs : 0 < u^2) (ht : u^2 < 1) (hc : c ≤ axis (u^2))
    (a h : ℝ) : 0 ≤ diskQ c u 0 a 0 h := by
  have hh := denom_pos hs ht
  have hp := sub_pos.mpr ht
  let r := (1-2*(1-u^2)*D (u^2))/(1-u^2)^2
  have hr : 0 < r := div_pos hh (sq_pos_of_pos hp)
  have ha : axis (u^2) = f (u^2) - (2*u*fp (u^2))^2/r := by
    unfold axis fp r
    field_simp
    ring
  have h₀ : f 0 = 1 := by norm_num [f,H]
  have hk : diskQ c u 0 a 0 h = (axis (u^2)-c)*h^2 +
      (r*a+2*u*fp (u^2)*h)^2/r := by
    have he : fp (u^2)+2*u^2*fpp (u^2) = r := axis_identity hs ht
    unfold diskQ M firstD secondD
    rw [ha]
    norm_num [h₀]
    field_simp
    linear_combination r*a^2*he
  rw [hk]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg _))
    (div_nonneg (sq_nonneg _) hr.le)

theorem line_test {F L K : ℝ → ℝ} (hF : ContinuousOn F (Icc (0:ℝ) 1))
    (h : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt F (L t) t ∧ HasDerivAt L (K t) t ∧ K t ≤ 0) :
    F 1 ≤ F 0 + L 0 := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F L zero_lt_one hF
    (fun r hr => (h r ⟨hr.1.le,hr.2⟩).1)
  obtain ⟨r,hr,hr'⟩ := exists_hasDerivAt_eq_slope L K ht.1
    (fun s hs => (h s ⟨hs.1,hs.2.trans_lt ht.2⟩).2.1.continuousAt.continuousWithinAt)
    (fun s hs => (h s ⟨hs.1.le,hs.2.trans ht.2⟩).2.1)
  have hneg := (h r ⟨hr.1.le,hr.2.trans ht.2⟩).2.2
  rw [hr',div_le_iff₀ (sub_pos.mpr ht.1),zero_mul] at hneg
  norm_num at he
  linarith only [hneg,he]

end CQC.Hidden
