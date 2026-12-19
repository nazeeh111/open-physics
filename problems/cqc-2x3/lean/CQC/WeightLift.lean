import CQC.WeightHess

/-! If a diagonal entry of the radial Hessian becomes negative,
compress the other two coordinates to their Euclidean norm. -/

noncomputable section
namespace CQC.Hidden.Weights

def tripleQ (s a b c x y z u v w : ℝ) :=
  diagonal s a x*u^2+diagonal s b y*v^2+diagonal s c z*w^2+
  2*fp s*(x*u+y*v+z*w)^2

theorem diagonal_le {s a b x y : ℝ} (hb : 0 ≤ b) (ha : b ≤ a)
    (h : y^2 ≤ x^2) (ht : x^2 < 1) : diagonal s a x ≤ diagonal s b y := by
  unfold diagonal
  apply sub_le_sub le_rfl
  refine le_trans (b := b/(1-x^2)) ?_ (div_le_div_of_nonneg_right ha (sub_pos.mpr ht).le)
  exact div_le_div_of_nonneg_left hb (sub_pos.mpr ht) (sub_le_sub le_rfl h)

theorem compression {s a b c m x y z u v w : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hb' : b ≤ m) (hc' : c ≤ m) (hm : m ≤ 1)
    (hs : 0 < s) (hs' : s < 1) (he : s = x^2+y^2+z^2)
    (ht : PairTest a m) (hx : diagonal s a x < 0) :
    0 ≤ tripleQ s a b c x y z u v w := by
  let r := Real.sqrt (y^2+z^2)
  have hr : r^2 = y^2+z^2 := Real.sq_sqrt (by positivity)
  have hr' : r^2 < 1 := by linarith only [hs',he,hr,sq_nonneg x]
  have hs₂ : s = x^2 + r^2 := by linarith only [hr,he]
  have hu : ∀ i j, 0 ≤ pairQ s a m x r i j := by
    intro i j
    rw [hs₂]
    exact ht _ _ _ _ (by rwa [← hs₂]) (by rwa [← hs₂])
  have hlo : 0 ≤ diagonal s m r := by
    by_cases h : r = 0
    · rw [h]
      have hf := f_mono le_rfl hs.le hs'
      rw [show f 0 = 1 by norm_num [f,CQC.MomentLift.H]] at hf
      simpa [diagonal] using sub_nonneg.mpr (hm.trans hf)
    · have h₀ := hu r (-x)
      unfold pairQ at h₀
      rw [show x*r+r*(-x) = 0 by ring] at h₀
      by_contra! h₁
      linarith only [h₀,mul_neg_of_neg_of_pos hx (sq_pos_of_ne_zero h),
        mul_nonpos_of_nonpos_of_nonneg h₁.le (sq_nonneg (-x))]
  have hy : diagonal s m r ≤ diagonal s b y := diagonal_le hb hb'
    (by linarith only [hr,sq_nonneg z]) hr'
  have hz : diagonal s m r ≤ diagonal s c z := diagonal_le hc hc'
    (by linarith only [hr,sq_nonneg y]) hr'
  let k := (y*v+z*w)/r
  have he₁ : r*k = y*v+z*w := by
    by_cases h : r = 0
    · rw [h] at hr
      have ey : y = 0 := by nlinarith only [hr,sq_nonneg z]
      have ez : z = 0 := by nlinarith only [hr,sq_nonneg y]
      simp [h,ey,ez]
    · unfold k
      rw [mul_div_cancel₀ _ h]
  have he₂ : k^2 ≤ v^2+w^2 := by
    by_cases h : r = 0
    · simp only [k,h,div_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
    · apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero h)
      rw [← mul_pow,he₁,hr]
      linarith only [sq_nonneg (y*w-z*v)]
  have h₀ := hu u k
  unfold pairQ at h₀
  rw [he₁,← add_assoc (x*u)] at h₀
  unfold tripleQ
  linarith only [h₀,mul_le_mul_of_nonneg_left he₂ hlo,
    mul_le_mul_of_nonneg_right hy (sq_nonneg v),mul_le_mul_of_nonneg_right hz (sq_nonneg w)]

theorem three_axes {s a b x y z : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) (ha' : a ≤ 1)
    (hs : 0 < s) (hs' : s < 1) (he : s = x^2+y^2+z^2)
    (ht : PairTest a b) (u v w : ℝ) :
    0 ≤ tripleQ s a b b x y z u v w := by
  rcases lt_or_ge (diagonal s a x) 0 with hx|hx
  · exact compression hb hb le_rfl le_rfl (ha.trans ha') hs hs' he ht hx
  rcases lt_or_ge (diagonal s b y) 0 with hy|hy
  · have hg := compression (u := v) (v := u) (w := w)
      (hb.trans ha) hb le_rfl ha ha' hs hs'
      (show s = y^2+x^2+z^2 by linarith only [he]) (swapped ht) hy
    unfold tripleQ at hg ⊢
    linarith only [hg]
  rcases lt_or_ge (diagonal s b z) 0 with hz|hz
  · have hg := compression (u := w) (v := u) (w := v)
      (hb.trans ha) hb le_rfl ha ha' hs hs'
      (show s = z^2+x^2+y^2 by linarith only [he]) (swapped ht) hz
    unfold tripleQ at hg ⊢
    linarith only [hg]
  have h₁ := fp_pos hs hs'
  unfold tripleQ
  positivity

end CQC.Hidden.Weights
