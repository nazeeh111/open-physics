import CQC.HiddenSupport

/-! An explicit upper supporting plane at each point. The only
remaining bivariate inequality is the off-axis quadratic form
MinorTest, for which the article provides rational certificates. -/

open Set Filter Topology CQC.MomentLift
noncomputable section
namespace CQC.Hidden

def uGrad (c x z : ℝ) := -2*x*fp (x^2+z^2)/(M c x z)^2
def vGrad (c x z : ℝ) := -2*z*(fp (x^2+z^2)-c*fp (z^2))/(M c x z)^2

theorem v_sign {c x z : ℝ} (hc : c < 1) (hz : 0 ≤ z) (hs : x^2+z^2 < 1) :
    vGrad c x z ≤ 0 := by
  rcases hz.eq_or_lt with he|h
  · rw [← he]; simp [vGrad]
  have hp := fp_sub hc (sq_pos_of_pos h) (le_add_of_nonneg_left (sq_nonneg x)) hs
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hz) hp.le) (sq_nonneg _)

theorem interior_line {u x v z t : ℝ} (hs : x^2+z^2 < 1) (hr : u^2+v^2 < 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (x+t*(u-x))^2+(z+t*(v-z))^2 < 1 := by
  have h : 0 < (1-t)*(1-(x^2+z^2))+t*(1-(u^2+v^2)) := by
    rcases ht.1.eq_or_lt with he|hp
    · rw [← he]; simpa using hs
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hs).le)
      (mul_pos hp (sub_pos.mpr hr))
  linarith only [h,mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
    (add_nonneg (sq_nonneg (x-u)) (sq_nonneg (z-v)))]

theorem supports {u x v z c : ℝ} (hc : c < 1) (hQ : MinorTest c)
    (hA : ∀ s : ℝ, 0 < s → s < 1 → c ≤ axis s)
    (hs : x^2+z^2 < 1) (hr : u^2+v^2 < 1)
    (hpos : (0 < z ∧ 0 ≤ v) ∨ (z = 0 ∧ v = 0 ∧ 0 < x ∧ 0 ≤ u)) :
    1/M c u v ≤ 1/M c x z + (u-x)*uGrad c x z + (v-z)*vGrad c x z := by
  let a := u-x
  let b := v-z
  let U := fun t : ℝ => x+t*a
  let V := fun t : ℝ => z+t*b
  have hu : ∀ t, HasDerivAt U a t :=
    fun t => by simpa [U] using (((hasDerivAt_id' t).mul_const a).const_add x)
  have hv : ∀ t, HasDerivAt V b t :=
    fun t => by simpa [V] using (((hasDerivAt_id' t).mul_const b).const_add z)
  have ht : ∀ t ∈ Icc (0:ℝ) 1, U t^2+V t^2 < 1 := fun _ hj => interior_line hs hr hj
  have hF : ContinuousOn (fun t => 1/M c (U t) (V t)) (Icc (0:ℝ) 1) := by
    intro t hj
    have h₁ := hu t
    have h₂ := hv t
    have hs' := ht t hj
    have hq := cont_f (sq_nonneg (V t)) (by linarith only [hs',sq_nonneg (U t)])
    have hq' := cont_f (add_nonneg (sq_nonneg _) (sq_nonneg _)) hs'
    have hg := (h₁.continuousAt.pow 2).add (h₂.continuousAt.pow 2)
    have hm : ContinuousAt (fun t => M c (U t) (V t)) t :=
      (hq'.comp (f := fun t => U t^2+V t^2) hg).sub (continuousAt_const.mul (hq.comp (f := fun t => V t^2) (h₂.continuousAt.pow 2)))
    exact (continuousAt_const.div hm (M_pos hc hs').ne').continuousWithinAt
  have hh := line_test (L := fun t => slopeD c (U t) (V t) a b)
    (K := fun t => bendD c (U t) (V t) a b) hF (by
      intro t hj
      have hs' := ht t ⟨hj.1,hj.2.le⟩
      have hc' : 0 < U t^2+V t^2 ∧ (V t ≠ 0 ∨ (b = 0 ∧ ∀ r, V r = 0)) := by
        rcases hpos with ⟨hz,hv'⟩|⟨hz,hv',hx,hu'⟩
        · have hp : 0 < V t := by
            dsimp [V,b]
            linarith only [mul_pos (sub_pos.mpr hj.2) hz, mul_nonneg hj.1 hv']
          exact ⟨by positivity,Or.inl hp.ne'⟩
        · have hp : 0 < U t := by
            dsimp [U,a]
            linarith only [mul_pos (sub_pos.mpr hj.2) hx, mul_nonneg hj.1 hu']
          exact ⟨by positivity,Or.inr ⟨by simp [b,hz,hv'],by simp [V,b,hz,hv']⟩⟩
      obtain ⟨h₁,h₂⟩ := tangent_derivs (hu t) (hv t) hc'.1 hs' hc'.2 (M_pos hc hs')
      refine ⟨h₁,h₂,?_⟩
      unfold bendD
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      apply mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2:ℝ) ≤ 0)
      rcases hc' with ⟨hp,h|⟨hb,hV⟩⟩
      · exact hQ _ _ h hs' _ _ _
      · simp only [hV t,hb,zero_pow (by decide : 2 ≠ 0),add_zero] at hp hs' ⊢
        exact axis_test hp hs' (hA _ hp hs') _ _)
  have h₀ : U 0 = x := by simp [U]
  have h₁ : V 0 = z := by simp [V]
  have h₂ : U 1 = u := by simp [U,a]
  have h₃ : V 1 = v := by simp [V,b]
  simp only [h₀,h₁,h₂,h₃] at hh
  apply le_trans hh
  apply le_of_eq
  unfold slopeD firstD uGrad vGrad a b
  ring

end CQC.Hidden
