import CQC.VerticalMoved

/-! The additional curvature in the vertical variable can be retained
without dividing by the displacement from contact. The proof compares
the exact resolvent remainder with its value at zero. -/

noncomputable section
namespace CQC.Cover.Vertical
open MeasureTheory CQC.MomentLift CQC.Hidden CQC.Small

variable {a b v r s : ℝ}

theorem remainder_origin (hr : r ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hv : 0 ≤ v) (hd : a+b < 1) (he : a+v < 1) :
    remainder r a b 0 ≤ remainder r a b v := by
  have hq := R_positive hr hb (by linarith)
  have h₀ : R r 0 = 1 := by simp [R]
  have hh := difference hr (a := 0) le_rfl hv (by linarith)
  rw [zero_add,h₀,one_mul] at hh
  have hc : R r v - 1 ≤ R r (a+v) - R r a := by
    rw [hh,difference hr ha hv he]
    exact mul_le_mul_of_nonneg_left ((R_larger hr ha hv he).trans
      (le_mul_of_one_le_left (R_positive hr (add_nonneg ha hv) he).le
        (R_one hr ha (by linarith)))) (mul_nonneg hv hr.1)
  have hn : 0 ≤ R r v - 1 := sub_nonneg.mpr (R_one hr hv (by linarith))
  have hm := mul_le_mul (pow_le_pow_left₀ hq.le (R_larger hr ha hb hd) 2) hc hn
    (sq_nonneg _)
  rw [remainder,remainder,add_zero,h₀]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
  unfold c
  linarith only [hm,mul_nonneg (sq_nonneg (R r b)) hn]

set_option maxHeartbeats 600000 in
theorem kernel_bonus (hr : r ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a)
    (hb : 0 < b) (hd : a+b < 1) (y : ℝ) (he : a+b*y^2 < 1) :
    (1-(y^2-1)^2)*kernel r a b + (y^2-1+(y^2-1)^2)*slope r a b ≤
      y^2*kernel r a (b*y^2) := by
  have ht := mul_nonneg hb.le (sq_nonneg y)
  have h₀ := exact_tangent hr ha hb.le (v := 0) le_rfl hd (by linarith)
  have h₁ := exact_tangent hr ha hb.le ht hd he
  have h₂ := mul_le_mul_of_nonneg_left (remainder_origin hr ha hb.le ht hd he)
    (sq_nonneg (b*y^2-b))
  apply le_of_mul_le_mul_left _ hb
  linarith only [h₁,h₂,congrArg (fun z : ℝ => (y^2-1)^2*z) h₀]

theorem rate_bonus (ha : 0 ≤ a) (hb : 0 < b) (hd : a+b < 1)
    (y : ℝ) (he : a+b*y^2 < 1) :
    (1-(y^2-1)^2)*D a b + (y^2-1+(y^2-1)^2)*rate a b ≤ y^2*D a (b*y^2) := by
  exact (((mean_D ha hb.le hd).scale (1-(y^2-1)^2)).add
    ((mean_rate ha hb.le hd).scale (y^2-1+(y^2-1)^2))).mono
    ((mean_D ha (mul_nonneg hb.le (sq_nonneg y)) he).scale (y^2))
    (fun _ hr => kernel_bonus hr ha hb hd y he)

theorem extra_support (hs : 0 ≤ s) (hb : 0 < b) (hd : s+b < 1)
    (y : ℝ) (he : s+b*y^2 < 1) :
    K s b+(y^2-1)*W s b+(y^2-1)^2*(W s b-K s b) ≤ y^2*K s (b*y^2) := by
  have f := (D_int hs hb.le hd).const_mul (1-(y^2-1)^2)
  have g := (rate_int hs hb.le hd).const_mul (y^2-1+(y^2-1)^2)
  have h := integral_mono (f.add g)
    ((D_int hs (mul_nonneg hb.le (sq_nonneg y)) he).const_mul (y^2))
    (fun p => rate_bonus (mul_nonneg p.property.1 hs) hb
      (inside hs hd p) y (inside hs he p))
  simp only [Pi.add_apply,integral_add f g,integral_const_mul] at h
  rw [K,K,W]
  linarith only [h]

end CQC.Cover.Vertical
