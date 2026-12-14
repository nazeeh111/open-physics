import Cloning.Centered

/-! Scalar implications for independent rescaling and near-optimality. -/

namespace Cloning.Profile
open scoped RealInnerProductSpace
noncomputable section

def threshold : ℝ := 64963 / 12500
def cap : ℝ := 2596579 / 500000
def mu : ℝ := (2+cap)/(3/5)

/-- For a possible violation, the diagonal bound and the geometric-mean
estimate for the off-diagonal force the smaller diagonal above 1.3.
The squared scaling ratio follows from the eigenvector equations. -/
theorem rescale (d e a l : ℝ) (le : 0 ≤ e)
    (hd : d ≤ 8/(threshold-1)) (hl : threshold ≤ l)
    (ha : 0 ≤ a) (cross : a ≤ 2 + Real.sqrt (d*e))
    (eig : (l-d)*(l-e) = a^2) :
    13/10 < e ∧ l > d ∧ (l-e)/(l-d) < (85/78)^2 := by
  have hd' : d < 1907/1000 := hd.trans_lt (by norm_num [threshold])
  have big : 64963/12500 ≤ l := hl
  have lo : 13/10 < e := by
    by_contra! small
    have up : d*e ≤ (63/40 : ℝ)^2 := by
      have h := mul_le_mul hd'.le small le (by norm_num : (0:ℝ) ≤ 1907/1000)
      linarith only [h]
    have sq : Real.sqrt (d*e) ≤ 63/40 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num,up⟩
    have bd := pow_le_pow_left₀ ha (show a ≤ 143/40 by linarith) 2
    have lb := mul_le_mul
      (show (64963:ℝ)/12500 - 1907/1000 ≤ l-d by linarith)
      (show (64963:ℝ)/12500 - 13/10 ≤ l-e by linarith)
      (by norm_num) (by linarith)
    linarith only [lb,eig,bd]
  have lt : d < l := by linarith
  refine ⟨lo,lt,(div_lt_iff₀ (sub_pos.mpr lt)).mpr ?_⟩
  linarith only [lo,hd',big]

theorem combined (a b : ℝ) (hn : 0 ≤ b) (ha : a ≤ 13/10) (hb : b ≤ 85/78) :
    a*b ≤ 17/12 := by
  have h := mul_le_mul ha hb hn (by norm_num : (0:ℝ) ≤ 13/10)
  linarith only [h]

/-- The vector v = μ Pλ + ⟨λ,ξ⟩ ξ in the profile proof. -/
theorem direction (t f a n r : ℝ) (ht : t ≤ 1) (hf : f ≤ t)
    (ha : a = mu*t + f)
    (hn : n = mu^2*t + (2*mu+1)*f)
    (hr : r = (mu+1)^2*f) :
    n ≤ (mu+1)*a ∧
    (2+cap+3/5)*n - (3/5)*r = (2+cap)*(mu+1)*a ∧
    (mu+1)-a ≤ 12*(1-t)+1-f := by
  rw [ha,hn,hr]
  unfold mu cap
  refine ⟨?_,?_,?_⟩
  · linarith only [hf]
  · ring
  · linarith only [ht]

/-- The angle argument in the augmented real Hilbert space. We use
squared norms and Cauchy–Schwarz, so the contraction need not be
written as a square matrix. -/
theorem distance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E →ₗ[ℝ] E) (u y : E)
    (hc : ∀ v, ‖L v‖ ≤ ‖v‖) (hu : ‖u‖ = 1) (hy : ‖y‖ = 1) :
    ‖L u‖ ≤ Real.sqrt (1-⟪u,y⟫^2) + ‖L y‖ := by
  let h := ⟪u,y⟫
  have hb : ‖h‖ ≤ 1 := by
    simpa only [h,hu,hy,mul_one] using norm_inner_le_norm u y
  have hm : ‖u-h • y‖^2 = 1-h^2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,hu,hy,
      mul_one,sq_abs]
    unfold h
    ring
  have he : ‖u-h • y‖ = Real.sqrt (1-h^2) := by
    rw [← hm,Real.sqrt_sq (norm_nonneg _)]
  have hh : L u = L (u-h • y)+h • L y := by simp
  calc
    _ = ‖L (u-h • y)+h • L y‖ := congrArg norm hh
    _ ≤ ‖L (u-h • y)‖ + ‖h • L y‖ := norm_add_le _ _
    _ ≤ Real.sqrt (1-h^2) + ‖L y‖ := by
      refine add_le_add ((hc _).trans_eq he) ?_
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) hb

theorem margins {m z : ℝ} (hm : 29/64 ≤ m) (hz : threshold ≤ z) :
    7/1000 < (mu+1)*((z-cap)/(z+2)) ∧
    16*(mu+1)/(m*(z+2)) < 64 ∧ mu < 12 := by
  have hz' : 64963/12500 ≤ z := hz
  have hp : 0 < z+2 := by linarith
  have hmp : 0 < m := by linarith
  unfold mu cap
  refine ⟨?_,?_,by norm_num⟩
  · rw [← mul_div_assoc]
    apply (lt_div_iff₀ hp).mpr
    linarith only [hz']
  · apply (div_lt_iff₀ (mul_pos hmp hp)).mpr
    have h := mul_le_mul hm (add_le_add_left hz' (2:ℝ)) (by norm_num) hmp.le
    linarith only [h]

end
end Cloning.Profile
