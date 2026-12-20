import CQC.TwinSpatial

/-! Projection onto the two directions of the rank-two perturbation,
with both compressed eigenvalues allowed to coincide. -/

noncomputable section
namespace CQC.Twin

theorem eigen_plus (z t v e d : ℝ) :
    z*(e+d)+t*((1-v)*e+(1-v)*d) = (z+t*(1-v))*(e+d) := by ring

theorem eigen_minus (z t v e d : ℝ) :
    z*(e-d)+t*((-v-1)*e+(1+v)*d) = (z-t*(1+v))*(e-d) := by ring

theorem projected_weights (s v x b c : ℝ) (h : v^2 < 1) :
    (s*x-b+c)^2/(2*(1-v))+(s*x-b-c)^2/(2*(1+v)) =
    ((s*x-b)^2+2*v*(s*x-b)*c+c^2)/(1-v^2) := by
  have hl : 0 < 1-v := by nlinarith
  have hr : 0 < 1+v := by nlinarith
  have ht : 0 < 1-v^2 := sub_pos.mpr h
  field_simp
  ring

theorem spectral_formula {v : ℝ} (h : v^2 < 1)
    (t u a H h' P M : ℝ) :
    let yp := t*(1-v)
    let ym := -t*(1+v)
    let hp := H+h'*yp+P*yp^2
    let hm := H+h'*ym+M*ym^2
    (u+a)^2/(2*(1-v))*(hp-H)+(u-a)^2/(2*(1+v))*(hm-H) =
      2*h'*(t*u)*a+(1-v)/2*P*(t*u+t*a)^2+(1+v)/2*M*(t*u-t*a)^2 := by
  have hl : 0 < 1-v := by nlinarith
  have hr : 0 < 1+v := by nlinarith
  dsimp only
  field_simp
  ring

def form (H L K t q a m : ℝ) := H*m+2*L*q*a+K*(q^2+t^2*a^2)

theorem expansion (H h K₁ K₂ t q a m : ℝ) :
    H*m+2*h*q*a+K₁*(q+t*a)^2+K₂*(q-t*a)^2 =
      form H (h+t*(K₁-K₂)) (K₁+K₂) t q a m := by
  unfold form
  ring

theorem data_monotone {H H' h K₁ K₂ K₁' K₂' t q a m : ℝ}
    (hh : H ≤ H') (hm : 0 ≤ m) (h₁ : K₁ ≤ K₁') (h₂ : K₂ ≤ K₂') :
    form H (h+t*(K₁-K₂)) (K₁+K₂) t q a m ≤
    form H' (h+t*(K₁'-K₂')) (K₁'+K₂') t q a m := by
  rw [← expansion,← expansion]
  linarith only [mul_le_mul_of_nonneg_right hh hm, mul_le_mul_of_nonneg_right h₁
    (sq_nonneg (q+t*a)), mul_le_mul_of_nonneg_right h₂ (sq_nonneg (q-t*a))]

theorem normalize (H L K t x B w a m : ℝ) :
    form H L K t (x*B-t*(x*B*w)) (x*B*a) ((x*B)^2*m) =
      (x*B)^2*form H L K t (1-t*w) a m := by
  unfold form
  ring

theorem flag_nodes (p z₀ zf t v : ℝ) :
    (p*z₀+(1-p)*zf+p*t*(1-v) = p*(z₀+t*(1-v))+(1-p)*zf) ∧
    (p*z₀+(1-p)*zf-p*t*(1+v) = p*(z₀-t*(1+v))+(1-p)*zf) := by
  constructor <;> ring

theorem bound_node {p z yf : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hz : -1 ≤ z ∧ z ≤ 1) (hf : -1 ≤ yf ∧ yf ≤ 1) :
    -1 ≤ p*z+(1-p)*yf ∧ p*z+(1-p)*yf ≤ 1 := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hz.1 hp,
      mul_le_mul_of_nonneg_left hf.1 (sub_nonneg.mpr hp')]
  · linarith only [mul_le_mul_of_nonneg_left hz.2 hp,
      mul_le_mul_of_nonneg_left hf.2 (sub_nonneg.mpr hp')]

theorem range_param {v t z : ℝ} (hz : z < 1) (ht : 0 ≤ t)
    (hv : v ≤ 2/5) (hp : z+t*(1-v) ≤ 1) :
    0 ≤ t/(1-z) ∧ t/(1-z) ≤ 42/25 := by
  have h : 0 < 1-z := sub_pos.mpr hz
  rw [div_le_iff₀ h]
  exact ⟨div_nonneg ht h.le,by linarith only [hp,h,mul_le_mul_of_nonneg_left hv ht]⟩

end CQC.Twin
