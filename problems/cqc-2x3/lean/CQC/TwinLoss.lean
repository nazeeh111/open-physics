import CQC.TwinPencil
import Mathlib.Tactic.FieldSimp

/-! Entropy-loss bookkeeping, interpolation in x² and reciprocal weight,
and the flag term. All information gaps in this module are in nats. -/

noncomputable section
namespace CQC.Twin

def variance (A D C b : ℝ) := A - 2*b*C + b^2*D

theorem complete (A D C b g t : ℝ) :
    t*(-A+2*b*C)-g*D =
      t*(-variance A D C b-b^2*D)-g*D+2*t*b^2*D := by
  unfold variance
  ring

theorem keep_fraction {G L K F c J F₀ : ℝ} (hk : 0 ≤ K)
    (hc : c ≤ 1) (hG : 2*G ≥ L+K+F) (hF : F₀+c*J ≤ F) :
    L+c*(K+J)+F₀ ≤ 2*G := by
  linarith only [hG,hF,mul_nonneg (sub_nonneg.mpr hc) hk]

theorem mix_losses {G L A D C J κ γ c x ν θ : ℝ}
    (h₁ : L-κ*D ≤ 2*G)
    (h₂ : L+c*(J-A) - γ*D + 2*c*ν*x*C ≤ 2*G)
    (hd : 0 ≤ D) (hc : 0 < c) (hx : 0 < x) (ht : 0 < θ) (ht' : θ ≤ 1) :
    let B := (θ*γ+(1-θ)*κ)/(c*θ*x^2)+ν^2
    L+c*θ*(J-variance A D C (ν*x)-x^2*B*D) ≤ 2*G := by
  intro B
  have hid : c*θ*x^2*B = θ*γ+(1-θ)*κ+c*θ*(ν*x)^2 := by
    dsimp only [B]
    rw [mul_add,mul_div_cancel₀ _ (by positivity : c*θ*x^2 ≠ 0)]
    ring
  have h₃ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht')
  have h₄ := mul_le_mul_of_nonneg_left h₂ ht.le
  have h₅ : 0 ≤ 2*c*θ*(ν*x)^2*D := by positivity
  unfold variance
  linear_combination h₃ + h₄ + h₅ - D * hid

def affineScore (a b c y t : ℝ) := a+b*y+c*t

theorem interpolate {a b c y₀ y₁ t₀ t₁ t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1)
    (h₀ : 0 ≤ affineScore a b c y₀ t₀) (h₁ : 0 ≤ affineScore a b c y₁ t₁) :
    0 ≤ affineScore a b c ((1-t)*y₀+t*y₁) ((1-t)*t₀+t*t₁) := by
  rw [show affineScore a b c ((1-t)*y₀+t*y₁) ((1-t)*t₀+t*t₁) =
      (1-t)*affineScore a b c y₀ t₀+t*affineScore a b c y₁ t₁ by
    unfold affineScore
    ring]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h') h₀) (mul_nonneg h h₁)

theorem weight_interval {t₀ t₁ t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1)
    (a : 1 ≤ t₀) (b : 1 ≤ t₁) (u : t₀ ≤ 25/17) (v : t₁ ≤ 25/17) :
    17/25 ≤ 1/((1-t)*t₀+t*t₁) ∧ 1/((1-t)*t₀+t*t₁) ≤ 1 := by
  have hb : (1:ℝ) ≤ (1-t)*t₀+t*t₁ := by
    linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h'),
      mul_le_mul_of_nonneg_left b h]
  have hu : (1-t)*t₀+t*t₁ ≤ (25:ℝ)/17 := by
    linarith only [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr h'),
      mul_le_mul_of_nonneg_left v h]
  have hp : 0 < (1-t)*t₀+t*t₁ := by linarith
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith

def ratioScore (m c f x V W γ κ θ : ℝ) :=
  m+c*θ*x*(f-V)-(θ*γ+(1-θ)*κ)*W

theorem ratio_affine {m c f x V W d e κ θ : ℝ} (h : 0 < θ) :
    ratioScore m c f x V W (d+e*x) κ θ / θ =
      affineScore ((κ-d)*W) (c*(f-V)-e*W) (m-κ*W) x (1/θ) := by
  unfold ratioScore affineScore
  field_simp
  ring

theorem flag_identity (x₀ x₁ z₀ z₁ r ω : ℝ) :
    let p := 1-ω
    let x := p*x₀+ω*x₁
    let z := p*z₀+ω*z₁
    (p*x₀^2*(1+r*z₁)+ω*x₁^2*(1+r*z₀))*(1+r*z) -
      x^2*(1+r*z₀)*(1+r*z₁) =
    p*ω*((x₁-x₀)+r*(z*(x₁-x₀)-x*(z₁-z₀)))^2 := by
  dsimp only
  ring

theorem flag_lower {x z u v : ℝ} (hz : z^2 ≤ 1) :
    (u^2+x^2*v^2)/384 ≤ (u^2/2+(z*u-x*v)^2/24)/8 := by
  nlinarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg u),
    sq_nonneg (2*z*u-x*v),sq_nonneg u]

theorem two_weighted {A B d : ℝ} (h : 0 < d) :
    4*A*B ≤ 4/d*A^2+d*B^2 := by
  apply le_of_mul_le_mul_left _ h
  rw [mul_add,← mul_assoc d (4/d) _,mul_div_cancel₀ _ h.ne']
  nlinarith only [sq_nonneg (2*A-d*B)]

theorem cap {x y z t : ℝ} (hv : x^2+y^2 ≤ 1-z^2) (ht : t^2 ≤ 1)
    (hz : z^2 < 1) :
    (x*z*t^2)^2+(y*t)^2 ≤ (1-z^2*t^2)^2/(1-z^2) := by
  have h₀ : z^2*t^2 ≤ z^2 := by linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg z)]
  have h₁ : z^2*t^2 ≤ 1 := by linarith only [h₀,hz]
  have h₂ : (x*z*t^2)^2 ≤ x^2*t^2 := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg (sq_nonneg x) (sq_nonneg t))]
  have h₃ : (x*z*t^2)^2+(y*t)^2 ≤ 1-z^2 := by
    linarith only [h₂,hv,mul_le_mul_of_nonneg_left ht (add_nonneg (sq_nonneg x) (sq_nonneg y))]
  rw [le_div_iff₀ (sub_pos.mpr hz)]
  nlinarith only [mul_le_mul_of_nonneg_right h₃ (sub_pos.mpr hz).le,
    mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₀),
    mul_nonneg (sub_pos.mpr hz).le (sub_nonneg.mpr h₀)]

end CQC.Twin
