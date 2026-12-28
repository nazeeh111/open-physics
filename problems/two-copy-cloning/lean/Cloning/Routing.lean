import Cloning.OneWay

/-!
# Allowing a change of the fourth label in one mixed response

The real inner product on a complex space is its real part here.
The estimates from the two certificate matrices and the reduction
from channels are hypotheses. The finite table checks are separate.
-/

namespace Cloning.Routing
noncomputable section
open scoped RealInnerProductSpace

theorem endpointConstant {s : ℝ} (hs : 5197/1000 < s) :
    5/(s-1) < 6/5 := by
  rw [div_lt_iff₀ (by linarith : 0 < s-1)]
  linarith only [hs]

theorem cubicParameters {t : ℝ} (ht : t^3 - 17*t^2 - 4*t + 4 = 0) :
    let s := (4+17*t-t^2)/2
    let g := (s-1-t)/4
    s*t = 2 ∧ g*(s-1) = 4 := by
  dsimp
  constructor
  · linarith only [ht]
  · linarith only [ht, congrArg (fun x : ℝ => x*t) ht]

section Responses
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem conservation (p d : E) (h : ‖p+d‖ = ‖p‖) :
    2 * ⟪d,p⟫ = -‖d‖^2 := by
  have h' := norm_add_sq_real p d
  rw [h] at h'
  linarith only [h', real_inner_comm p d]

/-- A full loss of norm at a word is allowed when the weight of that
word is small enough. -/
theorem polarLoss (u v : E) (h : ‖u‖ = ‖v‖) {loss : ℝ}
    (hop : ‖u‖^2 - ⟪u,v⟫ ≤ loss) : ‖u - v‖^2 ≤ 2*loss := by
  rw [norm_sub_sq_real, ← h]
  linarith only [hop]

theorem young (x y : E) {a : ℝ} (ha : 0 < a) :
    2 * ⟪x,y⟫ ≤ ‖x‖^2 / a + a * ‖y‖^2 := by
  have hh := sq_nonneg ‖x - a • y‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ha.le] at hh
  rw [← sub_le_iff_le_add, le_div_iff₀ ha]
  linarith only [hh]

/-- In the perturbed comparison the negative part of the shift of
the endpoint term is strictly smaller than the conservation credit. -/
theorem perturb (p d u : E) (h : ‖p + d‖ = ‖p‖) {w : ℝ} :
    -2 * ⟪d,u⟫ - w =
      -2 * ⟪d,u - (6/5 : ℝ) • p⟫ + 6/5 * ‖d‖^2 - w := by
  rw [inner_sub_right, real_inner_smul_right]
  linarith only [conservation p d h]

theorem cover (d₁ d₂ y₁ y₂ : E) {q r h x residual : ℝ}
    (hr : 0 < r) (hh : 0 < h)
    (hbudget : ‖d₁‖^2/r + ‖d₂‖^2/h ≤ q*x)
    (hmat : q*x + r*‖y₁‖^2 + h*‖y₂‖^2 ≤ residual) :
    2 * (⟪d₁,y₁⟫ + ⟪d₂,y₂⟫) ≤ residual := by
  linarith only [young d₁ y₁ hr, young d₂ y₂ hh, hbudget, hmat]

/-- The conclusion is strict if the actual displacement is nonzero. -/
theorem signed (d₁ d₂ y₁ y₂ : E) {q r h x residual changed bound : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hb : bound < 6/5)
    (hbudget : ‖d₁‖^2/r + ‖d₂‖^2/h ≤ q*x)
    (hmat : q*x + r*‖y₁‖^2 + h*‖y₂‖^2 ≤ residual)
    (hchange : residual - 2 * (⟪d₁,y₁⟫ + ⟪d₂,y₂⟫) +
       (6/5-bound)*(‖d₁‖^2+‖d₂‖^2) ≤ changed) :
    0 ≤ changed ∧ (changed = 0 → d₁ = 0 ∧ d₂ = 0) := by
  have hc := cover d₁ d₂ y₁ y₂ hr hh hbudget hmat
  have hp : 0 < 6/5-bound := sub_pos.mpr hb
  have hs : 0 ≤ ‖d₁‖^2+‖d₂‖^2 := by positivity
  have hprod := mul_nonneg hp.le hs
  constructor
  · linarith only [hc, hprod, hchange]
  · intro hz
    have hzero : (6/5-bound)*(‖d₁‖^2+‖d₂‖^2) = 0 := by
      linarith only [hc, hprod, hchange, hz]
    have hsum := (mul_eq_zero.mp hzero).resolve_left hp.ne'
    constructor
    · apply norm_eq_zero.mp
      nlinarith only [hsum, sq_nonneg ‖d₂‖]
    · apply norm_eq_zero.mp
      nlinarith only [hsum, sq_nonneg ‖d₁‖]

end Responses

theorem total {c o x : ℝ} (he : c+o ≤ (3/40 : ℝ)^2*x) :
    c/(1/18)+o/(1/18) ≤ (81/800)*x := by
  linarith only [he]

theorem totalFromLoss {c o x loss : ℝ} (he : c+o ≤ 2*loss)
    (hl : loss ≤ (9/3200)*x) :
    c/(1/18)+o/(1/18) ≤ (81/800)*x := by
  apply total
  linarith only [he,hl]

theorem polarThreshold {z : ℝ} (hz : 0 ≤ z) (hp : 1-(9/100 : ℝ)^2 ≤ z^2) :
    1-z ≤ 1/240 := by
  by_contra! hf
  nlinarith only [hp, mul_nonneg hz (show 0 ≤ 239/240-z by linarith only [hf]), hf]

theorem separate {c o x : ℝ} (hc : c ≤ (1/240 : ℝ)^2*x)
    (ho : o ≤ (9/100 : ℝ)^2*x) :
    c/(1/360)+o/(9/125) ≤ (19/160)*x := by
  linarith only [hc,ho]

theorem equalityMass {a b x u v : ℝ}
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 < a) (hb : 0 < b) (h : x+a*u+b*v ≤ 0) :
    x = 0 ∧ u = 0 ∧ v = 0 := by
  have h₁ := mul_nonneg ha.le hu
  have h₂ := mul_nonneg hb.le hv
  have eu : a*u = 0 := by linarith only [h,hx,h₁,h₂]
  have ev : b*v = 0 := by linarith only [h,hx,h₁,h₂]
  exact ⟨by linarith only [h,hx,h₁,h₂],(mul_eq_zero.mp eu).resolve_left ha.ne',
    (mul_eq_zero.mp ev).resolve_left hb.ne'⟩

end
end Cloning.Routing
