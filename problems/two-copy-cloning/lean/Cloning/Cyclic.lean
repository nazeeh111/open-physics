import Cloning.Matching

/-!
# Three rows and weighted two-copy cloning

These comparisons are independent of the sizes of the private spaces.
The row identities, the integer Gram certificate and its application
to inverse gates are given in the paper.
-/
namespace Cloning.Cyclic
noncomputable section
open scoped RealInnerProductSpace

section Inner
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem dispersion (a b c d : E) :
    ‖a-b‖^2 + ‖a-c‖^2 + ‖a-d‖^2 + ‖b-c‖^2 + ‖b-d‖^2 + ‖c-d‖^2 =
    2 * (‖a-d‖^2 + ‖b-c‖^2) + ‖a+d-b-c‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right]
  rw [real_inner_comm d a, real_inner_comm d b, real_inner_comm d c,
    real_inner_comm c a, real_inner_comm c b, real_inner_comm b a]
  ring

/-- A positive update in known null directions leaves the bound on their
orthogonal complement unchanged. -/
theorem kernelDebit (D : E →ₗ[ℝ] E) (V : E →ₗ[ℝ] F) (a δ : ℝ)
    (sym : ∀ v w, ⟪v, D w⟫ = ⟪D v, w⟫)
    (bound : ∀ v, δ * ‖v‖^2 ≤ ⟪v, D v⟫ + a * ‖V v‖^2)
    (z y : E) (hz : D z = 0) (hy : V y = 0) :
    δ * ‖y‖^2 ≤ ⟪z+y, D (z+y)⟫ := by
  rw [map_add, hz, zero_add, inner_add_left, sym z y, hz, inner_zero_left, zero_add]
  simpa [hy] using bound y

end Inner

theorem bernstein {z a b c m : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1)
    (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) :
    m ≤ a*(1-z)^2 + 2*b*z*(1-z) + c*z^2 := by
  have ht : 0 ≤ 2*z*(1-z) := by
    have : 0 ≤ 1-z := by linarith
    positivity
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (1-z)),
    mul_le_mul_of_nonneg_right hb ht, mul_le_mul_of_nonneg_right hc (sq_nonneg z)]

theorem bernsteinMiddle (a b c : ℝ) :
    let f := fun z : ℝ => a*(1-z)^2 + 2*b*z*(1-z) + c*z^2
    4*b = f 0 + 4*f 1 - f 2 := by
  dsimp
  ring

theorem deficitEstimate {z w h Δ : ℝ}
    (hw : 0 ≤ w) (first : Δ ≤ (z+h)^2 - (max (w-h) 0)^2) :
    Δ ≤ z^2-w^2 + 2*(z+w)*h + h^2 := by
  rcases le_total 0 (w-h) with hle | hle
  · rw [max_eq_left hle] at first
    linarith only [first, sq_nonneg h]
  · rw [max_eq_right hle] at first
    linarith only [first, mul_nonpos_of_nonneg_of_nonpos hw hle, sq_nonneg w]

theorem crossDebit {a k θ : ℝ} (ha : 0 < a) (hk : a*k = 2*θ^2)
    (h z w : ℝ) :
    -(k*(z^2+w^2)) ≤ a*h^2 - 2*θ*(z+w)*h := by
  apply le_of_mul_le_mul_left _ ha
  have hz : a*k*(z^2+w^2) = 2*θ^2*(z^2+w^2) := by rw [hk]
  linarith only [hz, sq_nonneg (a*h-θ*(z+w)), sq_nonneg (θ*(z-w))]

theorem smallParameters {t s γ k : ℝ} (ht : 0 < t) (hu : t ≤ 1/5)
    (hs : s*t = 2) (hg : 4*γ = s-1-t) (hk : k*(2-t) = 4*t*(1-t)) :
    10 ≤ s ∧ 0 < 2*γ-(1-t) ∧
    (2*γ-(1-t))*k = 2*(1-t)^2 ∧ k ≤ 2*t := by
  have hs' : 10 ≤ s := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [hu, hs]
  have hp : 0 < 2-t := by linarith
  refine ⟨hs', by linarith, ?_, ?_⟩
  · have h : (2*γ-(1-t))*(2*t) = (1-t)*(2-t) := by
      linear_combination t * hg + hs
    apply mul_right_cancel₀ (show 2*t ≠ 0 by positivity)
    linear_combination k * h + (1-t) * hk
  · apply le_of_mul_le_mul_right _ hp
    linarith only [hk, sq_nonneg t]

theorem smallDiagonal {t s k : ℝ} (ht : 0 < t) (hu : t ≤ 1/5)
    (hs : 10 ≤ s) (hk : k ≤ 2*t) (u v r : ℝ) :
    0 ≤ (2+2*t-2*k)*u^2 - 8*u*v + (s+2+(1-t)-k)*v^2 +
      (s*(1-t)^2-(1-t)-k)*r^2 := by
  have h₁ : 8/5 ≤ 2+2*t-2*k := by linarith
  have h₂ : 12 ≤ s+2+(1-t)-k := by linarith
  have m : 16/25 ≤ (1-t)^2 := by nlinarith only [hu, sq_nonneg (1/5-t)]
  have h₃ : 5 ≤ s*(1-t)^2-(1-t)-k := by
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (1-t)), m, hu, hk]
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg u),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg v),
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg r), sq_nonneg (2*u-5*v),
    sq_nonneg v, sq_nonneg r]

/-- Scalar conclusion from the three row-norm estimates in the small-parameter proof. -/
theorem smallComparison {t s γ k u v r h z w Δ A B D : ℝ}
    (ht : 0 < t) (hu : t ≤ 1/5) (hs : s*t = 2) (hg : 4*γ = s-1-t)
    (hk : k*(2-t) = 4*t*(1-t)) (hz : z^2 = u^2+r^2) (hw : w^2 = u^2+v^2)
    (hΔ : Δ ≤ z^2-w^2 + 2*(z+w)*h + h^2)
    (hA : (u-v)^2 ≤ A) (hB : (v-t*u)^2 + (1-t)^2*r^2 ≤ B)
    (hD : 2*γ*h^2 + 2*A - (1-t)*Δ + s*B ≤ D) : 0 ≤ D := by
  obtain ⟨hs', ha, he, hk'⟩ := smallParameters ht hu hs hg hk
  have h₁ := crossDebit ha he h z w
  have h₂ := smallDiagonal ht hu hs' hk' u v r
  have h₃ := mul_le_mul_of_nonneg_left hΔ (show 0 ≤ 1-t by linarith)
  have h₄ := mul_le_mul_of_nonneg_left hB (show 0 ≤ s by linarith)
  have h₅ : s*t*(t*u^2-2*u*v) = 2*(t*u^2-2*u*v) := by rw [hs]
  have h₆ : ((1-t)+k)*z^2 = ((1-t)+k)*(u^2+r^2) := by rw [hz]
  have h₇ : ((1-t)-k)*w^2 = ((1-t)-k)*(u^2+v^2) := by rw [hw]
  linarith only [hD, hA, h₁, h₂, h₃, h₄, h₅, h₆, h₇]

theorem weightedValue {p q s e : ℝ} (hp : 2*p*(8+s+e) = 4+s) (hq : q = 1/2-p) :
    (4+s)*q/4 = (4+e)*p/4 := by
  rw [hq]
  linarith only [hp]

theorem uniformCubic {t s : ℝ} (hs : s*t = 2) (he : (s-1)*(s-1-t) = 16) :
    (s+4)^3 - 14*(s+4)^2 + 47*(s+4) - 26 = 0 := by
  linear_combination s * he + (s-1) * hs

theorem weightedStrategy {t s γ : ℝ} (hs : s*t = 2) (hg : 4*γ = s-1-t) :
    2*(2+4*t) - s*(4+2*t^2) + γ/4*(32+32) = 0 := by
  linear_combination 4 * hg - (2*t) * hs

/-- Completing the two endpoint squares, in one real coordinate. -/
theorem endpointSquares {e : ℝ} (he : 1 < e) (u v a b : ℝ) :
    2*u*a + 2*v*b - e*(u^2+v^2) + 2*u*v ≤
    (a^2+b^2)/(e-1) - (a-b)^2/(e^2-1) := by
  have hp : 0 < e^2-1 := by nlinarith
  have hf : 0 < e-1 := by linarith
  have h₁ := mul_nonneg (show 0 ≤ e+1 by linarith)
    (sq_nonneg ((e-1)*(u+v)-a-b))
  have h₂ := mul_nonneg hf.le (sq_nonneg ((e+1)*(u-v)-a+b))
  have hfrac : (a^2+b^2)/(e-1) = (a^2+b^2)*(e+1)/(e^2-1) := by
    apply (div_eq_div_iff hf.ne' hp.ne').2
    ring
  rw [hfrac, ← sub_div, le_div_iff₀ hp]
  linarith only [h₁, h₂]

theorem distanceConstant {t h E : ℝ} (ht : 0 < t) (hu : t ≤ 39/100)
    (hD : 6/40000*h^2 ≤ -4*t*E) : E ≤ -(h^2)/10400 := by
  apply le_of_mul_le_mul_left _ ht
  linarith only [hD, mul_le_mul_of_nonneg_right hu (sq_nonneg h)]

theorem readoutErrors {h r b E D : ℝ} (hb : 0 ≤ b) (hu : b ≤ 13/5)
    (hr : r^2 ≤ 2*D)
    (hE : E ≤ -(h^2)/10400 + 24*b*h*r + 21*b*r^2) :
    E ≤ 21000000 * D := by
  have hb' : b^2 ≤ (13/5 : ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hu hb, hu]
  have h₁ := mul_le_mul_of_nonneg_right hb' (sq_nonneg r)
  have h₂ := mul_le_mul_of_nonneg_right hu (sq_nonneg r)
  linarith only [h₁, h₂, hE, hr, sq_nonneg (h-124800*b*r), sq_nonneg r]

end
end Cloning.Cyclic
