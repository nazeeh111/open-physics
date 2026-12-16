import Cloning.Bounds

/-!
# A neighborhood of two reference measurements

Steps of the one-sided orthogonal-record bound. The finite matrices are checked
by the two external integer calculations. This file states the inputs to the
interpolation, the Taylor estimate and the game comparison explicitly.
-/

namespace Cloning.Neighborhood
open scoped RealInnerProductSpace
noncomputable section

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The skew blocks are opposite adjoints. Their actions on the two
weighted rows need not themselves be opposite transposes. -/
theorem transfer (c d v w : E) (K L : E →ₗ[ℝ] E)
    (adj : ∀ x y, ⟪x, K y⟫ = -⟪y, L x⟫)
    (base : ⟪v, K w⟫ = 0) (orth : ⟪v+c, K (w+d)⟫ = 0) :
    ⟪c, K w⟫ - ⟪d, L v⟫ = -⟪c, K d⟫ := by
  simp only [map_add, inner_add_left, inner_add_right] at orth
  linarith only [orth, base, adj v d]

theorem transfer_bound (c d v w : E) (K L : E →ₗ[ℝ] E)
    (adj : ∀ x y, ⟪x, K y⟫ = -⟪y, L x⟫)
    (base : ⟪v, K w⟫ = 0) (orth : ⟪v+c, K (w+d)⟫ = 0)
    (ε : ℝ) (he : 0 ≤ ε) (small : ‖K d‖ ≤ ε * ‖d‖) :
    |⟪c, K w⟫ - ⟪d, L v⟫| ≤ ε * (‖c‖^2 + ‖d‖^2) / 2 := by
  rw [transfer c d v w K L adj base orth, abs_neg]
  have h := abs_real_inner_le_norm c (K d)
  have g := mul_le_mul_of_nonneg_left small (norm_nonneg c)
  linarith only [h, g, mul_nonneg he (sq_nonneg (‖c‖ - ‖d‖))]

/-- Orthogonality of a pair of rows pays for the linear term. -/
theorem linearTerm (c d v w : E) (κ : ℝ)
    (h : ⟪v+c,w+d⟫ = 0) (h₀ : ⟪v,w⟫ = 0) :
    -2*κ*(⟪c,w⟫ + ⟪v,d⟫) = 2*κ*⟪c,d⟫ := by
  simp only [inner_add_left, inner_add_right] at h
  linear_combination -2 * κ * h + 2 * κ * h₀

/-- The quadratic expansion keeps the first skew factor on the gradient.
The two remainder bounds are supplied by the exponential estimates. -/
theorem expansion (H : E →ₗ[ℝ] E) (v c k g r : E) (a : ℝ)
    (self : ∀ x y, ⟪H x,y⟫ = ⟪x,H y⟫)
    (hv : ⟪v,H v⟫ = 0) (hk : ⟪H v,k⟫ = 0)
    (h₁ : -10*a ≤ ⟪k+c+r,H (k+c+r)⟫ - ⟪k+c,H (k+c)⟫)
    (h₂ : -10*a ≤ 2*⟪H v,r⟫ + ⟪g,k⟫ + 2*⟪g,c⟫) :
    ⟪k+c,H (k+c)⟫ - ⟪g,k⟫ - 2*⟪g,c⟫ + 2*⟪H v,c⟫ - 20*a ≤
      ⟪v+(k+c+r),H (v+(k+c+r))⟫ := by
  set w := k+c+r
  have he : ⟪v+w,H (v+w)⟫ = ⟪v,H v⟫ + 2*⟪H v,w⟫ + ⟪w,H w⟫ := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right,
        ← self v w, show ⟪w,H v⟫ = ⟪H v,w⟫ from real_inner_comm _ _]
    ring
  have hcross : ⟪H v,w⟫ = ⟪H v,k⟫ + ⟪H v,c⟫ + ⟪H v,r⟫ := by
    rw [show w = k+c+r from rfl, inner_add_right, inner_add_right]
  linarith only [he, hv, hk, h₁, h₂, hcross]

theorem weak (x y : E) :
    ‖x‖^2/2 - ‖y‖^2 ≤ ‖x-y‖^2 := by
  have h := sq_nonneg ‖x - (2:ℝ) • y‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2)] at h
  rw [norm_sub_sq_real]
  linarith only [h]

end Inner

/-- One step of symmetric elimination, clearing a positive pivot. -/
theorem pivot (a b x y : ℝ) (ha : 0 < a) (h : b^2 ≤ a*y) :
    0 ≤ a*x^2 + 2*b*x + y := by
  apply nonneg_of_mul_nonneg_right _ ha
  nlinarith only [h, sq_nonneg (a*x+b)]

/-- Interpolation on a closed interval in the Bernstein basis. -/
theorem bernstein (u b₀ b₁ b₂ b₃ b₄ : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1)
    (h₀ : 0 ≤ b₀) (h₁ : 0 ≤ b₁) (h₂ : 0 ≤ b₂) (h₃ : 0 ≤ b₃)
    (h₄ : 0 ≤ b₄) :
    0 ≤ b₀*(1-u)^4 + 4*b₁*(1-u)^3*u + 6*b₂*(1-u)^2*u^2 +
        4*b₃*(1-u)*u^3 + b₄*u^4 := by
  have h := sub_nonneg.mpr hv
  positivity

theorem interpolate (b₀ b₁ b₂ b₃ b₄ : ℝ) :
    let m := 4*b₁+6*b₂+4*b₃
    let x := 32*b₁+24*b₂+8*b₃-4*m
    let y := 8*b₁+24*b₂+32*b₃-4*m
    (2*x+y)/24 = b₁ ∧ (x+2*y)/24 = b₃ ∧ (m-4*(b₁+b₃))/6 = b₂ ∧
      b₀+4*b₁+6*b₂+4*b₃+b₄ = b₀+m+b₄ := by
  dsimp only
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- All numerical coefficient bounds for the three orthogonal pieces. -/
theorem interval (t : ℝ) (lo : 3/8 ≤ t) (hi : t ≤ 39/100) :
    let l := (2-t-t^2)/4
    let k := t*(1-t)/2
    1/20 ≤ 1-3*l/2-t ∧ 1/10 ≤ 1-l-t-k ∧
      1/20 ≤ t^2/2 ∧ 1/20 ≤ l-t^2 := by
  have q₀ : 9/64 ≤ t^2 := by
    nlinarith only [lo, mul_nonneg (sub_nonneg.mpr lo)
      (show 0 ≤ t+3/8 by linarith)]
  have q₁ : t^2 ≤ (39/100)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi)
      (show 0 ≤ 39/100+t by linarith)]
  dsimp only
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Collect the three support sectors, inactive labels and perturbation costs. -/
theorem stability (A B D F G J Z R S d : ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) (hf : 0 ≤ F)
    (active : A/1000 ≤ G+J)
    (price : J ≤ 4*(16/10^6)*S)
    (other : B/10 + D/20 + F/20 ≤ R)
    (total : A+B+D+F = S)
    (comparison : G+R - (20+8)*(16/10^6)*S ≤ Z)
    (near : d ≤ 2*S) : d/8000 ≤ Z := by
  linarith only [ha, hb, hd, hf, active, price, other, total, comparison, near]

theorem contact (t : ℝ) :
    4+2*t^2-2*t*(1+2*t)-(2-t-t^2)/4*8 = 0 := by ring

/-- The loss on the closest column, before minimizing over endpoints. -/
theorem columnLoss (e n N d a : ℝ) (he : 0 ≤ e) (hn : 0 < n)
    (h : e*a ≤ d) (decomp : N = d+n*a) :
    e*N/(n+e) ≤ d := by
  apply (div_le_iff₀ (by positivity : 0 < n+e)).mpr
  rw [decomp]
  nlinarith only [mul_le_mul_of_nonneg_left h hn.le]

/-- From a lower bound on the mixed slack to a normalized full Gram gap. -/
theorem gramLoss (s N v m L g p : ℝ) (hs : 5 ≤ s) (hu : s ≤ 6)
    (hm : 0 ≤ m) (hv : v ≤ 2*m + 3*N) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hc : s*g*N/8000 ≤ L) (hp : L + (s-1)*m ≤ p) :
    s*g*v/24000 ≤ p := by
  have h := mul_le_mul_of_nonneg_left hv
    (mul_nonneg (show 0 ≤ s by linarith) hg)
  have b : s*g ≤ 6 :=
    (mul_le_mul_of_nonneg_left hg' (by linarith : 0 ≤ s)).trans (by linarith)
  linarith only [h, hc, hp, mul_le_mul_of_nonneg_right b hm,
    mul_le_mul_of_nonneg_right hs hm, hm]

theorem recovered (e k l z : ℝ) (he : 0 ≤ e) (hk : k ≤ 1/8)
    (hl : l ≤ 3/8) (hz : z ≤ 1/30) :
    (2+k)*e + l/2*(4*e+4*e) + z*(16*e) ≤ 5*e := by
  linarith only [he, mul_le_mul_of_nonneg_right hk he,
    mul_le_mul_of_nonneg_right hl he, mul_le_mul_of_nonneg_right hz he]

end
end Cloning.Neighborhood
