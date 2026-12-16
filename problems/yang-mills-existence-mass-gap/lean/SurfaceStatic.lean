import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Scalar rigidity and finite-dimensional calculations in the surface-law argument.
The assumptions on the crossing modulus, transfer measures and positivity
are separate analytic and probabilistic questions.
-/

namespace SurfaceStatic

/-- Two centered diagonal differences minus the two transverse differences. -/
theorem crossing_stencil (a b c d e f g : ℝ) :
    2 * (e + f - 2 * g) =
      (a + d - 2 * g) + (b + c - 2 * g) -
      (a + b - 2 * e) - (c + d - 2 * f) := by ring

/-- Evenness converts the stencil bound to a quadratic crossing bound. -/
theorem crossing_bound (a b c d e g L : ℝ)
    (h₁ : |a + d - 2*g| ≤ L) (h₂ : |b + c - 2*g| ≤ L)
    (h₃ : |a + b - 2*e| ≤ L) (h₄ : |c + d - 2*e| ≤ L) :
    |e - g| ≤ L := by
  rw [abs_le] at *
  constructor <;> linarith

/-- The two signed diagonal moves preserve the desired displacement. -/
theorem even_moves (t x m : ℤ) :
    (t + m + m, x + m - m) = (t + 2 * m,x) := by
  simp only [Prod.mk.injEq]
  constructor <;> ring

/-- The two cuts give shifted rectangle coordinates. The margin is positive. -/
theorem separated_quarters (P h r ε : ℝ) (hgap : r + 2*h + 4*ε < P/4)
    (he : 0 < ε) : 0 < P/4 - (r+h) - (h+2*ε) := by linarith

/-- A homogeneous odd two-point bound cannot persist on arbitrary finite lists. -/
theorem odd_vanishing (c : ℝ)
    (h : ∀ n : ℕ, (0 : ℝ) ≤ n - c * n * (n-1 : ℝ)) : c ≤ 0 := by
  by_contra! hc
  obtain ⟨n,hn⟩ := exists_nat_gt (1/c + 1)
  have hn' : 0 < (n : ℝ) := by
    have : 0 < 1/c := by positivity
    linarith
  have hlt : 1/c < (n:ℝ)-1 := by linarith
  rw [div_lt_iff₀ hc] at hlt
  have hbad := mul_lt_mul_of_pos_left hlt hn'
  nlinarith [h n]

/-- Uniform continuity close to the axis and quadratic control off it imply
a zero upper bound on the right secant drop. Constants of the spatial
averaging are included in C and ω. -/
theorem small_drop (f ω : ℝ → ℝ) (P C : ℝ) (hp : 0 < P) (hc : 0 ≤ C)
    (hcont : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → ω t ≤ ε)
    (hcross : ∀ K t : ℝ, 64 ≤ K → 0 < t → 2*K*t < P →
        f 0 - f t ≤ t * (K * ω t + C/K)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → f 0 - f t ≤ ε*t := by
  intro ε he
  let K := 64 + 2*C/ε
  have hK : 64 ≤ K := by
    dsimp [K]
    have hh : 0 ≤ 2*C/ε := by positivity
    linarith
  have hk : 0 < K := by linarith
  have hc' : C/K ≤ ε/2 := by
    rw [div_le_iff₀ hk]
    have eq : (ε/2) * K = 32*ε+C := by
      dsimp [K]
      field_simp
      ring
    linarith
  obtain ⟨δ,hd,hw⟩ := hcont (ε/2/K) (by positivity)
  refine ⟨min δ (P/(2*K)),lt_min hd (by positivity),?_⟩
  intro t ht htd
  rcases lt_min_iff.mp htd with ⟨htd',htp⟩
  rw [lt_div_iff₀ (by positivity : 0 < 2*K)] at htp
  have hcros := hcross K t hK ht (by linarith)
  have hl := hw t ht htd'
  rw [le_div_iff₀ hk] at hl
  have hsum : K * ω t + C/K ≤ ε := by linarith
  linarith [mul_le_mul_of_nonneg_left hsum ht.le]

/-- On a compact interval, the endpoint chord inequalities of a convex
function with equal endpoint values and zero initial slope force constancy. -/
theorem flat_circle (f : ℝ → ℝ) (P : ℝ) (hp : 0 < P)
    (hsym : f P = f 0)
    (hchord : ∀ x t : ℝ, 0 < t → t ≤ x → x ≤ P →
      t * (f 0 - f x) ≤ x * (f 0 - f t))
    (hdrop : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → f 0 - f t ≤ ε*t)
    (x : ℝ) (hx : 0 ≤ x) (hxp : x ≤ P) : f x = f 0 := by
  rcases hx.eq_or_lt with h0 | hx'
  · rw [← h0]
  have hmax := hchord P x hx' hxp le_rfl
  rw [hsym,sub_self,mul_zero] at hmax
  refine le_antisymm (by nlinarith) ?_
  by_contra! hlt
  let ε := (f 0 - f x)/(2*x)
  have he : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  obtain ⟨δ,hd,hsmall⟩ := hdrop ε he
  let t := min x (δ/2)
  have ht : 0 < t := lt_min hx' (half_pos hd)
  have htd : t < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hh := mul_le_mul_of_nonneg_left (hsmall t ht htd) hx
  have eq : x * (ε*t) = t*(f 0 - f x)/2 := by
    dsimp [ε]
    field_simp
    ring
  rw [eq] at hh
  have hpos := mul_pos ht (sub_pos.mpr hlt)
  linarith [hchord x t ht (min_le_left _ _) hxp]

/-- The splitting estimate and endpoint convexity imply rigidity on the
whole circle, without any quantitative modulus of continuity. -/
theorem averaged_rigidity (f ω : ℝ → ℝ) (P C : ℝ) (hp : 0 < P) (hc : 0 ≤ C)
    (hcont : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → ω t ≤ ε)
    (hcross : ∀ K t : ℝ, 64 ≤ K → 0 < t → 2*K*t < P →
        f 0 - f t ≤ t * (K * ω t + C/K))
    (hsym : f P = f 0)
    (hchord : ∀ x t : ℝ, 0 < t → t ≤ x → x ≤ P →
      t * (f 0 - f x) ≤ x * (f 0 - f t))
    (x : ℝ) (hx : 0 ≤ x) (hxp : x ≤ P) : f x = f 0 :=
  flat_circle f P hp hsym hchord (small_drop f ω P C hp hc hcont hcross) x hx hxp

/-- Strict contribution of a nonzero matrix entry between distinct energies.
The variables u and v are the heat multipliers at half the period. -/
theorem strict_contribution (u v a : ℝ)
    (huv : u ≠ v) (ha : a ≠ 0) :
    0 < u^2*a^2 + v^2*a^2 - 2*u*v*a^2 := by
  have h : 0 < (u-v)^2*a^2 :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr huv)) (sq_pos_of_ne_zero ha)
  nlinarith

/-- A zero sum of squares with strictly positive weights has no nonzero entry. -/
theorem weighted_zero {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i)
    (hs : ∑ i ∈ s, w i * a i ^ 2 = 0)
    (i : ι) (hi : i ∈ s) : a i = 0 := by
  have hle : w i * a i ^ 2 ≤ ∑ j ∈ s, w j * a j ^ 2 :=
    Finset.single_le_sum (f := fun j => w j * a j ^ 2)
      (fun j hj => mul_nonneg (hw j hj).le (sq_nonneg _)) hi
  rw [hs] at hle
  by_contra hne
  exact (not_lt_of_ge hle) (mul_pos (hw i hi) (sq_pos_of_ne_zero hne))

/-- For the Jordan parts of a signed entry, normalizing the positive part
has variation error one minus the signed mass. -/
theorem normalize_positive (p n : ℝ) (hn : 0 ≤ n) (h : p+n ≤ 1) :
    |1-p|+n = 1-(p-n) := by
  rw [abs_of_nonneg (by linarith : 0 ≤ 1-p)]
  ring

/-- Shared product reference exponent from two adjacent transfer entries. -/
theorem reference (a b c g h x y : ℝ)
    (hg : a ≤ g) (hh : a ≤ h) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : b + c = a * (x+y)) : b + c ≤ g*x+h*y := by
  nlinarith [mul_le_mul_of_nonneg_right hg hx,mul_le_mul_of_nonneg_right hh hy]

end SurfaceStatic

#print axioms SurfaceStatic.crossing_stencil
#print axioms SurfaceStatic.crossing_bound
#print axioms SurfaceStatic.even_moves
#print axioms SurfaceStatic.separated_quarters
#print axioms SurfaceStatic.odd_vanishing
#print axioms SurfaceStatic.small_drop
#print axioms SurfaceStatic.flat_circle
#print axioms SurfaceStatic.averaged_rigidity
#print axioms SurfaceStatic.strict_contribution
#print axioms SurfaceStatic.weighted_zero
#print axioms SurfaceStatic.normalize_positive
#print axioms SurfaceStatic.reference
