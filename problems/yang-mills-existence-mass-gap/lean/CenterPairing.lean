import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite scalar estimates used for center disk comparisons.
The joint mark estimates and spectral calculus remain analytic. -/
namespace CenterPairing

/-- The initial-slice minority estimate after averaging H+1 layers. -/
theorem layer_average {H c n u : ℝ} (hh : 0 ≤ H) (hn : 0 ≤ n) (hc : 0 ≤ c)
    (h : (H+1)*(u-n) ≤ c*H*n) : u ≤ (1+c)*n := by
  apply le_of_mul_le_mul_left _ (show 0 < H+1 by linarith)
  linarith [mul_nonneg hc hn]

/-- Two independent mark assignments can be pooled at one common type. -/
theorem pooled_assignment {a b N : ℝ} (h : N ≤ a+b) :
    N/2 ≤ a ∨ N/2 ≤ b := by
  rcases le_or_gt (N/2) a with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (by linarith)

/-- Cost of the connected-component moment after Chernoff. -/
theorem contour_moment {z t m : ℝ} (h : z ≤ t*m/2) :
    z-t*m ≤ -(t*m)/2 := by
  linarith

/-- A count of time-step changes from a bounded mean difference. -/
theorem temporal_fraction {δ b x : ℝ} (h : b ≤ δ+2*x) (hd : 2*δ ≤ b) :
    b/4 ≤ x := by linarith

/-- Passing from the inner to the intermediate label test. -/
theorem rest_mean {r m x : ℝ} (hm : m ≤ r) (hx : x ≤ m+r/8) :
    x ≤ 9*r/8 := by linarith

/-- Every permitted local change preserves the enlarged disk. -/
theorem after_change {r y w : ℝ} (hr : 0 ≤ r)
    (h : y ≤ 9*r/8) (hy : w ≤ y+r/8) : w ≤ 2*r := by linarith

/-- Trial norm comparison for paired transfer eigenvalues. -/
theorem two_sides {t s ε : ℝ} (h1 : t-ε ≤ s) (h2 : s-ε ≤ t) :
    -ε ≤ t-s ∧ t-s ≤ ε := by constructor <;> linarith

/-- A positive Rayleigh lower bound survives the exponentially small error. -/
theorem rayleigh {x a ε : ℝ} (ha : 0 < a)
    (he : 2*ε ≤ a) (hx : a-ε ≤ x) : 0 < x := by linarith

/-- Scalar model of a Sylvester estimate at separated transfer values. -/
theorem separated {a b x y δ : ℝ} (hx : 0 ≤ x)
    (h : δ ≤ a-b) (hy : a*x-x*b ≤ y) : δ*x ≤ y := by
  linarith [mul_le_mul_of_nonneg_right h hx]

/-- Transfer spectral separation after a multiplicative energy shift. -/
theorem band_separation {a b r : ℝ} (h : b ≤ a*r) :
    a*(1-r) ≤ a-b := by linarith

/-- Squaring a projected vector estimate with unit norm inputs. -/
theorem squared_interval {a b ε : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a ≤ b+ε) (he : 0 ≤ ε) (hs : 0 ≤ a+b) :
    a^2 ≤ b^2 + 2*ε := by
  have h1 := mul_le_mul_of_nonneg_right (show a-b ≤ ε by linarith) hs
  have h2 := mul_le_mul_of_nonneg_left (show a+b ≤ 2 by linarith) he
  linarith

/-- The label variance has the positive sign after centering. -/
theorem variance_sign (b m s : ℝ) :
    s-b^2=(s-2*b*m+b^2)+2*b*(m-b) := by ring

/-- Orthogonality of the centered part makes the projected cross small. -/
theorem centered_cross {x y r : ℝ} (h : x+y=0) (hy : -r ≤ y ∧ y ≤ r) :
    -r ≤ x ∧ x ≤ r := by
  rcases hy with ⟨h1,h2⟩
  constructor <;> linarith

/-- An angular overlap controlled by the real part of the disk mean. -/
theorem column_chord {x y : ℝ} (h : x^2+y^2 ≤ 1) :
    (x-1)^2+y^2 ≤ 2*(1-x) := by linarith

/-- The complementary spectral mass of a label indicator. -/
theorem label_residual {p q ε : ℝ} (h : 1-p*q ≤ ε) :
    1-ε ≤ p*q := by linarith

/-- A single energy interval widening separates positive energies from zero. -/
theorem positive_interval {a δ : ℝ} (h : 2*δ ≤ a) :
    δ ≤ a-δ := by linarith

/-- Equalities for positive mass at a common open interval. -/
theorem mass_equivalence {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 2*a=x+y) : a=0 ↔ x=0 ∧ y=0 := by
  constructor
  · intro q
    constructor <;> linarith
  · rintro ⟨q,r⟩
    linarith

/-- The unit conventions in the two sampled transfers. -/
theorem wilson_clock (b r s : ℝ) :
    b*r*(r^2*s) = (b*r^3)*s := by ring

#print axioms layer_average
#print axioms pooled_assignment
#print axioms contour_moment
#print axioms temporal_fraction
#print axioms rest_mean
#print axioms after_change
#print axioms two_sides
#print axioms rayleigh
#print axioms separated
#print axioms band_separation
#print axioms squared_interval
#print axioms variance_sign
#print axioms centered_cross
#print axioms column_chord
#print axioms label_residual
#print axioms positive_interval
#print axioms mass_equivalence
#print axioms wilson_clock

end CenterPairing
