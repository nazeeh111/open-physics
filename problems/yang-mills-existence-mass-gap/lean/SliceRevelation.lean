import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar and finite implications from
"Information from partial observations of a Wilson slab".
No reconstruction, conditional disintegration, heat interpolation
or infinite-system estimate is assumed as a new axiom.
-/

namespace SliceRevelation

/-- A mask represented in the order of its trials. -/
def maskMean (p : ℝ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => (1-p) * maskMean p n (fun xs => f (false :: xs)) +
                      p * maskMean p n (fun xs => f (true :: xs))

/-- Sum of the expected increments in each bit. -/
def maskGain (p : ℝ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, _ => 0
  | n+1, f => maskMean p n (fun xs => f (true :: xs)) -
              maskMean p n (fun xs => f (false :: xs)) +
              (1-p) * maskGain p n (fun xs => f (false :: xs)) +
                  p * maskGain p n (fun xs => f (true :: xs))

/-- First-order arithmetic on the polynomial in the common probability. -/
def dual (p : ℝ) : ℕ → (List Bool → ℝ) → ℝ × ℝ
  | 0, f => (f [],0)
  | n+1, f =>
    let a := dual p n (fun xs => f (false :: xs))
    let b := dual p n (fun xs => f (true :: xs))
    ((1-p) * a.1 + p * b.1, -a.1 + (1-p) * a.2 + b.1 + p * b.2)

/-- The dual derivative is the aggregate one-bit gain. -/
theorem bernoulli_identity (p : ℝ) (n : ℕ) (f : List Bool → ℝ) :
    dual p n f = (maskMean p n f, maskGain p n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [dual, maskMean, maskGain, ih]
    congr 1
    ring

/-- Coordinate comparisons give the same comparison after averaging. -/
theorem mean_mono (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (n : ℕ)
    (f g : List Bool → ℝ) (h : ∀ xs, f xs ≤ g xs) :
    maskMean p n f ≤ maskMean p n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    rw [maskMean, maskMean]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih _ _ (fun xs => h (false :: xs))) (sub_nonneg.mpr hq))
      (mul_le_mul_of_nonneg_left (ih _ _ (fun xs => h (true :: xs))) hp)

/-- An increasing set function has nonnegative aggregate gain. -/
theorem gain_nonnegative (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (n : ℕ) (f : List Bool → ℝ)
    (h : ∀ (a b : List Bool), f (a ++ false :: b) ≤ f (a ++ true :: b)) :
    0 ≤ maskGain p n f := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    rw [maskGain]
    have first : maskMean p n (fun xs => f (false :: xs)) ≤
        maskMean p n (fun xs => f (true :: xs)) :=
      mean_mono p hp hq n _ _ (fun xs => h [] xs)
    have h₀ := ih (fun xs => f (false :: xs)) (fun a b => h (false :: a) b)
    have h₁ := ih (fun xs => f (true :: xs)) (fun a b => h (true :: a) b)
    exact add_nonneg (add_nonneg (sub_nonneg.mpr first)
      (mul_nonneg (sub_nonneg.mpr hq) h₀)) (mul_nonneg hp h₁)

/-- The elementary Fisher to spectral contraction step. -/
theorem one_link_contraction (F x : ℝ) (hF : 0 ≤ F)
    (h : x ≤ F*(1-x)) : x ≤ F/(1+F) ∧ F/(1+F)<1 := by
  have hp : 0 < 1+F := by positivity
  constructor
  · apply (le_div_iff₀ hp).mpr
    linarith only [h]
  · apply (div_lt_iff₀ hp).mpr
    linarith

/-- Products of contractions along the selected edges. -/
theorem chain (x : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ n, x (n+1) ≤ q*x n) (n : ℕ) : x n ≤ q^n*x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply (h n).trans
    calc q*x n ≤ q*(q^n*x 0) := mul_le_mul_of_nonneg_left ih hq
         _ = q^(n+1)*x 0 := by ring

/-- Exact erasure probability of a prescribed possible prefix after union bound. -/
theorem erasure_prefix (L : ℕ) :
    (18 : ℝ)^L*(1 - (1-1/36 : ℝ))^(L+1) = (1/2 : ℝ)^L/36 := by
  rw [pow_succ, ← mul_assoc, ← mul_pow]
  norm_num
  ring

/-- A common reference suffices for bounding the difference of two means. -/
theorem comparison_with_reference (x y z : ℝ) :
    (x-y)^2 ≤ 2*((x-z)^2+(y-z)^2) := by
  nlinarith [sq_nonneg (x+y-2*z)]

/-- The positive conditional-information lower estimate after partial revelation. -/
theorem partial_trace (F G A I R low high : ℝ)
    (ht : F ≤ I) (h1 : I ≤ A+R) (h2 : A ≤ G+low) (h3 : R ≤ high) :
    F-low-high ≤ G := by
  linarith

/-- One simultaneous quarter-time comparison before taking limits. -/
theorem quarter_time (N M Q L : ℝ) (h : M = N/2-L-1)
    (hQ : Q ≤ N/4) (hL : L+1 ≤ N/4) : Q ≤ M := by
  linarith

/-- Doubling preserves a strict rate criterion after accounting for the
quarter-time comparison. -/
theorem cubic_scaling (t F G K : ℝ) (ht : 0 ≤ t)
    (h : G ≤ 2*F) (hF : (t/4)^3*F ≤ K) : t^3*G ≤ 128*K := by
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ t^3 by positivity), hF]

#print axioms bernoulli_identity
#print axioms mean_mono
#print axioms gain_nonnegative
#print axioms one_link_contraction
#print axioms chain
#print axioms erasure_prefix
#print axioms comparison_with_reference
#print axioms partial_trace
#print axioms quarter_time
#print axioms cubic_scaling

end SliceRevelation
