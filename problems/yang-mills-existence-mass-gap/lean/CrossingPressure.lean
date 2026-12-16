import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Checks for "Temporal arcs and transverse information on Wilson tori".
The finite sums below use counting measure, with any reference weights
included in the probabilities. No limiting or spectral assumptions are
introduced as axioms.
-/

namespace CrossingPressure

variable {ι : Type*} [Fintype ι]

/-- Exact order-two likelihood ratio on a half arc. The index can be the
pair of endpoint states. The unobserved kernels are k for the shorter
circumference and l for the longer one. -/
theorem halfArc (k l : ι → ℝ) (M T : ℝ)
    (hk : ∀ i, 0 < k i) (ht : 0 < T) :
    (∑ i, (k i * l i / T)^2 / (k i ^ 2 / M)) =
      M / T^2 * ∑ i, l i ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi := hk i
  field_simp
  ring

/-- Cancellation of the two ground terms after separate interpolation.
All logarithms in this scalar statement are divided by the same volume. -/
theorem rectangle (x q g f φP φM φb u v h : ℝ)
    (hs : h = f - (φb - x*φP) + (1-q)*g)
    (hg : (1-q)*g ≤ (1-x)*(φM-q*φP) - (x-q)*φP)
    (hf : f - x*(φM-q*φP) = u-x*v) :
    h ≤ φM-φb+u-x*v := by
  linarith only [hs, hg, hf]

/-- The change of circumference amplifies the initial divergence only
by a fixed factor. The hypothesis tc is the bound from the common
conditioning variable. -/
theorem extensionCost (j d δ t a c L L' k : ℝ)
    (hj : 1 ≤ j) (tc : t ≤ (2*j-1)*(L+3*δ+2*d))
    (ha : L-d ≤ a) (hl : L' ≤ L)
    (hk : k ≤ t + j*(c-a-L) + L' + j*(d-c)) :
    k ≤ 2*j*d + (2*j-1)*(3*δ+2*d) := by
  have hj' : 0 ≤ j := by linarith only [hj]
  linarith only [tc, mul_le_mul_of_nonneg_left ha hj', hl, hk]

/-- The affine profile eliminates the full difference of three
log partition functions even when the heat-trace ratio does not vanish. -/
theorem shapeCancellation (x m t B : ℝ) :
    B*(x+m-2*x*m) + B*(x+(2*t-m)-2*x*(2*t-m)) -
      2*B*(x+t-2*x*t) = 0 := by
  ring

/-- A finite probability law paired with a positive function of
expectation at most one. -/
theorem weightedLog (p x : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hx : ∀ i, 0 < x i) (hs : ∑ i, p i = 1)
    (he : ∑ i, p i * x i ≤ 1) :
    ∑ i, p i * Real.log (x i) ≤ 0 := by
  calc
    _ ≤ ∑ i, p i * (x i - 1) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hx i)) (hp i)
    _ ≤ 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hs]
      exact sub_nonpos.mpr he

/-- The strengthened thermal information estimate for finite slices.
Here p is the joint law, q is the square root of the product reference,
a and b are the two kernels, W is the original heat trace and R is
the trace at twice the complementary separation. The two expectation
bounds correspond to the transfer norm and the squared kernel sum. -/
theorem thermal (p q a b : ι → ℝ) (W R : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hw : 0 < W) (hr : 0 < R) (hs : ∑ i, p i = 1)
    (h₁ : ∑ i, p i * (W*q i/b i) ≤ 1)
    (h₂ : ∑ i, p i * (W*b i/(R*a i)) ≤ 1) :
    2*Real.log W - Real.log R ≤
      ∑ i, p i * Real.log (a i*b i/(W*q i^2)) := by
  have e₁ := weightedLog p (fun i => W*q i/b i) hp
    (fun i => by have := hq i; have := hb i; positivity) hs h₁
  have e₂ := weightedLog p (fun i => W*b i/(R*a i)) hp
    (fun i => by have := ha i; have := hb i; positivity) hs h₂
  have eq (i : ι) :
      p i * Real.log (a i*b i/(W*q i^2)) =
        p i * (2*Real.log W - Real.log R) -
        2 * (p i * Real.log (W*q i/b i)) -
        p i * Real.log (W*b i/(R*a i)) := by
    have hi := hq i
    have hj := ha i
    have hk := hb i
    have h : a i*b i/(W*q i^2) * (W*q i/b i)^2 *
          (W*b i/(R*a i)) = W^2/R := by
      field_simp
      ring
    have hh := congrArg Real.log h
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_div (show W ^ 2 ≠ 0 by positivity) hr.ne',
        Real.log_pow] at hh
    norm_num at hh
    linarith only [congrArg (fun r : ℝ => p i * r) hh]
  change 2*Real.log W - Real.log R ≤ ∑ i, p i * Real.log (a i*b i/(W*q i^2))
  simp_rw [eq]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hs,
      one_mul, ← Finset.mul_sum]
  linarith only [e₁, e₂]

#print axioms halfArc
#print axioms rectangle
#print axioms extensionCost
#print axioms shapeCancellation
#print axioms weightedLog
#print axioms thermal
end CrossingPressure
