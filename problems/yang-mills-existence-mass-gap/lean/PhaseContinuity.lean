import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Selected steps for "Continuity of bounded local fields across vacuum phases".
In the variation-of-spaces tests one may take real Hilbert spaces underlying
the complex Hilbert spaces. Real parts of inner products suffice.
-/

namespace PhaseContinuity

open Filter
open scoped RealInnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The positive interpolation estimate at arbitrary dyadic orders,
in the form with both sides multiplied by the norm of the input. -/
theorem dyadic (L D : H → H) (v : H)
    (square : ‖L v‖ ^ 2 = ⟪v, D v⟫)
    (positivePower : ∀ n : ℕ, ⟪v, D^[2^(n+1)] v⟫ = ‖D^[2^n] v‖^2) (n : ℕ) :
    ‖L v‖^(2^(n+1)) * ‖v‖ ≤ ‖v‖^(2^(n+1)) * ‖D^[2^n] v‖ := by
  by_cases hv : ‖v‖ = 0
  · simp [hv]
  have hp := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  induction n with
  | zero =>
      have h₁ := real_inner_le_norm v (D v)
      have he : ‖L v‖ ^ 2 ≤ ‖v‖ * ‖D v‖ := by rw [square]; exact h₁
      change ‖L v‖^2 * ‖v‖ ≤ ‖v‖^2 * ‖D v‖
      linarith only [mul_le_mul_of_nonneg_right he hp.le]
  | succ n ih =>
      have hn := real_inner_le_norm v (D^[2^(n+1)] v)
      rw [positivePower n] at hn
      have h₁ := pow_le_pow_left₀ (by positivity) ih 2
      rw [mul_pow, mul_pow] at h₁
      rw [pow_succ (2 : ℕ) (n+1), pow_mul, pow_mul]
      apply le_of_mul_le_mul_right _ hp
      linarith only [h₁, mul_le_mul_of_nonneg_left hn
        (by positivity : 0 ≤ (‖v‖^(2^(n+1)))^2)]

/-- Testing distances using a family of approximating sections.
The frame vectors need not have constant norm. -/
theorem distances {E : ℕ → Type*}
    [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
    (x y : ∀ n, E n) (u v : H)
    (hx : Tendsto (fun n => ‖x n‖^2) atTop (𝓝 (‖u‖^2)))
    (hy : Tendsto (fun n => ‖y n‖^2) atTop (𝓝 (‖v‖^2)))
    (hxy : Tendsto (fun n => ⟪x n, y n⟫) atTop (𝓝 ⟪u,v⟫)) :
    Tendsto (fun n => ‖x n-y n‖^2) atTop (𝓝 (‖u-v‖^2)) := by
  simpa only [norm_sub_sq_real] using ((hx.sub (hxy.const_mul 2)).add hy)

/-- The step identifying a weak column limit from its values on a core. -/
theorem identify (T : H → H) (u x : H)
    (v : H) (onto : Function.Surjective T)
    (r : ∀ z, ⟪T z,u⟫ = ⟪z,v⟫)
    (s : ∀ z, ⟪T z,x⟫ = ⟪z,v⟫) : u = x := by
  apply ext_inner_left ℝ
  intro y
  obtain ⟨z,rfl⟩ := onto y
  rw [r z, s z]

/-- The scalar estimate for one singular value in the polynomial clipping. -/
theorem clip (x y e K : ℝ) (hx : 0 ≤ x) (he : 0 ≤ e)
    (hk : 1 ≤ K) (h : x ≤ K)
    (hy : |y - 1/max 1 x| ≤ e/K) :
    |x*y/(1+e)| ≤ 1 := by
  have ht : 0 < K := by linarith only [hk]
  have hm : 0 < max (1 : ℝ) x := by positivity
  have hp : |x*(y-1/max 1 x)| ≤ e := by
    rw [abs_mul, abs_of_nonneg hx]
    calc
      _ ≤ K*(e/K) := mul_le_mul h hy (abs_nonneg _) ht.le
      _ = e := mul_div_cancel₀ _ ht.ne'
  have hs : |x*(1/max 1 x)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), ← mul_div_assoc, mul_one, div_le_iff₀ hm, one_mul]
    exact le_max_right _ _
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 1+e),
      div_le_iff₀ (by positivity), one_mul]
  have hz := abs_add_le (x*(1/max 1 x)) (x*(y-1/max 1 x))
  rw [show x*(1/max 1 x)+x*(y-1/max 1 x)=x*y by ring] at hz
  exact hz.trans (add_le_add hs hp)

#print axioms dyadic
#print axioms distances
#print axioms identify
#print axioms clip
end PhaseContinuity
