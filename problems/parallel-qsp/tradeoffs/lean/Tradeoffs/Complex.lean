import Tradeoffs.Products
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Complex factors, as used in the polynomial model. -/
noncomputable section
open Polynomial Finset
namespace Tradeoffs

def part (p : ℂ[X]) (φ : ℂ → ℝ) : ℝ[X] :=
  ∑ i ∈ range (p.natDegree + 1), C (φ (p.coeff i)) * X^i

theorem part_degree (p : ℂ[X]) (φ : ℂ → ℝ) : (part p φ).natDegree ≤ p.natDegree := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro i hi
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ (mem_range.mp hi)

def magnitude (p : ℂ[X]) : ℝ[X] :=
  (part p Complex.re)^2 + (part p Complex.im)^2

theorem mag_degree (p : ℂ[X]) : (magnitude p).natDegree ≤ 2*p.natDegree := by
  apply (natDegree_add_le _ _).trans
  rw [natDegree_pow, natDegree_pow]
  exact max_le (Nat.mul_le_mul_left 2 (part_degree _ _)) (Nat.mul_le_mul_left 2 (part_degree _ _))

theorem mag_eval (p : ℂ[X]) (x : ℝ) :
    (magnitude p).eval x = ‖p.eval (x:ℂ)‖^2 := by
  have re : (part p Complex.re).eval x = (p.eval (x:ℂ)).re := by
    rw [part, eval_finset_sum, eval_eq_sum_range (p:=p)]
    simp [Complex.re_sum, ← Complex.ofReal_pow]
  have im : (part p Complex.im).eval x = (p.eval (x:ℂ)).im := by
    rw [part, eval_finset_sum, eval_eq_sum_range (p:=p)]
    simp [Complex.im_sum, ← Complex.ofReal_pow]
  rw [magnitude, eval_add, eval_pow, eval_pow, re, im,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

/-- For any positive individual uniform bounds, every complex polynomial
factorization approximating T_(kq)^2 within ε has squared cost ≥ (1−2ε)4^(k−1). -/
theorem complex_cost {k q : ℕ} (hk : 0 < k) (hq : 0 < q) (p : Fin k → ℂ[X])
    (deg : ∀ i, (p i).natDegree ≤ q) (B : Fin k → ℝ) (pos : ∀ i, 0 < B i)
    (bound : ∀ i, ∀ x : ℝ, |x| ≤ 1 → ‖(p i).eval (x:ℂ)‖ ≤ B i)
    {ε : ℝ} (approximation : ∀ x : ℝ, |x| ≤ 1 →
        |(cheb (k*q)).eval x ^ 2 - ∏ i, ‖(p i).eval (x:ℂ)‖^2| ≤ ε) :
    (1 - 2 * ε) * 4^(k-1) ≤ (∏ i, B i)^2 := by
  let f (i : Fin k) := C ((B i ^ 2)⁻¹) * magnitude (p i)
  have hdeg (i : Fin k) : (f i).natDegree ≤ 2*q :=
    (natDegree_C_mul_le _ _).trans ((mag_degree _).trans (Nat.mul_le_mul_left 2 (deg i)))
  have hp (i : Fin k) (x : ℝ) (hx : |x| ≤ 1) : (f i).eval x ∈ Set.Icc (0:ℝ) 1 := by
    dsimp only [f]
    rw [eval_mul, eval_C, mag_eval]
    have hpos := pos i
    constructor
    · positivity
    rw [inv_mul_le_iff₀ (by positivity : 0 < B i ^ 2), mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (bound i x hx) 2
  apply direct_cost hk hq _ f hdeg hp
  intro x hx
  have he : (∏ i, B i)^2 * ∏ i, (f i).eval x = ∏ i, ‖(p i).eval (x:ℂ)‖^2 := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    dsimp only [f]
    rw [eval_mul, eval_C, mag_eval, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (pos i).ne'), one_mul]
  rw [he]
  exact approximation x hx

end Tradeoffs
