import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Component cancellation, the crossing estimate and the corner calculation.
The geometry of the four-dimensional lattice is supplied separately. -/

noncomputable section
open Finset
namespace YangMills.Sectors

/-- Iteration on r, 10r, ..., with the maximum covariance of separated
crossing events at each step. The alternative records a definite correlation
at a smaller scale or a definite one for the final two plane signs. -/
theorem crossing {n : ℕ} (p cv : ℕ → ℝ) (K eta eps plane : ℝ)
    (hk : 0 ≤ K) (he : 0 ≤ eta)
    (small : K * (eta^2 + eps) ≤ eta)
    (p0 : p 0 ≤ eta)
    (prob : ∀ i, 0 ≤ p i)
    (step : ∀ i, i < n → p (i+1) ≤ K * (p i ^ 2 + cv i))
    (last : p n ≤ eta → eps ≤ plane) :
    (∃ i < n, eps < cv i) ∨ eps ≤ plane := by
  by_cases h : ∃ i < n, eps < cv i
  · exact Or.inl h
  push_neg at h
  apply Or.inr
  apply last
  have aux (i : ℕ) (hi : i ≤ n) : p i ≤ eta := by
    induction i with
    | zero => exact p0
    | succ i ih =>
      have ih' := ih (by omega)
      have sq : p i ^ 2 ≤ eta^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ih') (add_nonneg he (prob i))]
      exact (step i hi).trans ((mul_le_mul_of_nonneg_left
        (add_le_add sq (h i hi)) hk).trans small)
  exact aux n le_rfl

/-- If two bounded signs agree and square to 1 except on a set of
probability at most p, this is the final scalar covariance estimate. -/
theorem signs (f g fg p : ℝ)
    (hf : |f| ≤ p) (hg : |g| ≤ p) (hfg : 1-2*p ≤ fg) :
    1-2*p-p^2 ≤ fg-f*g := by
  have h : f*g ≤ p^2 := by
    rw [pow_two]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hf hg (abs_nonneg _) ((abs_nonneg _).trans hf)
  linarith

def cost (x : ℝ) := (1-x)*(1+2*x)^3
def coeff (x : ℝ) := x*(1+2*x)^3/27
def vertex (x : ℝ) (j : ℕ) :=
  cost x + coeff x * (-1)^j * 3^(4-j) - (1-2*x)^j * (1+2*x)^(4-j)

/-- Every corner of the separately affine Fourier symbol. Here j is
the number of frequencies at which the cosine equals -1. -/
theorem corners {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) (j : ℕ) (hj : j ≤ 4) :
    0 ≤ vertex x j := by
  have ha : 0 ≤ 1-x := sub_nonneg.mpr h'
  have hb : 0 ≤ 5-2*x := by linarith
  have hc : 0 ≤ 11-4*x+20*x^2 := by nlinarith [sq_nonneg x]
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact le_of_eq (by unfold vertex cost coeff; norm_num; ring)
  · exact le_of_eq (by unfold vertex cost coeff; norm_num; ring)
  · rw [show vertex x 2 = (1+2*x)^2 * 16*x*(1-x)/3 by
          unfold vertex cost coeff; norm_num; ring]
    positivity
  · rw [show vertex x 3 = (1+2*x)*16*x*(1-x)*(5-2*x)/9 by
          unfold vertex cost coeff; norm_num; ring]
    positivity
  · rw [show vertex x 4 = 32*x*(1-x)*(11-4*x+20*x^2)/27 by
          unfold vertex cost coeff; norm_num; ring]
    positivity

variable {X : Type*} [Fintype X]

/-- Translation need not preserve a whole component. It suffices to
connect all the safe points to their translates. -/
theorem static (w f g : X → ℝ) (τ : Equiv.Perm X) (bad : Finset X) (A B : ℝ)
    (hw : ∀ x, 0 ≤ w x) (ht : ∀ x, w (τ x) = w x)
    (ha : 0 ≤ A)
    (hfa : ∀ x, |f x| ≤ A) (hgb : ∀ x, |g x| ≤ B)
    (move : ∀ x, x ∉ bad → f (τ x) = f x) :
    |(∑ x, w x * f x * g (τ x)) - (∑ x, w x * f x * g x)| ≤
       (2*A*B) * ∑ x ∈ bad, w x := by
  classical
  have same : (∑ x, w x * f (τ x) * g (τ x)) = ∑ x, w x * f x * g x := by
    simp_rw [show (fun x => w x * f (τ x) * g (τ x)) =
      (fun x => w (τ x) * f (τ x) * g (τ x)) by funext x; rw [ht]]
    exact Equiv.sum_comp τ (fun x => w x * f x * g x)
  rw [← same, ← sum_sub_distrib, mul_sum]
  have hfilter : univ.filter (fun i => i ∈ bad) = bad := by ext; simp
  refine (abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => rw [← hfilter, sum_filter]
  apply sum_le_sum
  intro x _
  by_cases he : x ∈ bad
  · rw [if_pos he, ← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (hw x)]
    have hsub : |f x - f (τ x)| ≤ 2*A := by
      linarith [abs_sub (f x) (f (τ x)),hfa x,hfa (τ x)]
    calc
      _ ≤ w x * (2*A) * B :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsub (hw x))
          (hgb _) (abs_nonneg _) (by have := hw x; positivity)
      _ = _ := by ring
  · rw [if_neg he, move x he, sub_self, abs_zero]

/-- Subtract correlations at two placements. Each is tested against
the component average f of the first mark, bounded by A. -/
theorem translated (w f g : X → ℝ) (τ : Equiv.Perm X) (bad : Finset X)
    (A B d e c c' : ℝ)
    (hw : ∀ x, 0 ≤ w x) (ht : ∀ x, w (τ x) = w x)
    (ha : 0 ≤ A)
    (hfa : ∀ x, |f x| ≤ A) (hgb : ∀ x, |g x| ≤ B)
    (move : ∀ x, x ∉ bad → f (τ x) = f x)
    (hd : |c - ∑ x, w x * f x * g (τ x)| ≤ d)
    (he : |c' - ∑ x, w x * f x * g x| ≤ e) :
    |c-c'| ≤ d + e + (2*A*B) * ∑ x ∈ bad, w x := by
  have h := static w f g τ bad A B hw ht ha hfa hgb move
  rw [abs_le] at hd he h ⊢
  constructor <;> linarith

end YangMills.Sectors
end

#print axioms YangMills.Sectors.crossing
#print axioms YangMills.Sectors.signs
#print axioms YangMills.Sectors.corners
#print axioms YangMills.Sectors.static
#print axioms YangMills.Sectors.translated
