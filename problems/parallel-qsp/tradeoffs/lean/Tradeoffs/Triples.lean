import Tradeoffs.Transfers

/-! The three-knot test for the Gaussian transition and the finite
dual inequality used in bounding the exceptional mass. -/

noncomputable section
open Finset
namespace Tradeoffs

def tripleTest (b c x : ℝ) : ℝ :=
  max (x - c) 0 - max (x - b) 0 - max (x - (b+c)) 0 - 2*(b-c)/3

private lemma triple_cap {b c : ℝ} (h : c ≤ b) (x : ℝ) :
    tripleTest b c x ≤ (b-c)/3 - max (x - (b+c)) 0 := by
  have h' : max (x-c) 0 ≤ max (x-b) 0 + (b-c) := by
    exact max_le (by linarith [le_max_left (x-b) (0 : ℝ)])
      (by linarith [le_max_right (x-b) (0 : ℝ)])
  unfold tripleTest
  linarith

private lemma triple_small {b c x : ℝ} (h : x ≤ c) :
    tripleTest b c x ≤ -(2*(b-c)/3) := by
  unfold tripleTest
  rw [max_eq_right (sub_nonpos.mpr h)]
  linarith [le_max_right (x-b) (0 : ℝ), le_max_right (x-(b+c)) (0 : ℝ)]

private lemma triple_large {b c x : ℝ} (h : c ≤ x) :
    tripleTest b c x ≤ x - c - 2*(b-c)/3 := by
  unfold tripleTest
  rw [max_eq_left (sub_nonneg.mpr h)]
  linarith [le_max_right (x-b) (0 : ℝ), le_max_right (x-(b+c)) (0 : ℝ)]

/-- The singled-out coordinate need not be the largest. This gives the
dual bound also after permuting the arguments to minimize the signed sum. -/
theorem triple_dual {b c : ℝ} (h : c ≤ b) (x y z : ℝ) :
    tripleTest b c x + tripleTest b c y + tripleTest b c z ≤ |x + y - z| := by
  have hz := triple_cap h z
  have hu := le_max_right (z-(b+c)) (0 : ℝ)
  rcases le_total x c with hx|hx
  · linarith [triple_small (b := b) hx, triple_cap h y,
      le_max_right (y-(b+c)) (0 : ℝ), abs_nonneg (x+y-z)]
  rcases le_total y c with hy|hy
  · linarith [triple_small (b := b) hy, triple_cap h x,
      le_max_right (x-(b+c)) (0 : ℝ), abs_nonneg (x+y-z)]
  linarith [triple_large (b := b) hx, triple_large (b := b) hy,
    le_max_left (z-(b+c)) (0 : ℝ), le_abs_self (x+y-z)]

/-- Equality on the two sides of the parameter cut. -/
theorem triple_active {b c x y : ℝ} (h : 0 ≤ c) (k : c ≤ b)
    (p : 0 ≤ x) (q : x ≤ y)
    (d : (c ≤ x ∧ y ≤ b ∧ b+c ≤ x+y) ∨
         (x ≤ c ∧ b ≤ y ∧ y ≤ x+y ∧ x+y ≤ b+c)) :
    tripleTest b c x + tripleTest b c y + tripleTest b c (x+y) = 0 := by
  unfold tripleTest
  rcases d with ⟨_,_,_⟩|⟨_,_,_,_⟩
  · rw [max_eq_left (show 0 ≤ x-c by linarith),
        max_eq_right (show x-b ≤ 0 by linarith),
        max_eq_right (show x-(b+c) ≤ 0 by linarith),
        max_eq_left (show 0 ≤ y-c by linarith),
        max_eq_right (show y-b ≤ 0 by linarith),
        max_eq_right (show y-(b+c) ≤ 0 by linarith),
        max_eq_left (show 0 ≤ x+y-c by linarith),
        max_eq_left (show 0 ≤ x+y-b by linarith),
        max_eq_left (show 0 ≤ x+y-(b+c) by linarith)]
    ring
  · rw [max_eq_right (show x-c ≤ 0 by linarith),
        max_eq_right (show x-b ≤ 0 by linarith),
        max_eq_right (show x-(b+c) ≤ 0 by linarith),
        max_eq_left (show 0 ≤ y-c by linarith),
        max_eq_left (show 0 ≤ y-b by linarith),
        max_eq_right (show y-(b+c) ≤ 0 by linarith),
        max_eq_left (show 0 ≤ x+y-c by linarith),
        max_eq_left (show 0 ≤ x+y-b by linarith),
        max_eq_right (show x+y-(b+c) ≤ 0 by linarith)]
    ring

/-- Test every feasible finite allocation against a single nonnegative
row combination. The kernel and its numerical bounds are external data. -/
theorem grid_mass {m n : ℕ} {B : ℝ}
    (H : Fin m → Fin n → ℝ) (s a : Fin m → ℝ) (p : Fin n → ℝ)
    (hp : ∀ j, 0 ≤ p j) (ha : ∀ i, 0 ≤ a i)
    (feasible : ∀ i, s i ≤ ∑ j, H i j * p j)
    (col : ∀ j, (∑ i, a i * H i j) ≤ B) :
    (∑ i, a i * s i) ≤ B * ∑ j, p j := by
  calc
    (∑ i, a i * s i) ≤ ∑ i, a i * ∑ j, H i j * p j :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (feasible i) (ha i)
    _ = ∑ j, (∑ i, a i * H i j) * p j := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [sum_comm]
    _ ≤ B * ∑ j, p j := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (col j) (hp j)

end Tradeoffs
