import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Algebraic identities for the adaptive Wilson-loop argument.
No assertion here that a Wilson law, spectral calculus or continuum theory
has been formalized. The inequalities explicitly state their hypotheses.
-/
namespace AdaptiveWilson
open scoped BigOperators

section Word
variable {ι R : Type*} [Monoid R]

theorem through_word (x : R) (B : ι → R) (l : List ι)
    (h : ∀ i ∈ l, x * B i = B i * x) :
    x * (l.map B).prod = (l.map B).prod * x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have htail : ∀ i ∈ l, x * B i = B i * x := by
      intro i hi
      exact h i (List.mem_cons_of_mem a hi)
    rw [List.map_cons, List.prod_cons, ← mul_assoc,
        h a (List.mem_cons_self), mul_assoc, ih htail, mul_assoc]

/-- Each distinct link appears in the word only once. Noise commutes with
the other links, but no commutation of matrix multipliers is assumed. -/
theorem insert_sandwiches (A M : ι → R)
    (ha : ∀ i j, A i * A j = A j * A i)
    (hm : ∀ i j, i ≠ j → A i * M j = M j * A i)
    (l : List ι) (h : l.Nodup) :
    (l.map A).prod * (l.map M).prod * (l.map A).prod =
      (l.map (fun i => A i * M i * A i)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hne, htail⟩ := List.nodup_cons.mp h
    have h1 := through_word (A a) A l (fun j _ => ha a j)
    have h2 := through_word (A a) M l (fun j hj =>
      hm a j (fun eq => hne (eq ▸ hj)))
    have h3 := through_word (M a) A l (fun j hj =>
      (hm j a (fun eq => hne (eq ▸ hj))).symm)
    simp only [List.map_cons, List.prod_cons]
    rw [← ih htail]
    let b := (l.map A).prod
    let n := (l.map M).prod
    change A a * b * (M a * n) * (A a * b) =
      A a * M a * A a * (b * n * b)
    have h4 : b * n * A a = A a * (b * n) := by
      rw [mul_assoc, ← h2, ← mul_assoc, ← h1, mul_assoc]
    calc
      _ = A a * M a * (b * n) * (A a * b) := by
        rw [mul_assoc (A a) b, ← mul_assoc b, ← h3]
        simp only [mul_assoc, b]
      _ = _ := by
        rw [mul_assoc (A a * M a), ← mul_assoc (b * n), h4]
        simp only [mul_assoc]
end Word

/-- Squared-norm loss from the two single-link Dirichlet estimates.
x,y,z are squared norms of h, Ah, AMAh. -/
theorem sandwich_loss (x y z d e f c : ℝ)
    (hc : 0 ≤ c) (hlo : x ≤ 4 * y)
    (ha : d ≤ x - y) (hb : f ≤ d) (hm : e ≤ y - z)
    (hu : c * y ≤ f + e) :
    z ≤ (1 - c / 4) * x := by
  linarith only [ha, hb, hm, hu, mul_le_mul_of_nonneg_left hlo hc]

/-- Scalar ingredient of the Fisher chain rule for a finite choice.
The q_i are square roots of probabilities and z_i their derivatives. -/
theorem tree_step {ι : Type*} [Fintype ι] (q z : ι → ℝ) (u v : ℝ)
    (hnorm : ∑ i, q i ^ 2 = 1)
    (htangent : ∑ i, q i * z i = 0) :
    (∑ i, (u * q i + v * z i) ^ 2) =
       u ^ 2 + v ^ 2 * ∑ i, z i ^ 2 := by
  calc
    _ = ∑ i, (u ^ 2 * q i ^ 2 + (2*u*v) * (q i * z i) +
                  v ^ 2 * z i ^ 2) := by
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum, hnorm, htangent]
      ring

/-- Finite centered errors at a cut. They may share their noise. -/
theorem error_pair {ι : Type*} [Fintype ι] (p a b : ι → ℝ) (d : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ha : ∑ i, p i * a i = 0) (hb : ∑ i, p i * b i = 0) :
    (∑ i, p i * ((d - a i) * (-d - b i))) ≤
        (∑ i, p i * ((a i ^ 2 + b i ^ 2) / 2)) - d ^ 2 := by
  calc
    _ ≤ ∑ i, (p i * ((a i ^ 2 + b i ^ 2) / 2) + d * (p i * a i) -
                 d * (p i * b i) - d ^ 2 * p i) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith only [mul_nonneg (hp i) (sq_nonneg (a i - b i))]
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ha, hb, hs]
      ring

#print axioms through_word
#print axioms insert_sandwiches
#print axioms sandwich_loss
#print axioms tree_step
#print axioms error_pair
end AdaptiveWilson
