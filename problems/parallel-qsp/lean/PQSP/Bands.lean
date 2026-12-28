import PQSP.Spread

/-!
A weighted energy comparison and the two changes near the ends of an interval.

The analytic part of the argument supplies the input inequalities. In the
last section d is a common upper bound on the error in each comparison.
-/

noncomputable section
namespace PQSP.Bands

open Finset

section weights

variable {ι : Type*} (s : Finset ι) (a w : ι → ℝ)

/-- Moving t times a probability vector adds exactly t to the load. -/
theorem move (t : ℝ) (mass : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, (a i + t * w i) = (∑ i ∈ s, a i) + t := by
  rw [sum_add_distrib, ← mul_sum, mass, mul_one]

/-- In the weighted penalty the quadratic term of the change is just t². -/
theorem penalty (t : ℝ) (pos : ∀ i ∈ s, 0 < w i) (mass : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, (a i + t * w i)^2 / w i) =
     (∑ i ∈ s, (a i)^2 / w i) + 2 * t * (∑ i ∈ s, a i) + t^2 := by
  calc
    _ = ∑ i ∈ s, ((a i)^2 / w i + 2 * t * a i + t^2 * w i) := by
      apply sum_congr rfl
      intro i hi
      have hw := (pos i hi).ne'
      field_simp
      ring
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, mass, mul_one]

end weights

/-- Each charge in a string is paid by a drop of the same nonincreasing
quantity. In the paper these values are logs of counts of markers. -/
theorem telescope (n : ℕ) (p err : ℕ → ℝ) (C : ℝ)
    (pay : ∀ i < n, err i ≤ C + p i - p (i+1)) :
    ∑ i ∈ range n, err i ≤ n * C + p 0 - p n := by
  calc
    _ ≤ ∑ i ∈ range n, (C - (p (i+1) - p i)) := by
      apply sum_le_sum
      intro i hi
      linarith [pay i (mem_range.mp hi)]
    _ = _ := by
      rw [sum_sub_distrib, sum_range_sub, sum_const, card_range, nsmul_eq_mul]
      ring

/-- Replacing a depth by a nearby one in all joined runs costs its
displacement only once, using the common accumulated length. -/
theorem depth (J : ℝ → ℝ)
    (incr : ∀ s t, s ≤ t → 0 ≤ J t - J s ∧ J t - J s ≤ t - s)
    (s t : ℝ) :
    |(-2*s + 2*J s) - (-2*t + 2*J t)| ≤ 2 * |s - t| := by
  rcases le_total s t with h | h
  · obtain ⟨a, b⟩ := incr s t h
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_le]
    constructor <;> linarith
  · obtain ⟨a, b⟩ := incr t s h
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_le]
    constructor <;> linarith

/-- The cut at the common depth can use the savings of only one path.
Here C is its joined length up to the cut, J its total joined length. -/
theorem cut (p q next a b m J C d : ℝ)
    (old : p - q ≤ a + b - 2 * m - (J - C) + d)
    (change : q - 2*m + 2*C - d ≤ next)
    (target : b ≤ 1 + C + d) :
    p - (a - J) - 1 - 3*d ≤ next := by
  linarith

section ends

/-- A range above 5/3 forces both extremes to be far down their paths. -/
theorem large (U V g h d : ℝ)
    (order : V ≤ U) (spread : 5/3 < U + V)
    (bound : U ≤ 1 + d)
    (left : U ≤ (1+g)/2 + d) (right : V ≤ (1+h)/2 + d) :
    5/6 < U ∧ 2/3 - d < V ∧ 2/3 - 2*d < g ∧ 1/3 - 4*d < h := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- In the same situation, a common part of either length is impossible. -/
theorem distinct (U V g h d : ℝ) (tiny : d ≤ 1/100)
    (spread : 5/3 < U + V)
    (left : 2/3 - 2*d < g) (right : 1/3 - 4*d < h)
    (same : U + V ≤ 2 - 2*min g h + 3*d) : False := by
  rcases le_total g h with a | a
  · rw [min_eq_left a] at same
    linarith
  · rw [min_eq_right a] at same
    linarith

/-- The first change leaves no upper value above 1/2, up to errors. -/
theorem first (x y g a d : ℝ) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (deep : 2/3 - 2*d < a)
    (base : x ≤ 1 + d) (width : x ≤ (1+g)/2 + d)
    (shift : y ≤ x - 2*min g a + d) :
    y ≤ 1/2 + 6*d := by
  rcases le_total g a with h | h
  · rw [min_eq_left h] at shift
    linarith
  · rw [min_eq_right h] at shift
    linarith

/-- The opposite side can have a second excess only at shallow depths. -/
theorem shallow (x V g h d : ℝ) (hd : 0 ≤ d) (tiny : d ≤ 1/100)
    (low : 2/3 - d < V) (deep : 1/3 - 4*d < h)
    (excess : 1/2 < x)
    (one : x + V ≤ 1 + (1+h)/2 - 2*min g h + 3*d)
    (two : x + V ≤ (1+g)/2 + 1 - 2*min g h + 3*d) :
    g ≤ 2/9 + 3*d := by
  rcases le_total g h with a | a
  · rw [min_eq_left a] at two
    linarith
  · rw [min_eq_right a] at one
    linarith

/-- Choosing the largest offending depth removes every smaller excess. -/
theorem second (x y g b d : ℝ) (hd : 0 ≤ d) (hg : 0 ≤ g) (hb : 0 ≤ b)
    (width : x ≤ (1+g)/2 + d)
    (choice : 1/2 < x → g ≤ b)
    (shift : y ≤ x - 2*min g b + d) :
    y ≤ 1/2 + 2*d := by
  by_cases h : 1/2 < x
  · rw [min_eq_left (choice h)] at shift
    linarith
  · linarith [le_min hg hb]

/-- Both possible lower bounds give a range of at most 5/3, up to errors. -/
theorem range_bound (U x y z b d : ℝ) (hd : 0 ≤ d)
    (top : y ≤ 1/2 + 6*d) (largeU : 5/6 < U) (excess : 1/2 < x)
    (short : b ≤ 2/9 + 3*d)
    (bot : U - 2 - 3*d ≤ z ∨ x - (1+b)/2 - 1 - 3*d ≤ z ∨ -1 - d ≤ z) :
    (y - z) / 2 ≤ 5/6 + 6*d := by
  rcases bot with h | h | h <;> linarith

end ends
end PQSP.Bands
