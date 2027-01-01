import Profiles

/-!
# Finite profiles with an overlap

The rows represent elementary cells of a common refinement. The
nonnegative weights sum to one. An endpoint that has stopped uses
the zero vector in all subsequent cells.
-/

noncomputable section
open Finset
namespace Frontier

variable {k n : ℕ}

/-- Weighted positive excess for one coordinate of one profile. -/
def excess (k n : ℕ) (w : ℕ → ℝ) (u : ℕ → ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ range n, w i * max 0 (u i r - beta k r)

/-- Maxima are taken after forming the weighted excess on each side. -/
def combined (k n : ℕ) (w : ℕ → ℝ) (u v : ℕ → ℕ → ℝ) : ℝ :=
  ∑ r ∈ range k, (beta k r + max (excess k n w u r) (excess k n w v r))

/-- Active length in units of the common profile length. -/
def mass (n : ℕ) (w : ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  ∑ i ∈ range n, if i ∈ A then w i else 0

def interpolate (k : ℕ) (x y : ℝ) : ℝ :=
  interior k + x * (B k - interior k) + y * (D k - B k)

theorem positive_identity (a b : ℝ) : a + max 0 (b-a) = max a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_left (sub_nonpos.mpr h), add_zero]

theorem excess_identity (k : ℕ) (w : ℕ → ℝ) (hw : ∑ i ∈ range n, w i = 1)
    (u : ℕ → ℕ → ℝ) (r : ℕ) :
    beta k r + excess k n w u r = ∑ i ∈ range n, w i * max (beta k r) (u i r) := by
  simp_rw [← positive_identity (beta k r), mul_add, sum_add_distrib]
  rw [← sum_mul, hw, one_mul]
  rfl

theorem cell_bound (k : ℕ) {w : ℕ → ℝ} (hw : ∑ i ∈ range n, w i = 1)
    (hn : ∀ i ∈ range n, 0 ≤ w i) (u v : ℕ → ℕ → ℝ) :
    combined k n w u v ≤ ∑ i ∈ range n, w i * joined k (u i) (v i) := by
  unfold combined joined envelope
  simp_rw [mul_sum]
  rw [sum_comm (s := range n)]
  apply sum_le_sum
  intro r _
  rcases le_total (excess k n w u r) (excess k n w v r) with h|h
  · rw [max_eq_right h, excess_identity k w hw]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)) (hn i hi)
  · rw [max_eq_left h, excess_identity k w hw]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le_max_left _ _) (hn i hi)

/-- Out of both supports the sum is the interior value. On just one
support use the exact one-end bound. On both use the two-end bound. -/
theorem piecewise_bound (hk : 0 < k) {u v : ℕ → ℝ}
    (hu : Profile k u) (hv : Profile k v) {A C : Finset ℕ} (sub : C ⊆ A) (i : ℕ)
    (u0 : i ∉ A → u = fun _ => 0) (v0 : i ∉ C → v = fun _ => 0) :
    joined k u v ≤ interior k + (if i ∈ A then B k - interior k else 0)
                               + (if i ∈ C then D k - B k else 0) := by
  by_cases a : i ∈ A
  · by_cases c : i ∈ C
    · rw [if_pos a, if_pos c]
      linarith [two_profiles hk hu hv]
    · rw [if_pos a, if_neg c, v0 c, joined_zero]
      linarith [one_profile hk hu]
  · have c : i ∉ C := fun h => a (sub h)
    rw [if_neg a, if_neg c, u0 a, v0 c, joined_empty hk, add_zero, add_zero]

theorem mass_identity (n : ℕ) (w : ℕ → ℝ) (A : Finset ℕ) (r : ℝ) :
    ∑ i ∈ range n, w i * (if i ∈ A then r else 0) = mass n w A * r := by
  unfold mass
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ A <;> simp [h]

theorem overlap (hk : 0 < k) {w : ℕ → ℝ} (hw : ∑ i ∈ range n, w i = 1)
    (hn : ∀ i ∈ range n, 0 ≤ w i) {u v : ℕ → ℕ → ℝ}
    (hu : ∀ i ∈ range n, Profile k (u i)) (hv : ∀ i ∈ range n, Profile k (v i))
    {A C : Finset ℕ} (sub : C ⊆ A)
    (u0 : ∀ i ∈ range n, i ∉ A → u i = fun _ => 0)
    (v0 : ∀ i ∈ range n, i ∉ C → v i = fun _ => 0) :
    combined k n w u v ≤ interpolate k (mass n w A) (mass n w C) := by
  refine (cell_bound k hw hn u v).trans ?_
  have h := fun i hi => mul_le_mul_of_nonneg_left
    (piecewise_bound hk (hu i hi) (hv i hi) sub i (u0 i hi) (v0 i hi)) (hn i hi)
  refine (sum_le_sum h).trans_eq ?_
  simp_rw [mul_add, sum_add_distrib]
  rw [← sum_mul, hw, one_mul, mass_identity, mass_identity]
  rfl

theorem interpolate_mono (hk : 0 < k) {x y X Y : ℝ} (hx : x ≤ X) (hy : y ≤ Y) :
    interpolate k x y ≤ interpolate k X Y := by
  unfold interpolate
  exact add_le_add (add_le_add_left
    (mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr (interior_le_B hk))) _)
    (mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr (B_le_D hk)))

/-- The two normalized coefficients on the right are D/k and B/k.
The pair of length bounds may exceed the exact active lengths. -/
theorem clearance (hk : 0 < k) {w : ℕ → ℝ} (hw : ∑ i ∈ range n, w i = 1)
    (hn : ∀ i ∈ range n, 0 ≤ w i) {u v : ℕ → ℕ → ℝ}
    (hu : ∀ i ∈ range n, Profile k (u i)) (hv : ∀ i ∈ range n, Profile k (v i))
    {A C : Finset ℕ} (sub : C ⊆ A)
    (u0 : ∀ i ∈ range n, i ∉ A → u i = fun _ => 0)
    (v0 : ∀ i ∈ range n, i ∉ C → v i = fun _ => 0)
    {x y : ℝ} (ha : mass n w A ≤ x) (hc : mass n w C ≤ y) :
    combined k n w u v / k ≤ ((k:ℝ)-1)/(4*k)
      + x * (B k / k - ((k:ℝ)-1)/(4*k)) + y * (D k / k - B k / k) := by
  have b := (overlap hk hw hn hu hv sub u0 v0).trans (interpolate_mono hk ha hc)
  refine (div_le_div_of_nonneg_right b (Nat.cast_nonneg k)).trans_eq ?_
  unfold interpolate interior
  ring

end Frontier
