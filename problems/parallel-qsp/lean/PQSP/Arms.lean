import PQSP.Pivot

/-! Finite inequalities in the two-end exchange. Each input has an explicit
additive error. The growth and rounding results that supply these inputs
are analytic arguments in the paper. -/
noncomputable section
namespace PQSP.Arms

/-- The two ways to bound the unsaved length beyond an endpoint. -/
theorem site (b t p c j e : ℝ) (saved : p ≤ c + e)
    (inside : 2*b - 1 - p - t ≤ j + e) (length : 0 ≤ j) :
    b-c-j ≤ (1+(t-c))/2 + e := by
  linarith

/-- Opposite extreme values above the target range force two ends. -/
theorem separate (U L g h e : ℝ) (err : 0 ≤ e) (ord : L ≤ U)
    (large : 22/13 + 5*e < U+L) (u : U ≤ 1 + e)
    (a : 2*U-1 ≤ g+e) (b : 2*L-1 ≤ h+e) :
    2 + 2*e - 2*min g h < U+L := by
  rcases le_total g h with q|q
  · rw [min_eq_left q]
    linarith
  · rw [min_eq_right q]
    linarith

/-- An upper source on the changed end. -/
theorem changed (u g w v e : ℝ) (err : 0 ≤ e) (hg : 0 ≤ g)
    (depth : 9/13 ≤ u + e) (a : w ≤ (1+g)/2+e) (b : w ≤ 1+e)
    (transfer : v ≤ w-2*min g u+e) : v ≤ 1/2+4*e := by
  rcases le_total g u with q|q
  · rw [min_eq_left q] at transfer
    linarith
  · rw [min_eq_right q] at transfer
    linarith

/-- The fine-scale comparison for a lower source at comparable radii. -/
theorem lower (u b d c m y v e : ℝ)
    (cost : b+d ≤ 2 + 2*c + e) (comparison : u-y ≤ b+d-2*m+e)
    (transfer : y-2*m+2*c ≤ v+e) : u-2-3*e ≤ v := by
  linarith

/-- An upper source at the other end. -/
theorem opposite (L g h w v e : ℝ) (err : 0 ≤ e)
    (depth : 2*L-1 ≤ h+e) (large : 9/13 ≤ L+e)
    (u : w ≤ (1+g)/2+e) (cap : w ≤ 1+e)
    (one : v ≤ w+e)
    (pair : v+L ≤ w + min 1 ((1+h)/2) - 2*min g h + e) :
    v ≤ (3-L)/4+8*e := by
  rcases le_total g h with q|q
  · rw [min_eq_left q] at pair
    linarith [min_le_left (1:ℝ) ((1+h)/2)]
  · rw [min_eq_right q] at pair
    linarith [min_le_right (1:ℝ) ((1+h)/2)]

/-- Either the old range meets the bound, or the recentered new range does. -/
theorem exchange (U L x y e : ℝ) (err : 0 ≤ e) (ord : L ≤ U) (hi : L ≤ 1+e)
    (upper : x ≤ max (1/2) ((3-L)/4) + 8*e) (lo : U-2-3*e ≤ y) :
    (U+L)/2 ≤ 11/13+6*e ∨ (x-y)/2 ≤ 11/13+6*e := by
  by_cases q : (U+L)/2 ≤ 11/13+6*e
  · exact Or.inl q
  right
  have t : max (1/2:ℝ) ((3-L)/4) ≤ (3-L)/4+e :=
    max_le (by linarith) (by linarith)
  linarith

end PQSP.Arms
