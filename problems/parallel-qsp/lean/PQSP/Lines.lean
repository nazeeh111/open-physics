import PQSP.Mismatch

/-! Arithmetic of the parity line, the transition formula and the weighted tests. -/
noncomputable section
namespace PQSP.Lines

/-- There is always an odd coefficient strictly less than one lattice step away. -/
theorem nearest (a d : ℤ) (hd : 0 < d) (ha : ∃ i : ℤ, a = 2*i+1) :
    ∃ j : ℤ, -(d-1) ≤ a-d*(2*j+1) ∧ a-d*(2*j+1) ≤ d-1 := by
  have h2 : 0 < 2*d := by omega
  let j := a / (2*d)
  have eq : a%(2*d) + 2*d*j = a := Int.emod_add_ediv a (2*d)
  have nz : a%(2*d) ≠ 0 := by
    rintro h
    obtain ⟨i,hi⟩ := ha
    have h' : 2*(d*j-i) = 1 := by linarith
    omega
  have n := Int.emod_nonneg a (ne_of_gt h2)
  have l := Int.emod_lt_of_pos a h2
  have pos : 1 ≤ a%(2*d) := by omega
  exact ⟨j, by constructor <;> linarith⟩

/-- If two feasible points satisfy a linear constraint, so does a positive
mixture whose other weights can be put on either sign of the second point. -/
theorem directed (v u y h e d : ℝ) (hd : 1 ≤ d) (hv : v < h)
    (hu : u ≤ h) (hneg : -u ≤ h) (small : |e| ≤ d-1)
    (ident : d*y = v+e*u) : y < h := by
  have hh : 0 ≤ h := by linarith
  have t : e*u ≤ (d-1)*h := by
    have a : |u| ≤ h := abs_le.mpr ⟨by linarith,hu⟩
    calc
      _ ≤ |e*u| := le_abs_self _
      _ = |e| * |u| := abs_mul _ _
      _ ≤ _ := mul_le_mul small a (abs_nonneg _) (by linarith)
  by_contra! he
  nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ d by linarith)]

/-- The adjacent line still contains a feasible point in a closed slab. -/
theorem slab (a d j v u b z : ℤ)
    (hd : 0 < d) (hu : |u| ≤ z) (hv : |v| ≤ z)
    (eq : v = a*u + 2*d*b)
    (close : |a-d*(2*j+1)| ≤ d-1) :
    |(2*j+1)*u+2*b| ≤ z := by
  apply le_of_mul_le_mul_left _ hd
  have idn : d*((2*j+1)*u+2*b) = v-(a-d*(2*j+1))*u := by rw [eq]; ring
  rw [← abs_of_pos hd, ← abs_mul, idn]
  calc
    _ ≤ |v|+|(a-d*(2*j+1))*u| := abs_sub _ _
    _ ≤ z+(d-1)*z := by
      rw [abs_mul]
      exact add_le_add hv (mul_le_mul close hu (abs_nonneg _) (by omega))
    _ = _ := by rw [abs_of_pos hd]; ring

/-- The coefficients that would contradict minimality on the adjacent line. -/
theorem first_jump (d h : ℤ) (hd : 0 < d) (hb : d+1 ≤ h) :
    2 ≤ h ∧ |h-2*d| ≤ h-2 := by
  rw [abs_le]
  omega

/-- When one step has not halved the determinant, the diagonal improves. -/
theorem diagonal (d h : ℤ) (hd : 0 < d) (hu : h ≤ d-1)
    (hb : d < 2*h) : 1 ≤ h ∧ |2*h-d| ≤ h-1 := by
  rw [abs_le]
  omega

/-- A violation of the second-line bound gives a feasible improving neighbor. -/
theorem second_jump (d h : ℤ) (hd : 0 < d) (hb : d < 2*h) :
    1 ≤ h ∧ |h-d| ≤ h-1 := by
  rw [abs_le]
  omega

/-- The determinant contracts, with the correct sign fixed by the second move. -/
theorem halves (d h t g : ℤ) (hh : h < d) (ht : 1 ≤ t)
    (rel : g = h-(d-h)*t) (gap : 2*|g| ≤ d-h) :
    0 < h ∧ 2*|g| ≤ d := by
  have gain : d-h ≤ (d-h)*t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.le) (sub_nonneg.mpr ht)]
  have := neg_le_abs g
  constructor <;> omega

/-- The next base after a positive diagonal step has determinant two. -/
theorem base (a b c d t : ℤ) (hp : a*d-b*c = -2) :
    (a+t*c)*(b+(t-1)*d) - (b+t*d)*(a+(t-1)*c) = 2 := by
  linarith

/-- A nondecreasing secant excludes every later point of the ray. -/
theorem ray (a b c h t : ℝ) (ht : 1 ≤ t) (ha : h ≤ a)
    (hb : a ≤ b) (hc : t*b ≤ (t-1)*a+c) : h ≤ c := by
  nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ t by linarith)]

/-- Two competing peak contrasts reduce to an absolute difference. -/
theorem balance (a b : ℝ) :
    max a 0 + max b 0 - max (a+b) 0 = max (|a-b|-|a+b|) 0 / 2 := by
  rw [abs_eq_max_neg, abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

/-- First branch of the two-factor transition. -/
theorem parabola (a r u : ℝ) (p : 3*r^2 ≤ 4*a) :
    max (a-r*(r/2)+(r/2)^2) (2*(r/2)^2) = a-r^2/4 ∧
    a-r^2/4 ≤ max (a-r*u+u^2) (2*u^2) := by
  constructor
  · rw [max_eq_left (by nlinarith)]
    ring
  · exact le_trans (by nlinarith [sq_nonneg (u-r/2)]) (le_max_left _ _)

/-- Second branch, parameterized by the point where the quadratics coincide. -/
theorem intersection (a r v u : ℝ) (h : v^2+r*v = a)
    (lo : 0 ≤ v) (hi : 2*v ≤ r) :
    max (a-r*v+v^2) (2*v^2) = 2*v^2 ∧
    2*v^2 ≤ max (a-r*u+u^2) (2*u^2) := by
  constructor
  · rw [max_eq_right (by nlinarith)]
  · rcases le_total u v with h'|h'
    · apply le_trans _ (le_max_left _ _)
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ r-v-u by linarith)]
    · exact le_trans (by nlinarith) (le_max_right _ _)

/-- Competing odd lattice points outside the Pell orbit have a uniform gap. -/
theorem large_norm (z : ℝ) (hz : 0 < z) : 1 < z^2/32 + 7/(2*z) := by
  have f : 0 < z^3-32*z+112 := by
    rcases le_total z 10 with h|h
    · nlinarith [mul_nonneg (sq_nonneg (z-3)) (show 0 ≤ z+6 by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ z^2-32 by nlinarith) hz.le]
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ (show 0 < 2*z by positivity)]
  nlinarith

end PQSP.Lines
