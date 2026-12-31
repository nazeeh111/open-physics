import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The squared scale budget, its monotonicity for arbitrary finite root lists,
and algebraic certificates for the interval lift.  The real coordinate a
in the first part is test position minus root projection.
-/
noncomputable section
namespace PQSP.Lift

def vert (a b r : ℝ) := r ^ 2 / (a ^ 2 + b ^ 2 + r ^ 2)

def horiz (a b r : ℝ) := a * r / (a ^ 2 + b ^ 2 + r ^ 2)

theorem denom_pos (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < a ^ 2 + b ^ 2 + r ^ 2 := by positivity

theorem vertical_pos (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < vert a b r := by
  exact div_pos (sq_pos_of_pos hr) (denom_pos a b hr)

theorem disk (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    horiz a b r ^ 2 ≤ vert a b r * (1 - vert a b r) := by
  have hd := (denom_pos a b hr).ne'
  unfold vert horiz
  apply sub_nonneg.mp
  rw [show (r^2 / (a^2+b^2+r^2) * (1-r^2 / (a^2+b^2+r^2)) -
    (a*r / (a^2+b^2+r^2))^2) = (b*r / (a^2+b^2+r^2))^2 by
      field_simp
      ring]
  exact sq_nonneg _

theorem vert_deriv (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (vert a b) (2 * vert a b r * (1 - vert a b r) / r) r := by
  have h := (hasDerivAt_id' r).pow 2
  have hd := denom_pos a b hr
  have d := (hasDerivAt_const r (a ^ 2 + b ^ 2)).add h
  unfold vert
  convert h.div d hd.ne' using 1
  norm_num
  field_simp
  ring

theorem horiz_deriv (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (horiz a b)
      ((horiz a b r - 2 * vert a b r * horiz a b r) / r) r := by
  have h := hasDerivAt_id' r
  have hd := denom_pos a b hr
  have d := (hasDerivAt_const r (a ^ 2 + b ^ 2)).add (h.pow 2)
  unfold vert horiz
  convert ((hasDerivAt_const r a).mul h).div d hd.ne' using 1
  norm_num
  field_simp
  ring

variable {ι : Type*} [Fintype ι]

def mass (a b : ι → ℝ) (r : ℝ) := ∑ i, vert (a i) (b i) r

def drift (a b : ι → ℝ) (r : ℝ) := ∑ i, horiz (a i) (b i) r

def budgetSq (a b : ι → ℝ) (r : ℝ) := mass a b r ^ 2 + drift a b r ^ 2

/-- The linear term comes from summing first, before estimating each summand. -/
theorem gain (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, q i^2 ≤ p i * (1-p i)) (hm : 0 < ∑ i, p i) :
    0 ≤ (∑ i, p i) * (∑ i, 2*p i*(1-p i)) +
        (∑ i, q i) * (∑ i, (q i-2*p i*q i)) := by
  let m := ∑ i, p i
  let l := ∑ i, q i
  have h : 0 ≤ ∑ i, (m^2*(2*p i*(1-p i)) + l^2*p i - 2*m*l*(p i*q i)) := by
    apply Finset.sum_nonneg
    intro i _
    have w := mul_nonneg (sq_nonneg m) (sub_nonneg.mpr (hq i))
    have one : p i ≤ 1 := by nlinarith [hq i, sq_nonneg (q i)]
    have j := mul_nonneg (sq_nonneg l) (mul_nonneg (hp i) (sub_nonneg.mpr one))
    have t := mul_nonneg (sq_nonneg m) (sq_nonneg (q i))
    nlinarith [sq_nonneg (m*q i - l*p i), sq_nonneg (m*q i)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h
  apply nonneg_of_mul_nonneg_right _ hm
  rw [Finset.sum_sub_distrib]
  have eq : (∑ i, 2*p i*q i) = 2*(∑ i, p i*q i) := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [eq]
  dsimp [m, l] at h
  linarith only [h]

theorem budget_deriv (a b : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (budgetSq a b)
      (2 * (mass a b r * (∑ i, 2 * vert (a i) (b i) r * (1 - vert (a i) (b i) r))
           +drift a b r * (∑ i, (horiz (a i) (b i) r -
               2 * vert (a i) (b i) r * horiz (a i) (b i) r))) / r) r := by
  have h₁ := HasDerivAt.sum (u := Finset.univ)
    (fun i _ => vert_deriv (a i) (b i) hr)
  have h₂ := HasDerivAt.sum (u := Finset.univ)
    (fun i _ => horiz_deriv (a i) (b i) hr)
  unfold budgetSq mass drift
  convert (h₁.pow 2).add (h₂.pow 2) using 1
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem budget_monotone [Nonempty ι] (a b : ι → ℝ) :
    MonotoneOn (budgetSq a b) (Set.Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi (0:ℝ))
  · exact fun r hr => (budget_deriv a b hr).continuousAt.continuousWithinAt
  · exact fun r hr => (budget_deriv a b (interior_subset hr)).differentiableAt.differentiableWithinAt
  intro r hr
  have h : 0 < r := interior_subset hr
  rw [(budget_deriv a b h).deriv]
  apply div_nonneg _ h.le
  apply mul_nonneg (by norm_num)
  exact gain (fun i => vert (a i) (b i) r) (fun i => horiz (a i) (b i) r)
    (fun i => (vertical_pos (a i) (b i) h).le) (fun i => disk (a i) (b i) h)
    (Finset.sum_pos (fun i _ => vertical_pos (a i) (b i) h) Finset.univ_nonempty)

/-- A lifted squared distance along a clearance circle is affine in the test. -/
theorem circle (t a b c d : ℝ) :
    (t-a)^2 + b + d - (t-c)^2 = 2*(c-a)*t + (a^2+b+d-c^2) := by ring

/-- The secant of the squared distance is an upper bound on a subinterval. -/
theorem chord (t a b u v : ℝ) (hu : u ≤ t) (hv : t ≤ v) :
    (t-a)^2+b ≤ (u+v-2*a)*t + (a^2+b-u*v) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

theorem paired_quadratic (x a h : ℝ) :
    ((x+a)^2+h)*((x-a)^2+h) = x^4 + 2*(h-a^2)*x^2 + (a^2+h)^2 := by ring

theorem estimate_end (x a h : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) (ha : a ≤ 1/2) :
    (x-a)^2+h ≤ (1-a)^2+h := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 1+x-2*a by linarith)]

/-- If the normalized affine factors have sum at most the number of
occurrences, their product is at most one. Handles a vanishing factor. -/
theorem mean_bound (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hs : ∑ i, u i ≤ (Fintype.card ι : ℝ)) : ∏ i, u i ≤ 1 := by
  by_cases hp : ∀ i, 0 < u i
  · have hsum : ∑ i, Real.log (u i) ≤ 0 := by
      calc
        _ ≤ ∑ i, (u i - 1) := Finset.sum_le_sum
          (fun i _ => Real.log_le_sub_one_of_pos (hp i))
        _ ≤ 0 := by simpa [Finset.sum_sub_distrib] using sub_nonpos.mpr hs
    have hpos : 0 < ∏ i, u i := Finset.prod_pos (fun i _ => hp i)
    apply (Real.log_le_log_iff hpos zero_lt_one).mp
    rw [Real.log_one, Real.log_prod _ _ (fun i _ => (hp i).ne')]
    exact hsum
  · push_neg at hp
    obtain ⟨i, hi⟩ := hp
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm hi (hu i))]
    exact zero_le_one

/-- A witness and two complementary count cuts certify a minimum. -/
theorem split_witness {α : Type*} (cost : α → ℝ) (count : α → ℕ)
    (w : α) (q : ℕ) (u : ℝ) (hw : cost w ≤ u)
    (left : ∀ x, count x ≤ q → u ≤ cost x)
    (right : ∀ x, q+1 ≤ count x → u ≤ cost x) :
    ∀ x, cost w ≤ cost x := by
  intro x
  by_cases hx : count x ≤ q
  · exact hw.trans (left x hx)
  · exact hw.trans (right x (Nat.succ_le_of_lt (lt_of_not_ge hx)))

/-- A larger one-point ratio cannot improve the price when both slots
are evaluated at fixed, possibly distinct, probes. -/
theorem exchange (x y u v b : ℝ) (hb : 0 ≤ b) (hv : 0 < v) (hy : 0 < y)
    (h : x/y ≤ u/v) : b*(x*v) ≤ b*(u*y) :=
  mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hy hv).mp h) hb

end PQSP.Lift
