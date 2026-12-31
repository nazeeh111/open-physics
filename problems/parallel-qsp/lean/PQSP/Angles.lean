import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Arithmetic and discrete arguments for the angular proof.
The hypotheses of the excursion lemma are bounds on every suffix.
They come from the analytic estimates in the paper.
-/
noncomputable section
namespace PQSP.Angles
open Real

/-- Endpoint estimate in the chord comparison, with squared distance u. -/
theorem chord_algebra (u : ℝ) (hu : (99/100 : ℝ)^2 ≤ u) :
    (u-1)^2 + 2*(1/1000 : ℝ)^2*(u+1) + (1/1000 : ℝ)^4
      ≤ u^2 - 4*u/5 := by
  nlinarith

/-- The mean at the probes loses a fixed amount per squared distance. -/
theorem chord_log (u v : ℝ) (hu : (99/100 : ℝ)^2 ≤ u)
    (hv : 0 < v)
    (h : v ≤ (u-1)^2 + 2*(1/1000 : ℝ)^2*(u+1) + (1/1000 : ℝ)^4) :
    log v / 4 ≤ log u / 2 - 1 / (5*u) := by
  have hup : 0 < u := by nlinarith
  have ht := log_le_sub_one_of_pos (div_pos hv (pow_pos hup 2))
  rw [log_div hv.ne' (pow_pos hup 2).ne', log_pow] at ht
  have eq : v / u^2 - 1 ≤ -(4 * (1 / (5*u))) := by
    have h1 := h.trans (chord_algebra u hu)
    calc
      v / u^2 - 1 ≤ (u^2 - 4*u/5) / u^2 - 1 :=
        sub_le_sub (div_le_div_of_nonneg_right h1 (sq_nonneg u)) (le_refl _)
      _ = -(4 * (1 / (5*u))) := by field_simp; ring
  norm_num at ht
  linarith

/-- Sampling on successively smaller radii can only decrease this mass. -/
theorem mass_order (r s a : ℝ) (hs : 0 < s) (hr : s ≤ r) :
    s^2 / (s^2+a^2) ≤ r^2 / (r^2+a^2) := by
  have hrp : 0 < r := lt_of_lt_of_le hs hr
  have d : 0 < s^2+a^2 := by nlinarith [sq_nonneg a]
  have e : 0 < r^2+a^2 := by nlinarith [sq_nonneg a]
  rw [div_le_div_iff₀ d e]
  nlinarith [mul_nonneg (show 0 ≤ r^2-s^2 by nlinarith) (sq_nonneg a)]

/-- An outer summand in the deficit of the logarithmic slope. -/
theorem outer_deficit (p L : ℝ) (hp : 0 ≤ p) (hb : p ≤ L) :
    p^2 ≤ L*p := by
  nlinarith

/-- Distance bounds when opposite requests address a single gap. -/
theorem gap (a b x y s t : ℝ) (hab : a < b)
    (hx : x ≤ a+(b-a)/10) (hy : b-(b-a)/10 ≤ y)
    (hs : x+s < b) (ht : a < y-t) :
    4*(b-a)/5 ≤ y-x ∧ max s t / 2 ≤ y-x := by
  constructor
  · linarith
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), max_le_iff]
    constructor <;> linarith

/-- For two far requests the closed middle of the chord fits strictly. -/
theorem middle (a b x y s t : ℝ)
    (hx : a-x ≤ s) (hy : y-b ≤ t)
    (hxy : x < y) (hfar : 1000 * max s t < y-x) :
    a < (y+x)/2 - (99/100)*(y-x)/2 ∧
      (y+x)/2 + (99/100)*(y-x)/2 < b := by
  constructor <;> linarith [le_max_left s t, le_max_right s t]

/-- A witness closer than allowed by the other witness is impossible. -/
theorem collision (a b s t c : ℝ) (hc : 0 < c) (h : s ≤ t)
    (hp : 0 < t) (hsep : t/2 ≤ b-a)
    (hlarge : c*(b-a) ≤ c/4*s) : False := by
  nlinarith [mul_nonneg hc.le (show 0 ≤ t-s by linarith)]

/-- Primitive balancing on the grid of children. -/
theorem choose_bit (e x : ℝ) (he : |e| ≤ 1) (hx : 0 ≤ x) (hy : x ≤ 1) :
    ∃ b : ℝ, (b = 0 ∨ b = 1) ∧ |e+b-x| ≤ 1 := by
  rw [abs_le] at he
  rcases le_total e 0 with h|h
  · refine ⟨1, Or.inr rfl, ?_⟩
    rw [abs_le]
    constructor <;> linarith
  · refine ⟨0, Or.inl rfl, ?_⟩
    rw [abs_le]
    constructor <;> linarith

/-- At either rounding endpoint the competing errors have opposite signs. -/
theorem choose_step (e a b L : ℝ) (he : |e| ≤ L)
    (ha : -L ≤ a) (ha' : a ≤ 0) (hb : 0 ≤ b) (hb' : b ≤ L) :
    |e+a| ≤ L ∨ |e+b| ≤ L := by
  rw [abs_le] at he
  rcases le_total e 0 with h|h
  · right
    rw [abs_le]
    constructor <;> linarith
  · left
    rw [abs_le]
    constructor <;> linarith

/-- A dilation-invariant finite law cannot charge a positive annulus.
Here p is the common probability of its mutually disjoint translates. -/
theorem zero_annulus (p : ℝ) (hp : 0 ≤ p)
    (h : ∀ n : ℕ, n * p ≤ 1) : p = 0 := by
  by_contra h0
  have hpos : 0 < p := lt_of_le_of_ne hp (Ne.symm h0)
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / p)
  exact (not_lt.mpr (h n)) ((div_lt_iff₀ hpos).mp hn)

/-- Telescoping of the physical mass budget. -/
theorem log_budget (m : ℕ → ℝ) (n : ℕ) (hm : ∀ i, 0 < m i) :
    ∑ i ∈ Finset.range n, log (m i / m (i+1)) = log (m 0) - log (m n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, log_div (hm n).ne' (hm (n+1)).ne']
    ring

/-- The last excursion pays the uncharged terms only once. -/
theorem excursion (Y : ℕ → ℝ) (N : ℕ) (threshold step budget : ℝ)
    (hstep : 0 ≤ step)
    (h0 : Y 0 ≤ threshold)
    (hj : ∀ i < N, Y (i+1) ≤ Y i + step)
    (hs : ∀ a ≤ N, (∀ i, a ≤ i → i < N → threshold < Y i) →
        Y N - Y a ≤ budget) :
    Y N ≤ threshold + step + budget := by
  have aux : ∀ k : ℕ, k ≤ N →
      (∀ i, k ≤ i → i < N → threshold < Y i) →
      Y N ≤ threshold + step + budget := by
    intro k
    induction k with
    | zero =>
      intro h pos
      linarith [hs 0 h pos]
    | succ k ih =>
      intro h pos
      rcases le_or_gt (Y k) threshold with hk|hk
      · linarith [hj k h, hs (k+1) h pos]
      · apply ih (by omega)
        intro i h1 h2
        rcases eq_or_lt_of_le h1 with eq|lt
        · exact eq ▸ hk
        · exact pos i lt h2
  apply aux N le_rfl
  intro i h1 h2
  omega

/-- Passing from the two signed estimates to the range entering the cost. -/
theorem range_bound (a b T E : ℝ) (ha : a ≤ T+E) (hb : -E ≤ b) :
    1+(a-b)/2 ≤ T/2 + E + 1 := by
  linarith

end PQSP.Angles
