import CQC.Radial
import Mathlib.Tactic.LinearCombination

/-!
Real inequalities from "Complementary correlations from the qutrit marginal".
Both orientations in the normalized conditional-law argument are used at once.
-/

noncomputable section
namespace CQC.Marginal

/-- Parameters for the comparison of the two conditional ensembles. -/
structure Admissible (e k m : ℝ) : Prop where
  epos : 0 ≤ e
  kpos : 0 ≤ k
  mpos : 0 ≤ m
  ecap : e ≤ 1
  base : 0 < 1 - e - k*e*m
  cost : 2*e < (1 - e - k*e*m)^2
  slope : 2*k*e*m ≤ (1-e)^2

theorem uniform_row : Admissible (3/20) (4/5) (9/4) := by
  constructor <;> norm_num

theorem angle_row : Admissible (3/25) (7/6) (8/3) := by
  constructor <;> norm_num

/-- After adding the two oriented inequalities the square gap is
strictly positive, including on the boundary L=0. -/
theorem separation {e k m S L : ℝ} (a : Admissible e k m)
    (hs : 0 < S) (hl : 0 ≤ L) :
    2*e*S^2+2*e*k*(1+e)*m*S*L <
      ((1-e-k*e*m)*S+(1-e)*L)^2 := by
  have h₀ := mul_pos (sub_pos.mpr a.cost) (sq_pos_of_pos hs)
  have h₁ := mul_nonneg (sub_nonneg.mpr a.slope) (mul_nonneg hs.le hl)
  linarith only [h₀,h₁,sq_nonneg ((1-e)*L)]

/-- The two residual tests at a single supporting plane. r and s bound
the weighted pairings from Cauchy--Schwarz in the two orientations. -/
structure Tests (e k p q b c r s : ℝ) : Prop where
  ppos : 0 < p
  qpos : 0 < q
  bpos : 0 ≤ b
  cpos : 0 ≤ c
  first : (1+c)*q ≤ (1+b)*e*p + k*e*p*q + r
  second : (1+b)*p ≤ (1+c)*e*q + k*e*p*q + s
  first_sq : r^2 ≤ 2*e*p*q*(1+k*(b*e*p+c*q))
  second_sq : s^2 ≤ 2*e*p*q*(1+k*(b*p+c*e*q))

theorem paired {e k m p q b c r s : ℝ} (a : Admissible e k m)
    (u : Tests e k p q b c r s) : m < max p q := by
  by_contra! h
  obtain ⟨hp,hq⟩ := max_le_iff.mp h
  have hs : 0 < p+q := add_pos u.ppos u.qpos
  have hl : 0 ≤ b*p+c*q :=
    add_nonneg (mul_nonneg u.bpos u.ppos.le) (mul_nonneg u.cpos u.qpos.le)
  have he := a.epos
  have hk := a.kpos
  have h₁ : 2*p*q ≤ m*(p+q) := by
    linarith only [mul_le_mul_of_nonneg_right hp u.qpos.le,
      mul_le_mul_of_nonneg_right hq u.ppos.le]
  have h₂ : 4*p*q ≤ (p+q)^2 := by linarith only [sq_nonneg (p-q)]
  have ha : 0 ≤ (1-e-k*e*m)*(p+q)+(1-e)*(b*p+c*q) :=
    add_nonneg (mul_nonneg a.base.le hs.le) (mul_nonneg (sub_nonneg.mpr a.ecap) hl)
  have hb : (1-e-k*e*m)*(p+q)+(1-e)*(b*p+c*q) ≤ r+s := by
    linarith only [u.first,u.second,mul_le_mul_of_nonneg_left h₁ (mul_nonneg hk he)]
  have hc : (r+s)^2 ≤ 2*e*(p+q)^2+2*e*k*(1+e)*m*(p+q)*(b*p+c*q) := by
    have hn : 0 ≤ e*k*(1+e)*(b*p+c*q) :=
      mul_nonneg (mul_nonneg (mul_nonneg he hk) (by linarith only [he])) hl
    linarith only [u.first_sq,u.second_sq,sq_nonneg (r-s),
      mul_le_mul_of_nonneg_left h₁ hn,mul_le_mul_of_nonneg_left h₂ he]
  exact not_le_of_gt (separation a hs hl) ((pow_le_pow_left₀ ha hb 2).trans hc)

theorem uniform_cut {p q b c r s : ℝ}
    (u : Tests (3/20) (4/5) p q b c r s) : 9/4 < max p q :=
  paired uniform_row u

theorem angle_cut {p q b c r s : ℝ}
    (u : Tests (3/25) (7/6) p q b c r s) : 8/3 < max p q :=
  paired angle_row u

/-- Larger positive and negative parts force a lower bound on the
conditional absolute first moment. -/
theorem abs_moment {m q w P N : ℝ} (hm : 0 ≤ m)
    (h : 1+q^2 ≤ P+N) (hp : m*P ≤ ((w+1)/2)^2)
    (hn : m*N ≤ ((w-1)/2)^2) :
    2*m*(1+q^2)-1 ≤ w^2 := by
  linarith only [mul_le_mul_of_nonneg_left h hm,hp,hn]

/-- Sufficient exact comparison at a profile endpoint without extracting
any numerical square root. -/
theorem endpoint {A B t a b : ℝ}
    (h : 0 < A-1-t^2*B) (h₂ : 4*t^2*B < (A-1-t^2*B)^2)
    (ha : a^2=A) (hb : b^2=B) (ha₀ : 0 ≤ a) :
    1+t*b < a := by
  have u : 2*t*b < A-1-t^2*B := by
    by_contra! hx
    have hh := pow_le_pow_left₀ h.le hx 2
    linarith only [hh,h₂,congrArg (fun r : ℝ => 4*t^2*r) hb]
  by_contra! hw
  have hw₂ := pow_le_pow_left₀ ha₀ hw 2
  linarith only [hw₂,u,ha,congrArg (fun r : ℝ => t^2*r) hb]

/-- Scalar square completion for the unmeasured qubit coordinate. -/
theorem imaginary (a b c : ℝ) (h : c^2 ≤ 4/3) :
    (a+c*b)^2+b^2 ≤ 3*(a^2+b^2) := by
  linarith only [sq_nonneg (2*a-c*b),mul_le_mul_of_nonneg_right h (sq_nonneg b)]

theorem imaginary_coefficient : (8/7:ℝ)^2*(1+1/49) ≤ 4/3 := by
  norm_num

theorem cutoff (a b x z : ℝ) (hx : 0 < x) (hz : 0 < z)
    (ha : 8*x < a) (hb : 8*z < b) : 64*x*z < a*b := by
  have hp : 0 < a := by linarith
  linarith only [mul_lt_mul_of_pos_right ha hz,mul_lt_mul_of_pos_left hb hp]

theorem close (a b x z u : ℝ) (hx : 0 < x) (hz : 0 < z)
    (ha : 8*x < a) (hb : 8*z < b)
    (hm : u^2 ≤ 18*(36/100*x^2*z^2/2))
    (hl : 6/100*a*b-135/100*x*z ≤ u) : False := by
  have hu : 18/10*x*z < u := by
    linear_combination (6/100)*cutoff a b x z hx hz ha hb + hl + (69/100)*mul_pos hx hz
  have ht : 0 < 18/10*x*z := by positivity
  linarith only [pow_lt_pow_left₀ hu ht.le (by decide : (2:ℕ) ≠ 0),hm]

end CQC.Marginal
