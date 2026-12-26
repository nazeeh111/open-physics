import PQSP.Moments

/-! Two-copy filter at a common cap of two.  The serial comparison allows
twice the charge in polynomial degree.  Use p = q = 1 for amplitude,
and p = sqrt 3, q = sqrt 2 for the square root of weighted cost. -/

noncomputable section
namespace PQSP.Joint
open Polynomial Finset
open PQSP.Serial (part part_bounds)

def L (p : ℝ) (f : ℝ → ℝ) : ℝ :=
    (8575/9216 + 441775/27648*p) * part f (1/5) +
    (-175/144 - 359675/12096*p) * part f (2/5) +
    (-475/43008 + 48475/2048*p) * part f (3/5) +
    (6775/4032 - 86975/10368*p) * part f (4/5) +
    (-77/2048 + 1402375/1161216*p) * part f 1

def price (p q : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 1 else if d = 1 then q else p

def word (a b : ℕ) (x : ℝ) : ℝ :=
  x^(2*a+1) * (2*x^2-1)^(2*b)

def Allowed (d : ℕ) (f : ℝ → ℝ) : Prop :=
  (∃ P : ℝ[X], f = P.eval ∧ P.natDegree ≤ 2*d ∧
    (∀ x : ℝ, |x| ≤ 1 → |P.eval x| ≤ 1)) ∨
  (∃ a b : ℕ, a+2*b ≤ 2*d ∧ (0 < b → d = 2) ∧ f = word a b)

set_option maxHeartbeats 5000000 in
lemma serial (p q : ℝ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (d : ℕ) (hd : d ≤ 2) (P : ℝ[X]) (deg : P.natDegree ≤ 2*d)
    (h : ∀ x : ℝ, |x| ≤ 1 → |P.eval x| ≤ 1) :
    |L p P.eval| ≤ price p q d := by
  obtain ⟨l,u⟩ := part_bounds h 1 (by norm_num)
  by_cases h2 : d = 2
  · have eq : L p P.eval = (p+2)/3 * part P.eval 1 +
        2*(1-p)/3 * part P.eval (1/2) := by
      rw [P.as_sum_range' 5 (by omega)]
      simp only [L, part, sum_range_succ, sum_range_zero, eval_add, eval_zero, eval_monomial]
      ring
    rw [eq, h2, show price p q 2 = p by simp [price]]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (p+2)/3 by linarith),
        abs_of_nonpos (show 2*(1-p)/3 ≤ 0 by linarith)]
    have one := abs_le.mpr (And.intro l u)
    have half := abs_le.mpr (part_bounds h (1/2) (by rw [abs_le]; norm_num))
    nlinarith [mul_le_mul_of_nonneg_left one (show 0 ≤ (p+2)/3 by linarith),
      mul_le_mul_of_nonneg_left half (show 0 ≤ -(2*(1-p)/3) by linarith)]
  have eq : L p P.eval = part P.eval 1 := by
    rw [P.as_sum_range' 3 (by omega)]
    simp only [L, part, sum_range_succ, sum_range_zero, eval_add, eval_zero, eval_monomial]
    ring
  rw [eq]
  refine (abs_le.mpr (And.intro l u)).trans ?_
  unfold price
  split_ifs <;> linarith

set_option maxHeartbeats 7000000 in
lemma atom (p q : ℝ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hq' : 3 + p ≤ 4*q) (d : ℕ) (hd : d ≤ 2) (f : ℝ → ℝ)
    (h : Allowed d f) : |L p f| ≤ price p q d := by
  rcases h with ⟨P,rfl,deg,h⟩ | ⟨a,b,hab,hd',rfl⟩
  · exact serial p q hp hq d hd P deg h
  have hb : b ≤ 2 := by omega
  have ha : a ≤ 4 := by omega
  interval_cases d <;> interval_cases b <;> interval_cases a <;>
    first | omega | (norm_num [price, word, L, part]; apply abs_le.mpr; constructor <;> linarith)

lemma mix {ι : Type*} [Fintype ι] (p : ℝ) (f : ι → ℝ → ℝ) (a : ι → ℝ) (c : ℝ) :
    L p (fun x => c + ∑ i, a i * f i x) = ∑ i, a i * L p (f i) := by
  simp only [L, part, add_sub_add_left_eq_sub, ← sum_sub_distrib,
    sum_div, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def filterResponse (t x : ℝ) : ℝ := x * (2*x^2-1+t)^4 / (1+t)^4

def lowerPrice (t p : ℝ) : ℝ :=
  (t^4+2*t^3+p*(1+8*t-6*t^2+2*t^3))/(1+t)^4

set_option maxHeartbeats 4000000 in
lemma filter_value (t p : ℝ) :
    L p (filterResponse t) = lowerPrice t p := by
  unfold filterResponse L part lowerPrice
  ring

/-- Every finite exact combination, including arbitrary free scalar offsets. -/
theorem lower {ι : Type*} [Fintype ι] (p q t : ℝ)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hq' : 3+p ≤ 4*q)
    (d : ι → ℕ) (f : ι → ℝ → ℝ) (a : ι → ℝ) (c : ℝ)
    (cap : ∀ i, d i ≤ 2) (atoms : ∀ i, Allowed (d i) (f i))
    (identity : ∀ x, filterResponse t x = c + ∑ i, a i * f i x) :
    lowerPrice t p ≤ ∑ i, |a i| * price p q (d i) := by
  rw [← filter_value, funext identity, mix]
  apply sum_le_sum
  intro i _
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (atom p q hp hq hq' _ (cap i) _ (atoms i))
    (abs_nonneg _)

/-- The matching polynomial identity, before dividing all five terms by
(1+t)^4. The degree-three contribution is allowed in the relaxation. -/
lemma expansion (t x : ℝ) :
    x * (2*x^2-1+t)^4 = (1-2*t)*word 0 2 x + 8*t*word 2 1 x +
      (6*t^2-2*t)*word 0 1 x + (t^4+2*t^3)*word 0 0 x + 2*t^3*(4*x^3-3*x) := by
  unfold word
  ring

end PQSP.Joint
