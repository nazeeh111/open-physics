import PQSP.Orbit

/-! Finite parts of the bounds for prescribed Chebyshev degrees.
Analytic estimates and the modular information on the two tilted drops
are hypotheses. The final two lemmas apply to arbitrary sample matrices. -/

noncomputable section
namespace PQSP.Mismatch
open Finset

/-- A tilted drop cannot be slightly negative if the modular gap is larger. -/
theorem positive_drop {x g : ℝ} (gpos : 0 < g) (close : -g/2 ≤ x)
    (gap : g ≤ |x|) : g ≤ x := by
  rcases le_total 0 x with hx|hx
  · rwa [abs_of_nonneg hx] at gap
  · rw [abs_of_nonpos hx] at gap
    linarith

/-- At aligned upper and lower contacts both sums reduce to the same
curvature modulo one. The two integer parts have opposite strict signs. -/
theorem contact (a b c d g h : ℝ) (m n : ℤ) (gp : 0 < g)
    (hp : 0 ≤ h) (hs : h < 2*g)
    (pa : -g/2 ≤ a) (pb : -g/2 ≤ b) (pc : c ≤ g/2) (pd : d ≤ g/2)
    (qa : g ≤ |a|) (qb : g ≤ |b|) (qc : g ≤ |c|) (qd : g ≤ |d|)
    (top : a+b = m+h) (bot : c+d = n+h) :
    2 ≤ (a+b) - (c+d) := by
  have ca := positive_drop gp pa qa
  have cb := positive_drop gp pb qb
  have cc := positive_drop (x := -c) gp (by linarith) (by rwa [abs_neg])
  have cd := positive_drop (x := -d) gp (by linarith) (by rwa [abs_neg])
  have mpos : (0:ℝ) < m := by linarith
  have nneg : (n:ℝ) < 0 := by linarith
  have mp : (0:ℤ) < m := by exact_mod_cast mpos
  have nn : n < (0:ℤ) := by exact_mod_cast nneg
  have mn : (2:ℝ) ≤ (m:ℝ) - (n:ℝ) := by
    exact_mod_cast (show 2 ≤ m-n by omega)
  linarith

/-- The quadratic remainders for the sector test, scaled by its radius B.
This also covers a crossing of the edge of the selected sector. -/
theorem sector (B v t : ℝ) (vpos : 0 < v) (small : v ≤ B) (bound : |t| ≤ 2*B) :
    v^2 * (t-v)^2 ≤ 9*B^2 * ((max t 0)^2 - v^2 - 2*v*(t-v)) := by
  rcases le_total 0 t with good|bad
  · rw [max_eq_left good]
    have sq : v^2 ≤ 9*B^2 := by nlinarith
    convert mul_le_mul_of_nonneg_right sq (sq_nonneg (t-v)) using 1
    ring
  · rw [max_eq_right bad]
    have dist : (t-v)^2 ≤ 9*B^2 := by
      nlinarith [mul_nonneg (show 0 ≤ 3*B+(t-v) by linarith [(abs_le.mp bound).1])
        (show 0 ≤ 3*B-(t-v) by linarith)]
    calc
      _ ≤ v^2*(9*B^2) := mul_le_mul_of_nonneg_left dist (sq_nonneg _)
      _ = 9*B^2*v^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- A block with slack of a full integer unit absorbs one unit of residual. -/
theorem repair (a b n : ℤ) (span : |n| ≤ b) (step : |a| ≤ 1)
    (opposite : n*a < 0) : |n+a| ≤ b-1 := by
  rw [abs_le] at span step ⊢
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  rcases ha with rfl|rfl|rfl <;> simp at opposite <;> omega

/-- A row mixing the two neighboring inequalities excludes a repeated
negative sign from every split below the stated log-price threshold. -/
theorem adjacent (osc d q j : ℝ) (pos : 0 ≤ osc) (ds : 0 ≤ d)
    (main : q ≤ 526/1000) (side : j ≤ -180/1000)
    (eqn : 1 + 5*d/3 ≤ (q+2*j/3)*osc) :
    500/203 ≤ osc := by
  have diag : q+2*j/3 ≤ 203/500 := by linarith
  linarith [mul_le_mul_of_nonneg_right diag pos]

variable {ι κ : Type*}

/-- A zero-sum test of any real row on samples of range at most W. -/
theorem test (I : Finset ι) (v z : ι → ℝ) (c W : ℝ)
    (sumzero : ∑ i ∈ I, v i = 0)
    (samp : ∀ i ∈ I, |z i - c| ≤ W/2) :
    |∑ i ∈ I, v i * z i| ≤ (∑ i ∈ I, |v i|) * W / 2 := by
  have eq : ∑ i ∈ I, v i * (z i-c) = ∑ i ∈ I, v i*z i := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sumzero, zero_mul, sub_zero]
  rw [← eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ I, |v i| * (W/2) := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (samp i hi) (abs_nonneg _)
    _ = _ := by rw [← sum_mul]; ring

/-- Projecting a prefix of known coefficients does not require exact
annihilation of the suffix. Its effect is paid for with absolute values. -/
theorem project (I : Finset ι) (J : Finset κ) (x : ι → ℝ)
    (v : κ → ι → ℝ) (a near err : κ → ℝ) (c W : ℝ)
    (zero : ∀ j ∈ J, ∑ i ∈ I, v j i = 0)
    (samples : ∀ i ∈ I, |x i - c| ≤ W/2)
    (rem : ∀ j ∈ J, |near j - ∑ i ∈ I, v j i*x i| ≤ err j) :
    |∑ j ∈ J, a j * near j| ≤
      (∑ i ∈ I, |∑ j ∈ J, a j * v j i|) * W / 2 + ∑ j ∈ J, |a j| * err j := by
  let b := fun i => ∑ j ∈ J, a j * v j i
  have bzero : ∑ i ∈ I, b i = 0 := by
    unfold b
    rw [sum_comm]
    apply sum_eq_zero
    intro j hj
    rw [← mul_sum, zero j hj, mul_zero]
  have h := test I b x c W bzero samples
  let tail := fun j => near j - ∑ i ∈ I, v j i*x i
  have eq : ∑ j ∈ J, a j * near j =
      (∑ i ∈ I, b i*x i) + ∑ j ∈ J, a j * tail j := by
    unfold b tail
    simp only [sum_mul, mul_sub, mul_sum, mul_assoc]
    rw [sum_comm (s := I) (t := J), sum_sub_distrib]
    ring
  rw [eq]
  apply (abs_add_le _ _).trans
  refine add_le_add h ((abs_sum_le_sum_abs _ _).trans ?_)
  apply sum_le_sum
  intro j hj
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (rem j hj) (abs_nonneg _)

/-- Enclosing a power interval by two comparisons. Here the index
counts increments of two copies, so antitonicity holds on this domain. -/
theorem block (f g : ℕ → ℝ) (hf : Antitone f) (hg : Antitone g)
    (l r n : ℕ) (left : l ≤ n) (right : n ≤ r) (gap : f l < g r) :
    f n < g n :=
  (hf left).trans_lt (gap.trans_le (hg right))

/-- The winning tail needs only one uniform grid floor. -/
theorem final_interval (f g : ℕ → ℝ) (hf : Antitone f)
    (a : ℝ) (lower : ∀ n, a ≤ g n) (l n : ℕ) (left : l ≤ n)
    (gap : f l < a) : f n < g n :=
  (hf left).trans_lt (gap.trans_le (lower n))

/-- The sign of the measured gap at the two adjacent odd powers,
in units of 10⁻¹², is independent of the unknown last digits. -/
theorem transition (a b c d : ℝ)
    (a1 : a ≤ 3532373754885) (b1 : 3532374263562 ≤ b)
    (c1 : 3532373564010 ≤ c) (d1 : d ≤ 3532373358432) :
    a < b ∧ d < c := by
  constructor <;> linarith

end PQSP.Mismatch
