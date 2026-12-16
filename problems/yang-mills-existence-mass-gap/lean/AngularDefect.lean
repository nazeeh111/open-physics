import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Algebraic and scalar estimates in "Translations and rotations generated
by a symmetric stress tensor". The matrix-to-prefix estimate and the
Fock space realization are analytic inputs. Index r of the positive
gaps in the paper corresponds to i+1 here.
-/
noncomputable section
namespace AngularDefect
open Finset

def potential {ι : Type*} (S : ι → ι → ι → ℝ) (a b c : ι) : ℝ :=
  (S a b c + S b c a - S c a b) / 2

theorem symmetries {ι : Type*} (S : ι → ι → ι → ℝ)
    (anti : ∀ a b c, S a b c = -S a c b) (a b c : ι) :
    potential S a b c = -potential S b a c ∧
    potential S a b c - potential S a c b = S a b c ∧
    -potential S b a c + potential S c a b = S a b c := by
  unfold potential
  exact ⟨by linarith only [anti a b c, anti b c a, anti c a b],
         by linarith only [anti a b c, anti b c a, anti c a b],
         by linarith only [anti a b c, anti b c a, anti c a b]⟩

theorem weighted_prefix (b c : ℕ → ℝ) (C : ℝ) (n : ℕ)
    (hb : ∀ r ≤ n, ∑ i ∈ range r, b i ≤ C * r)
    (hc : ∀ i, 0 ≤ c i) (dec : ∀ i, c (i+1) ≤ c i) :
    ∑ i ∈ range n, c i * b i ≤ C * ∑ i ∈ range n, c i := by
  have aux (r : ℕ) (hr : r ≤ n) :
      (∑ i ∈ range r, c i * b i) + c r * (C * r - ∑ i ∈ range r, b i)
      ≤ C * ∑ i ∈ range r, c i := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hprev := ih (Nat.le_of_succ_le hr)
      have hnext := mul_le_mul_of_nonpos_right (dec r)
        (sub_nonpos.mpr (hb (r+1) hr))
      rw [sum_range_succ, Nat.cast_succ] at hnext
      rw [sum_range_succ, sum_range_succ, sum_range_succ, Nat.cast_succ]
      linarith only [hprev,hnext]
  exact (le_add_of_nonneg_right (mul_nonneg (hc n)
    (sub_nonneg.mpr (hb _ le_rfl)))).trans (aux n le_rfl)

def weight (i : ℕ) : ℝ := 1 / Real.sqrt ((i:ℝ)+1)

lemma weight_nonneg (i : ℕ) : 0 ≤ weight i := by
  unfold weight
  positivity

lemma weight_dec (i : ℕ) : weight (i+1) ≤ weight i := by
  unfold weight
  exact one_div_le_one_div_of_le (by positivity)
    (Real.sqrt_le_sqrt (by rw [Nat.cast_succ]; linarith))

lemma weight_sum (n : ℕ) : ∑ i ∈ range n, weight i ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)
    have h0 := Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
    have step : weight n ≤ 2 * (Real.sqrt (↑n+1) - Real.sqrt n) := by
      unfold weight
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [h0,h1,sq_nonneg (Real.sqrt (↑n+1)-Real.sqrt n)]
    rw [sum_range_succ, Nat.cast_succ]
    linarith only [ih, step]

/-- The scalar conclusion from the partial trace defects through the
first crossing. Put q_i=√(max(δ-U_i,0)), x_i=q_i u_{i+1}. -/
theorem gap_cube (q u : ℕ → ℝ) (D : ℝ) (n : ℕ)
    (hq : ∀ i, 0 ≤ q i) (hend : q n = 0)
    (jump : ∀ i < n, q i ^ 2 - q (i+1) ^ 2 ≤ u i)
    (bound : ∀ R ≤ n, ∑ i ∈ range R, ((i:ℝ)+1) * (q i * u i)^2 ≤
        2 * D^2 * R) :
    (q 0 ^ 2)^3 ≤ 18 * n * D^2 := by
  let b := fun i : ℕ => ((i:ℝ)+1) * (q i * u i)^2
  let x := fun i : ℕ => q i * u i
  have lower (r : ℕ) (hr : r ≤ n) :
      2 * ((q 0)^3 - (q r)^3) ≤ 3 * ∑ i ∈ range r, x i := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ]
      have p := ih (Nat.le_of_succ_le hr)
      have t := mul_le_mul_of_nonneg_left (jump r hr) (hq r)
      have g := mul_nonneg (sq_nonneg (q r - q (r+1)))
        (add_nonneg (hq r) (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (hq (r+1))))
      simp only [x] at *
      linarith only [t,g,p]
  have ident (i : ℕ) (_ : i ∈ range n) :
      x i ^ 2 = weight i * (weight i * b i) := by
    have wt : weight i * weight i * ((i:ℝ)+1) = 1 := by
      unfold weight
      rw [← sq, div_pow, Real.sq_sqrt (by positivity), one_pow]
      exact div_mul_cancel₀ _ (by positivity)
    calc
      _ = (weight i * weight i * ((i:ℝ)+1)) * (x i ^ 2) := by rw [wt, one_mul]
      _ = _ := by dsimp [x,b]; ring
  have upper := sum_sq_le_sum_mul_sum_of_sq_eq_mul (range n)
    (fun i _ => weight_nonneg i)
    (fun i _ => mul_nonneg (weight_nonneg i) (show 0 ≤ b i by unfold b; positivity))
    ident
  have total := weighted_prefix b weight (2 * D^2) n bound weight_nonneg weight_dec
  have hs : 0 ≤ ∑ i ∈ range n, weight i :=
    Finset.sum_nonneg fun i _ => weight_nonneg i
  have mid : (∑ i ∈ range n, x i)^2 ≤ 8 * D^2 * n := by
    calc
      _ ≤ _ := upper
      _ ≤ _ := mul_le_mul_of_nonneg_left total hs
      _ = (2 * D^2) * (∑ i ∈ range n, weight i)^2 := by ring
      _ ≤ (2 * D^2) * (2 * Real.sqrt n)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs (weight_sum n) 2) (by positivity)
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hl := lower n le_rfl
  rw [hend, zero_pow (by decide : 3 ≠ 0), sub_zero] at hl
  have hq0 := hq 0
  have hf := pow_le_pow_left₀ (by positivity) hl 2
  linarith only [mid,hf]


/-- Optimizing the estimate from the approximate rotation system.
The hypothesis is the quarter-circle inequality in homogeneous
coordinates, including endpoints. -/
theorem spread (M D b : ℝ) (hD : 0 ≤ D)
    (bound : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
        u * (M-D) + v * D ≤ (b+D) * Real.sqrt (u^2 + v^2)) :
    M ≤ D + Real.sqrt (b*(b+2*D)) := by
  by_cases h : M ≤ D
  · exact h.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hm : 0 < M-D := sub_pos.mpr (lt_of_not_ge h)
  let x := (M-D)^2 + D^2
  have hx : 0 < x := by unfold x; positivity
  have h1 : x ≤ (b+D) * Real.sqrt x := by
    simpa only [x, sq] using bound (M-D) D hm.le hD
  have h2 : Real.sqrt x ≤ b+D := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos_of_pos hx)
    rw [← sq, Real.sq_sqrt hx.le]
    exact h1
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  rw [Real.sq_sqrt hx.le] at h3
  unfold x at h3
  have h4 : (M-D)^2 ≤ b*(b+2*D) := by linarith only [h3]
  have h5 := Real.sqrt_le_sqrt h4
  rw [Real.sqrt_sq hm.le] at h5
  linarith only [h5]

#print axioms symmetries
#print axioms weighted_prefix
#print axioms weight_sum
#print axioms gap_cube
#print axioms spread

end AngularDefect

#print axioms AngularDefect.weight_dec
#print axioms AngularDefect.weight_nonneg
