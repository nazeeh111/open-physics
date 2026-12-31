import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite arrays for the thermal endpoint argument. We use unnormalized
sums. The same estimates apply with the partition factor absorbed in b
and u jointly. No level spacing or absence of degeneracy is assumed. -/

namespace YangMills.Thermal
noncomputable section
open Finset Real

/-- A single signed contribution, which may be negative only if 0 < x < m. -/
def poly (h m x : ℝ) := (1 - exp (-h*x)) * (exp (-h*m) - exp (-h*x))

lemma penalty {h m x : ℝ} (hh : 0 ≤ h) (hx : 0 ≤ x) :
    -(poly h m x) ≤ h * x := by
  have hi : exp (-h*x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hs : 1 - exp (-h*x) ≤ h*x := by linarith [Real.add_one_le_exp (-h*x)]
  have ha : exp (-h*x) - exp (-h*m) ≤ 1 := by linarith [Real.exp_pos (-h*m)]
  have hu : 0 ≤ 1 - exp (-h*x) := sub_nonneg.mpr hi
  unfold poly
  rw [← mul_neg, neg_sub]
  exact (mul_le_of_le_one_right hu ha).trans hs

lemma outside {h m x : ℝ} (hh : 0 ≤ h) (hm : 0 ≤ m) (bad : x ≤ 0 ∨ m ≤ x) :
    0 ≤ poly h m x := by
  unfold poly
  rcases bad with h | h
  · apply mul_nonneg_of_nonpos_of_nonpos
    · exact sub_nonpos.mpr (Real.one_le_exp_iff.mpr (by nlinarith))
    · exact sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith))
  · apply mul_nonneg
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    · exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))

/-- The first argument is half the period. Energies are zero-shift independent. -/
def weight (T s a b : ℝ) := exp (-T*a) * exp (-s*(b-a))

lemma endpoint {T s h m : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s)
    (hh : 0 ≤ h) (hm : 0 ≤ m) (a b c : ℝ) :
    -(weight T s a b * poly h m (b-a)) ≤
      h * (exp (-T*a) * |a-c| + exp (T*m) * (exp (-T*b) * |b-c|)) := by
  have hw : 0 ≤ weight T s a b := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  by_cases hbc : b-a ≤ 0 ∨ m ≤ b-a
  · exact le_trans (neg_nonpos.mpr (mul_nonneg hw (outside hh hm hbc))) (by positivity)
  push_neg at hbc
  have h1 : weight T s a b ≤ exp (-T*a) := by
    apply mul_le_of_le_one_right (Real.exp_pos _).le
    exact Real.exp_le_one_iff.mpr (by nlinarith [hbc.1])
  have h2 : weight T s a b ≤ exp (T*m) * exp (-T*b) := by
    rw [← Real.exp_add]
    exact h1.trans (Real.exp_le_exp.mpr (by nlinarith [hbc.2]))
  have h3 : b-a ≤ |a-c| + |b-c| := by linarith [neg_le_abs (a-c), le_abs_self (b-c)]
  rw [← mul_neg]
  calc
    _ ≤ weight T s a b * (h * (b-a)) :=
      mul_le_mul_of_nonneg_left (penalty (m := m) hh hbc.1.le) hw
    _ = h * (weight T s a b * (b-a)) := by ring
    _ ≤ h * (weight T s a b * |a-c| + weight T s a b * |b-c|) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hw) hh
    _ ≤ _ := by
      rw [← mul_assoc (exp (T*m))]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))) hh

variable {I : Type*} [Fintype I]

def reading (E : I → ℝ) (b : I → I → ℝ) (T s : ℝ) :=
  ∑ i, ∑ j, b i j * weight T s (E i) (E j)

def rows (b : I → I → ℝ) (i : I) := ∑ j, b i j
def cols (b : I → I → ℝ) (j : I) := ∑ i, b i j

def dev (E : I → ℝ) (T c : ℝ) (i : I) := exp (-T*E i) * |E i-c|

def spread (E : I → ℝ) (T c : ℝ) := ∑ i, (dev E T c i)^2

lemma reading_eq (E : I → ℝ) (b : I → I → ℝ) (T s h m : ℝ) :
    exp (-h*m) * reading E b T s + reading E b T (s+2*h)
      - (1+exp (-h*m)) * reading E b T (s+h) =
    ∑ i, ∑ j, b i j * (weight T s (E i) (E j) * poly h m (E j-E i)) := by
  have hs (a c : ℝ) : weight T (s+h) a c =
      weight T s a c * exp (-h*(c-a)) := by
    unfold weight
    simp only [← Real.exp_add]
    congr 1
    ring
  have hs' (a c : ℝ) : weight T (s+2*h) a c =
      weight T s a c * exp (-h*(c-a)) * exp (-h*(c-a)) := by
    unfold weight
    simp only [← Real.exp_add]
    congr 1
    ring
  unfold reading
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs', hs, poly]
  ring

private lemma cs (f g : I → ℝ) {M : ℝ} (h : (∑ i, f i ^ 2) ≤ M) :
    ∑ i, f i * g i ≤ Real.sqrt (M * ∑ i, g i ^ 2) := by
  have hi := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hu := hi.trans (mul_le_mul_of_nonneg_right h
    (Finset.sum_nonneg (fun i _ => sq_nonneg (g i))))
  exact (le_abs_self _).trans (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hu)

/-- A finite thermal array bound for the actual signed combination, including
both directions of the transition and all equal energies. -/
theorem finite_three (E : I → ℝ) (b : I → I → ℝ) {T s h m M : ℝ} (c : ℝ)
    (hn : ∀ i j, 0 ≤ b i j)
    (hT : 0 ≤ T) (hs : 0 ≤ s) (hh : 0 ≤ h) (hm : 0 ≤ m)
    (hr : (∑ i, rows b i ^ 2) ≤ M)
    (hc : (∑ j, cols b j ^ 2) ≤ M) :
    -(h * (1+exp (T*m)) * Real.sqrt (M * spread E T c)) ≤
       exp (-h*m) * reading E b T s + reading E b T (s+2*h)
         - (1+exp (-h*m)) * reading E b T (s+h) := by
  rw [reading_eq, neg_le]
  have point (i j : I) :
      -(b i j * (weight T s (E i) (E j) * poly h m (E j-E i))) ≤
        h * (b i j * dev E T c i + exp (T*m) * (b i j * dev E T c j)) := by
    rw [← mul_neg]
    apply le_trans (mul_le_mul_of_nonneg_left (endpoint hT hs hh hm (E i) (E j) c) (hn i j))
    unfold dev
    exact le_of_eq (by ring)
  have tot := Finset.sum_le_sum (s := univ) fun i _ =>
    Finset.sum_le_sum (s := univ) fun j _ => point i j
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at tot
  have ho : (∑ i, ∑ j, b i j * dev E T c i) = ∑ i, rows b i * dev E T c i := by
    simp only [rows, Finset.sum_mul]
  have hd : (∑ i, ∑ j, b i j * dev E T c j) = ∑ j, cols b j * dev E T c j := by
    rw [Finset.sum_comm]
    simp only [cols, Finset.sum_mul]
  rw [ho, hd] at tot
  refine tot.trans ?_
  rw [mul_assoc h (1+exp (T*m)), add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (cs _ _ hr)
    (mul_le_mul_of_nonneg_left (cs _ _ hc) (Real.exp_pos _).le)) hh

end
end YangMills.Thermal
