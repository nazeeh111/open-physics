import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite statements for *Finite-period corrections and vacuum thresholds*.
The moment representation, continuation, Wilson inputs and physical
identification in the article are separate hypotheses.
-/
noncomputable section
namespace PeriodicCorrections

/-- Doubled hyperbolic cosine gives a positive mixture of folded triples. -/
theorem triple {ι : Type*} [Fintype ι] (w z : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {a b c : ℝ} (ha : 0 < a)
    (wa : ∑ i, w i = a) (wb : ∑ i, w i * z i = b)
    (wc : ∑ i, w i * (2 * (z i)^2 - 1) = c) :
    2*b^2 ≤ a*(a+c) := by
  have h : 0 ≤ ∑ i, 2 * w i * (a*z i-b)^2 := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (mul_nonneg (by norm_num) (hw i)) (sq_nonneg _)
  have id : (∑ i, 2 * w i * (a*z i-b)^2) = a*(a*(a+c)-2*b^2) := by
    calc
      _ = ∑ i, (a^2 * (w i * (2*(z i)^2 - 1)) +
          (a^2 + 2*b^2) * w i - 4*a*b * (w i*z i)) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum, wa, wb, wc]
        ring
  rw [id] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h ha)

def defect (a b c : ℝ) := 2*b^2-a*(a+c)
def scale (a b c : ℝ) := 3*a+4*b+c

theorem perturbed (a b c t : ℝ) :
    defect (a+t) (b-t) (c+t) = defect a b c - t*scale a b c := by
  unfold defect scale
  ring

/-- The one-sided correction needed to reach the folded cone. -/
theorem lower {a b c x y z t : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t) (ha : 0 < a)
    (hb : a ≤ b) (hc : b ≤ c)
    (cone : 2*y^2 ≤ x*(x+z)) (A : x ≤ a+t) (B : b-t ≤ y)
    (C : z ≤ c+t) : defect a b c ≤ t*scale a b c := by
  by_cases small : t ≤ b
  · have u : (b-t)^2 ≤ y^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr B) (show 0 ≤ y+(b-t) by linarith)]
    have v : x*(x+z) ≤ (a+t)*(a+t+(c+t)) :=
      mul_le_mul A (by linarith) (by linarith) (by linarith)
    have h : defect (a+t) (b-t) (c+t) ≤ 0 := by unfold defect; linarith
    rw [perturbed] at h
    linarith
  · have h : b * scale a b c ≤ t * scale a b c :=
      mul_le_mul_of_nonneg_right (by linarith) (by unfold scale; linarith)
    unfold defect scale at *
    nlinarith [mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ c by linarith),
      mul_nonneg ha.le (show 0 ≤ a+b+c by linarith)]

/-- At positive defect the minimizing triple lies on a single ray. -/
theorem attainment {a b c t : ℝ} (ha : 0 < a) (hb : a ≤ b) (hc : b ≤ c)
    (eq : defect a b c = t*scale a b c) :
    a+t ≤ b-t ∧ 2*(b-t)^2 = (a+t)*(a+t+(c+t)) := by
  constructor
  · have h : 2*defect a b c ≤ (b-a)*scale a b c := by
      unfold defect scale
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) ha.le,
        mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ a+b by linarith),
        sq_nonneg (b-a)]
    rw [eq, ← mul_assoc] at h
    have hs : 0 < scale a b c := by unfold scale; linarith
    have := (mul_le_mul_iff_of_pos_right hs).mp h
    linarith
  · have h := perturbed a b c t
    rw [eq, sub_self] at h
    unfold defect at h
    linarith

theorem asymptotic_numerator (a u v : ℝ) :
    defect a (a+u) (a+u+v) = a*(3*u-v)+2*u^2 := by
  unfold defect
  ring

/-- Scalar separation from a lag displacement at one scale. -/
theorem gap_comparison {m d r α : ℝ} (hd : 0 < d)
    (b : α^2 ≤ r*d) (g : r ≤ m/2) : 2*α^2/d ≤ m := by
  rw [div_le_iff₀ hd]
  linarith [mul_le_mul_of_nonneg_right g hd.le]

/-- Positive real disc nodes and the sign of each interpolation factor. -/
theorem factor {r z : ℝ} (hr : 1/2 ≤ r) (hr' : r ≤ 1)
    (hz : -(1/3) ≤ z) (hz' : z ≤ 1/3) :
    0 ≤ (z+r)/(1+r*z) ∧ (z+r)/(1+r*z) ≤ 1-(1-r)/2 := by
  have hden : 0 < 1+r*z := by
    nlinarith [mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ z + 1/3 by linarith)]
  constructor
  · exact div_nonneg (by linarith) hden.le
  · rw [div_le_iff₀ hden]
    have h₁ : 1+r*z ≤ 4/3 := by
      nlinarith [mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ 1/3-z by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr')
      (show 0 ≤ 2*(1-z)-(1+r*z) by linarith)]

/-- The interpolation error is controlled on the side selected by the
sign of each coefficient, without a bound in the other direction. -/
theorem alternating {ι : Type*} [Fintype ι] (w d : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {A ε E q : ℝ}
    (h : ∀ i, d i ≤ ε) (he : 0 ≤ ε) (hA : ∑ i, w i ≤ A)
    (hR : q ≤ (∑ i, w i*d i)+E) : q ≤ A*ε+E := by
  have hl : (∑ i, w i*d i) ≤ ∑ i, w i*ε :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
  rw [← Finset.sum_mul] at hl
  linarith [mul_le_mul_of_nonneg_right hA he]

theorem absorb {B M S ε : ℝ} (h : S ≤ M + B*S + ε)
    (hb : B ≤ 1/2) (hs : 0 ≤ S) : S ≤ 2*(M+ε) := by
  nlinarith

/-- A moment functional on the folded span with perturbation at most one half. -/
theorem bounded_correction {I J K : ℝ} (hJ : J ≤ I/3)
    (hK : I-J ≤ K) : J ≤ K/2 := by linarith

#print axioms triple
#print axioms perturbed
#print axioms lower
#print axioms attainment
#print axioms asymptotic_numerator
#print axioms gap_comparison
#print axioms factor
#print axioms alternating
#print axioms absorb
#print axioms bounded_correction

end PeriodicCorrections
