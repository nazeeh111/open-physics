import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.FieldSimp
import Q733.Quartic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-! Real quadratic forms for the two- and three-factor tests. The
rounded tests allow an entrywise error bounded by a prescribed radius. -/

namespace Q733.Signs
open Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000
variable {I J : Type*} [Fintype I] [Fintype J]

def mass (x : I → ℝ) : ℝ := ∑ i, (x i)^2
def quad (A : I → I → ℝ) (x : I → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * x i * x j

def Strict (A : I → I → ℝ) : Prop := ∀ x ≠ 0, 0 < quad A x

theorem mass_nn (x : I → ℝ) : 0 ≤ mass x := sum_nonneg fun _ _ => sq_nonneg _

theorem mass_pos {x : I → ℝ} (h : x ≠ 0) : 0 < mass x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _) (mem_univ i))

theorem error (A B : I → I → ℝ) (x : I → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i j, |A i j - B i j| ≤ r) :
    quad A x - quad B x ≤ r * Fintype.card I * mass x := by
  have each (i j : I) : A i j * x i * x j - B i j * x i * x j ≤
      r/2 * ((x i)^2 + (x j)^2) := by
    calc
      _ = (A i j - B i j) * (x i * x j) := by ring
      _ ≤ |A i j - B i j| * |x i * x j| := by
        rw [← abs_mul]
        exact le_abs_self _
      _ ≤ r * |x i * x j| := mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)
      _ ≤ r * (((x i)^2 + (x j)^2)/2) := by
        apply mul_le_mul_of_nonneg_left _ hr
        rw [abs_le]
        constructor <;> linarith [sq_nonneg (x i - x j),sq_nonneg (x i + x j)]
      _ = _ := by ring
  unfold quad mass
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => each i j) ?_
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  ring_nf
  exact le_rfl

/-- One step of elimination with a rounded Schur complement. -/
theorem pivot (A : Option I → Option I → ℝ) (C : I → I → ℝ)
    (hp : 0 < A none none) (hs : ∀ i, A none (some i) = A (some i) none)
    {r : ℝ} (hr : 0 ≤ r)
    (err : ∀ i j, |C i j - (A (some i) (some j) -
      A (some i) none * A (some j) none / A none none)| ≤ r)
    (next : ∀ y ≠ 0, r * Fintype.card I * mass y < quad C y) :
    Strict A := by
  intro x hx
  let p := A none none
  let u := fun i => A (some i) none
  let y := fun i => x (some i)
  let B := fun i j => A (some i) (some j) - u i * u j / p
  let t := ∑ i, u i * y i
  have eq : quad A x = (p * x none + t)^2 / p + quad B y := by
    have h0 : p ≠ 0 := hp.ne'
    have rest : quad B y =
        (∑ i, ∑ j, A (some i) (some j) * y i * y j) - t*t/p := by
      unfold quad
      dsimp only [B,t]
      simp only [sub_mul, sum_sub_distrib]
      congr 1
      simp only [div_eq_mul_inv, sum_mul, mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    rw [rest]
    have head : quad A x = p*x none*x none + t*x none +
        x none*t + (∑ i, ∑ j, A (some i) (some j) * y i * y j) := by
      unfold quad
      simp only [Fintype.sum_option,hs,sum_add_distrib]
      dsimp only [p,t,u,y]
      simp only [sum_mul,mul_sum]
      ring_nf
    rw [head]
    field_simp
    ring
  rw [eq]
  by_cases hz : y = 0
  · have ht : t = 0 := by simp [t,hz]
    have hne : x none ≠ 0 := by
      intro he
      apply hx
      funext i
      cases i with
      | none => exact he
      | some i => exact congrFun hz i
    have hb : quad B y = 0 := by simp [quad,hz]
    rw [ht,hb,add_zero,add_zero]
    exact div_pos (sq_pos_of_ne_zero (mul_ne_zero hp.ne' hne)) hp
  · have l := error C B y hr err
    have h : 0 < quad B y := by linarith [next y hz]
    exact add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) hp.le) h

/-- For an exact constraint that kills a vector, a rounded row has
small action on it. -/
theorem row (a b x : I → ℝ) {r : ℝ} (h : ∀ i, |a i - b i| ≤ r)
    (ker : ∑ i, b i * x i = 0) :
    (∑ i, a i * x i)^2 ≤ Fintype.card I * r^2 * mass x := by
  have h0 : ∑ i, (a i - b i) * x i = ∑ i, a i * x i := by
    simp only [sub_mul,sum_sub_distrib,ker,sub_zero]
  have bnd : (∑ i, (a i - b i)^2) ≤ Fintype.card I * r^2 := by
    have b0 : (∑ i, (a i - b i)^2) ≤ ∑ _ : I, r^2 := by
      apply sum_le_sum
      intro i _
      exact sq_le_sq.mpr ((h i).trans (le_abs_self _))
    simpa using b0
  rw [← h0]
  exact (sum_mul_sq_le_sq_mul_sq univ (fun i => a i - b i) x).trans
    (mul_le_mul_of_nonneg_right bnd (mass_nn x))

def gram (H : J → I → ℝ) (i k : I) := ∑ j, H j i * H j k

theorem gram_eq (H : J → I → ℝ) (x : I → ℝ) :
    quad (gram H) x = ∑ j, (∑ i, H j i * x i)^2 := by
  unfold quad gram
  simp only [sum_mul, pow_two]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  ring

/-- Sufficient test for negativity on the kernel with both constraint
and Gram matrix rounding. The constants are variable. -/
theorem mixed (H B : J → I → ℝ) (T R : I → I → ℝ) {r d u : ℝ}
    (hd : 0 < d) (hu : 0 < u)
    (budget : Fintype.card J * (Fintype.card I * r^2) < d)
    (h : ∀ j i, |B j i - H j i| ≤ r)
    (g : ∀ i k, |R i k - gram B i k / d| ≤ 1)
    (cert : ∀ y ≠ 0, (Fintype.card I + 1 : ℝ) * mass y + u * quad T y < quad R y)
    (x : I → ℝ) (hx : x ≠ 0) (ker : ∀ j, ∑ i, H j i * x i = 0) :
    quad T x < 0 := by
  have bound : quad (gram B) x < d * mass x := by
    rw [gram_eq]
    calc
      _ ≤ ∑ _ : J, Fintype.card I * r^2 * mass x :=
        sum_le_sum fun j _ => row _ _ _ (h j) (ker j)
      _ = Fintype.card J * (Fintype.card I * r^2) * mass x := by
        simp [mul_assoc]
      _ < _ := mul_lt_mul_of_pos_right budget (mass_pos hx)
  have eq : quad (fun i k => gram B i k / d) x = quad (gram B) x / d := by
    unfold quad
    simp only [div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    ring
  have f := error R (fun i k => gram B i k / d) x zero_le_one g
  rw [eq] at f
  have v : quad (gram B) x / d < mass x := (div_lt_iff₀ hd).mpr (by rwa [mul_comm])
  have l : u * quad T x < 0 := by linarith [cert x hx]
  exact neg_of_mul_neg_right l hu.le

/-- Split an arbitrary complex test vector against a real matrix.
This step does not require that the vector itself be real. -/
theorem split_form (A : I → I → ℝ) (z : I → ℂ) :
    (Quartic.form (fun i j => (A i j : ℂ)) z z).re =
      quad A (fun i => (z i).re) + quad A (fun i => (z i).im) := by
  unfold Quartic.form quad
  rw [Fintype.sum_prod_type]
  simp only [Complex.re_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp [Complex.mul_re, Complex.mul_im]
  ring

omit [Fintype J] in
theorem complex_sign (A : I → I → ℝ) (H : J → I → ℝ)
    (h : ∀ x ≠ 0, (∀ j, ∑ i, H j i * x i = 0) → 0 < quad A x)
    (z : I → ℂ) (hn : z ≠ 0) (hk : ∀ j, ∑ i, (H j i : ℂ) * z i = 0) :
    0 < (Quartic.form (fun i j => (A i j : ℂ)) z z).re := by
  rw [split_form]
  let a := fun i => (z i).re
  let b := fun i => (z i).im
  have ra (j : J) : ∑ i, H j i * a i = 0 := by
    simpa [a, Complex.re_sum] using congrArg Complex.re (hk j)
  have rb (j : J) : ∑ i, H j i * b i = 0 := by
    simpa [b, Complex.im_sum] using congrArg Complex.im (hk j)
  change 0 < quad A a + quad A b
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hz
      apply hn
      funext i
      exact Complex.ext (congrFun ha i) (congrFun hz i)
    rw [show quad A a = 0 by simp [quad,ha], zero_add]
    exact h b hb rb
  · have hb : 0 ≤ quad A b := by
      by_cases hz : b = 0
      · simp [quad,hz]
      · exact (h b hz rb).le
    exact add_pos_of_pos_of_nonneg (h a ha ra) hb

end
end Q733.Signs
