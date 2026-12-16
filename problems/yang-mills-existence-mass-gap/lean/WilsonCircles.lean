import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite steps in the pressure comparison. The overlap weights are
the squared entries of an eigenbasis change. The trace statement needs
only column sums, lower bounds on the retained rows, and total cancellation
of the linear variation. The analytic estimates are separate inputs. -/

namespace WilsonCircles

open Finset
open scoped BigOperators

variable {I J : Type*}

theorem oscillator_relation (s t : ℝ) (hb : t^2 = s + s^2/4) :
    (1+s/2+t)*(1+s/2-t)=1 := by
  linarith only [hb]

theorem oscillator_precision (s t : ℝ) (hb : t^2 = s + s^2/4)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    1+s/2 - (1+s/2+t)⁻¹ = t := by
  have hp : 0 < 1+s/2+t := by positivity
  have h := oscillator_relation s t hb
  rw [sub_eq_iff_eq_add]
  field_simp
  linarith only [h]

theorem compress_variational (large small : ℝ)
    (all : I → ℝ) (embed : J → I)
    (bd : ∀ x, all x ≤ large)
    (approximation : ∀ δ : ℝ, 0 < δ → ∃ y, small - δ ≤ all (embed y)) :
    small ≤ large := by
  by_contra! h
  obtain ⟨y, hy⟩ := approximation ((small-large)/2) (by linarith)
  linarith [bd (embed y)]

theorem trace_overlap (a : Finset I) (b : Finset J)
    (w : I → J → ℝ) (x u v : I → ℝ) (y : J → ℝ) {D : ℝ}
    (columns : ∀ j ∈ b, ∑ i ∈ a, w i j = 1)
    (rows : ∀ i ∈ a, x i + u i - v i ≤ ∑ j ∈ b, w i j * y j)
    (cancel : ∑ i ∈ a, u i = 0)
    (loss : ∑ i ∈ a, v i ≤ D) :
    ∑ i ∈ a, x i - D ≤ ∑ j ∈ b, y j := by
  have h := sum_le_sum rows
  rw [sum_sub_distrib, sum_add_distrib, cancel, add_zero, sum_comm] at h
  have hh : (∑ j ∈ b, ∑ i ∈ a, w i j * y j) = ∑ j ∈ b, y j := by
    apply sum_congr rfl
    intro j hj
    rw [← sum_mul, columns j hj, one_mul]
  rw [hh] at h
  exact (sub_le_sub_left loss _).trans h

theorem finite_tangent (a : Finset I) (b : Finset J) (w : I → J → ℝ)
    (x dx : I → ℝ) (y : J → ℝ) (d : I → J → ℝ)
    (nonneg : ∀ i ∈ a, ∀ j ∈ b, 0 ≤ w i j)
    (columns : ∀ j ∈ b, ∑ i ∈ a, w i j = 1)
    (rows : ∀ i ∈ a, ∑ j ∈ b, w i j = 1)
    (scalar : ∀ i ∈ a, ∀ j ∈ b, y j ≤ x i + dx i * d i j) :
    ∑ j ∈ b, y j ≤ ∑ i ∈ a, (x i + dx i * ∑ j ∈ b, w i j * d i j) := by
  calc
    _ = ∑ j ∈ b, ∑ i ∈ a, w i j * y j := by
      apply sum_congr rfl
      intro j hj
      rw [← sum_mul, columns j hj, one_mul]
    _ = ∑ i ∈ a, ∑ j ∈ b, w i j * y j := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      calc
        _ ≤ ∑ j ∈ b, (w i j * x i + dx i * (w i j * d i j)) := by
          apply sum_le_sum
          intro j hj
          have h := mul_le_mul_of_nonneg_left (scalar i hi j hj) (nonneg i hi j hj)
          linarith only [h]
        _ = _ := by rw [sum_add_distrib, ← sum_mul, rows i hi, one_mul, ← mul_sum]

theorem normal_trace_budget {full lap fast low grad stiff corr : ℝ}
    (lw : 3*lap - corr ≤ full)
    (up : full ≤ fast + low + grad + stiff)
    (gg : grad ≤ lap + corr) :
    2*lap - 2*corr - low - stiff ≤ fast := by linarith

theorem gradient_cost (σ r L : ℝ) (hr : 0 < r)
    (hσ : 0 < σ) (h : σ ≤ r^2) (hl : 0 ≤ L) :
    (σ/r)^6 * L^3 / σ^2 ≤ r^2 * L^3 := by
  have h4 := pow_le_pow_left₀ hσ.le h 4
  have h4' : σ^4 ≤ r^8 := by simpa only [← pow_mul] using h4
  have e : (σ/r)^6 * L^3 / σ^2 = σ^4 / r^6 * L^3 := by
    field_simp
    ring
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith only [h4']

theorem tilt_scale (M R α : ℝ) (h : 0 < R) :
    (M*R)*((α^2/R^2)^2+(α/R)^3/R) =
      (α^4+α^3)*M/R^3 := by
  field_simp
  ring

theorem axis_exchange (r eR eInf pR pInf a E F : ℝ)
    (hr : 0 ≤ r) (hR : |pR-a+eR| ≤ E)
    (hi : |pInf-a+eInf| ≤ F) :
    |r*(pR-pInf)-r*(eInf-eR)| ≤ r*(E+F) := by
  obtain ⟨l1,u1⟩ := abs_le.mp hR
  obtain ⟨l2,u2⟩ := abs_le.mp hi
  rw [← mul_sub, abs_mul, abs_of_nonneg hr]
  apply mul_le_mul_of_nonneg_left _ hr
  rw [abs_le]
  constructor <;> linarith

end WilsonCircles

#print axioms WilsonCircles.oscillator_relation
#print axioms WilsonCircles.oscillator_precision
#print axioms WilsonCircles.compress_variational
#print axioms WilsonCircles.trace_overlap
#print axioms WilsonCircles.finite_tangent
#print axioms WilsonCircles.normal_trace_budget
#print axioms WilsonCircles.gradient_cost
#print axioms WilsonCircles.tilt_scale
#print axioms WilsonCircles.axis_exchange
