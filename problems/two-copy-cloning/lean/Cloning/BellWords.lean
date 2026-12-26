import Cloning.Projection
import Mathlib.Tactic.Module

/-!
# Mixed branches after removing the two endpoints

The projection identities are hypotheses on the maps. The numerical
lemmata use the four rational moments, trace coefficient and residual
from the independent integer checks. The constructions of the moments,
finite realization and the infinite limit are outside this module.
-/
namespace Cloning.BellWords
noncomputable section

def den (q : ℝ) : ℝ := (q - 1)^2 - 1/16

theorem den_pos {q : ℝ} (hq : 5/4 < q) : 0 < den q := by
  unfold den
  nlinarith [mul_pos (sub_pos.mpr hq) (show 0 < q-3/4 by linarith)]

section Inverse

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def shift (P B : E →ₗ[ℝ] E) (q : ℝ) (x : E) : E := q • x - P x - B x

def numerator (P B : E →ₗ[ℝ] E) (q : ℝ) (x : E) : E :=
  den q • x + (q-1) • (P x + B x) + (P (B x) + B (P x))

theorem multiply_left (P B : E →ₗ[ℝ] E)
    (pp : ∀ v, P (P v) = P v) (bb : ∀ v, B (B v) = B v)
    (pbp : ∀ v, P (B (P v)) = (1/16:ℝ) • P v)
    (bpb : ∀ v, B (P (B v)) = (1/16:ℝ) • B v)
    (q : ℝ) (v : E) :
    shift P B q (numerator P B q v) = (q * den q) • v := by
  simp only [shift, numerator, den, map_add, map_smul, pp, bb, pbp, bpb]
  module

theorem multiply_right (P B : E →ₗ[ℝ] E)
    (pp : ∀ v, P (P v) = P v) (bb : ∀ v, B (B v) = B v)
    (pbp : ∀ v, P (B (P v)) = (1/16:ℝ) • P v)
    (bpb : ∀ v, B (P (B v)) = (1/16:ℝ) • B v)
    (q : ℝ) (v : E) :
    numerator P B q (shift P B q v) = (q * den q) • v := by
  simp only [shift, numerator, den, map_sub, map_smul, pp, bb, pbp, bpb]
  module

theorem inverse (P B : E →ₗ[ℝ] E)
    (pp : ∀ v, P (P v) = P v) (bb : ∀ v, B (B v) = B v)
    (pbp : ∀ v, P (B (P v)) = (1/16:ℝ) • P v)
    (bpb : ∀ v, B (P (B v)) = (1/16:ℝ) • B v)
    {q : ℝ} (hq : 5/4 < q) (v : E) :
    shift P B q ((q * den q)⁻¹ • numerator P B q v) = v ∧
      (q * den q)⁻¹ • numerator P B q (shift P B q v) = v := by
  have hp : 0 < q * den q := mul_pos (by linarith) (den_pos hq)
  have h (a : ℝ) (w : E) : shift P B q (a • w) = a • shift P B q w := by
    simp only [shift, map_smul]
    module
  rw [h, multiply_left P B pp bb pbp bpb, multiply_right P B pp bb pbp bpb,
      inv_smul_smul₀ hp.ne']
  exact ⟨rfl, rfl⟩

end Inverse

def trial (q : ℝ) : ℝ :=
  let a : ℝ := 71301088802289581 / 50000000000000000
  let p : ℝ := 371304485389708481 / 800000000000000000
  let b : ℝ := 4637101345922239 / 10000000000000000
  let r : ℝ := 46387936289867401 / 400000000000000000
  (den q * a + (q-1)*(p+b) + 2*r) / (q * den q)

theorem lower : 1 < trial (4 * (57631533 / 10^8)) := by
  norm_num [trial, den]

theorem distance : 1 + 1/240 < trial (23/10) := by
  norm_num [trial, den]

theorem cannot_approximate (y1 y2 n1 n2 : ℝ)
    (m : n1+n2 = 1) (h1 : y1 ≤ n1/240) (h2 : y2 ≤ n2/240) :
    1 + y1 + y2 < trial (23/10) := by
  linarith only [distance, m, h1, h2]

def tracePrice : ℝ := 24999991728204743 / 25000000000000000

def residual : ℝ :=
  229994175116337025600274584985613131 / 213699046849230000000000000000000000000000

theorem margin : tracePrice + residual/8 < 1 := by
  norm_num [tracePrice, residual]

theorem upper {ι : Type*} [Fintype ι] (a x : ι → ℝ) (target square : ℝ)
    (ident : target + square = tracePrice + ∑ i, a i * x i)
    (hpos : 0 ≤ square) (hx : ∀ i, |x i| ≤ 1/8)
    (hr : ∑ i, |a i| ≤ residual) :
    target < 1 := by
  have h : (∑ i, a i * x i) ≤ residual / 8 := calc
    _ ≤ ∑ i, |a i| * (1/8) := by
      refine Finset.sum_le_sum fun i _ => ?_
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
    _ ≤ residual / 8 := by
      rw [← Finset.sum_mul, mul_one_div]
      exact div_le_div_of_nonneg_right hr (by norm_num)
  linarith only [margin, ident, hpos, h]

theorem dimension : (16:ℕ) * max 128 137 = 2192 := by decide

end
end Cloning.BellWords
