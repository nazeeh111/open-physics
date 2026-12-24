import PQSP.Bridge

/-! A finite moment functional for the one-copy mixture comparison.
Taking an odd part removes every constant offset. -/
noncomputable section
namespace PQSP.Serial
open Polynomial Finset

def part (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x - f (-x))/2

lemma part_bounds {f : ℝ → ℝ} (h : ∀ x : ℝ, |x| ≤ 1 → |f x| ≤ 1)
    (x : ℝ) (hx : |x| ≤ 1) : -1 ≤ part f x ∧ part f x ≤ 1 := by
  obtain ⟨h1,h2⟩ := abs_le.mp (h x hx)
  obtain ⟨h3,h4⟩ := abs_le.mp (h (-x) (by simpa only [abs_neg] using hx))
  unfold part
  constructor <;> linarith

def phi (f : ℝ → ℝ) : ℝ :=
    (18/1000) * part f (1/6) +
    (-39/1000) * part f (1/2) +
    (-27/1000) * part f (8/15) +
    (-476/1000) * part f (14/15) +
    (1889/1000) * part f (1)

set_option maxHeartbeats 1500000 in
lemma moments0 (P : ℝ[X]) (h : P.natDegree ≤ 0) :
    phi P.eval = 0 := by
  rw [P.as_sum_range' 1 (by omega)]
  simp only [phi, part, sum_range_succ, sum_range_zero, eval_add, eval_zero, eval_monomial]
  ring

set_option maxHeartbeats 1900000 in
lemma moments1 (P : ℝ[X]) (h : P.natDegree ≤ 2) :
    phi P.eval =
    (8483/6000) * part P.eval (1) := by
  rw [P.as_sum_range' 3 (by omega)]
  simp only [phi, part, sum_range_succ, sum_range_zero, eval_add, eval_zero, eval_monomial]
  ring

set_option maxHeartbeats 3800000 in
lemma moments2 (P : ℝ[X]) (h : P.natDegree ≤ 4) :
    phi P.eval =
    (-2140381/10125000) * part P.eval (1/2) +
    (15385253/10125000) * part P.eval (1) := by
  rw [P.as_sum_range' 5 (by omega)]
  simp only [phi, part, sum_range_succ, sum_range_zero, eval_add, eval_zero, eval_monomial]
  ring

set_option maxHeartbeats 5700000 in
lemma moments3 (P : ℝ[X]) (h : P.natDegree ≤ 6) :
    phi P.eval =
    (137341549/3648645000) * part P.eval (3/10) +
    (-18700471/60142500) * part P.eval (4/5) +
    (1643173541/995085000) * part P.eval (1) := by
  rw [P.as_sum_range' 7 (by omega)]
  simp only [phi, part, sum_range_succ, sum_range_zero, eval_add, eval_zero, eval_monomial]
  ring

set_option maxHeartbeats 7600000 in
lemma moments4 (P : ℝ[X]) (h : P.natDegree ≤ 8) :
    phi P.eval =
    (-111159/2390200) * part P.eval (7/30) +
    (-2857/503500) * part P.eval (13/15) +
    (-5089807/12839250) * part P.eval (9/10) +
    (1255829/703000) * part P.eval (1) := by
  rw [P.as_sum_range' 9 (by omega)]
  simp only [phi, part, sum_range_succ, sum_range_zero, eval_add, eval_zero, eval_monomial]
  ring

end PQSP.Serial
