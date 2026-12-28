import PQSP.Bands

/-! The interval certificates for a periodic Chebyshev profile provide
one chain in each direction. These implications need only monotonicity and
commutation with integer translations. The interval enclosures of the
specific radii and passage from finite degree to the limiting lift are separate. -/

noncomputable section
namespace PQSP.Orbit
open Function

variable {F : ℝ → ℝ}

/-- If consecutive intervals overlap, their centers advance by at most
the touching map. In this formulation the right end equals L(F x). -/
theorem step (L : ℝ → ℝ) (inc : StrictMono L) (x y : ℝ) :
    L y ≤ L (F x) ↔ y ≤ F x := inc.le_iff_le

theorem cover (inc : Monotone F) (v : ℕ → ℝ) (l : ℕ)
    (next : ∀ j < l, v (j+1) ≤ F (v j)) :
    v l ≤ F^[l] (v 0) := by
  induction l with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (next n (Nat.lt_succ_self n)).trans
      (inc (ih fun j hj => next j (Nat.lt_succ_of_lt hj)))

theorem pack (inc : Monotone F) (v : ℕ → ℝ) (l : ℕ)
    (next : ∀ j < l, F (v j) ≤ v (j+1)) :
    F^[l] (v 0) ≤ v l := by
  induction l with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (inc (ih fun j hj => next j (Nat.lt_succ_of_lt hj))).trans
      (next n (Nat.lt_succ_self n))

/-- Integer translation for an iterated lift. -/
theorem shift (lift : ∀ x, F (x+1) = F x + 1) (l k : ℕ) (x : ℝ) :
    F^[l] (x+k) = F^[l] x + k := by
  have step' : ∀ y, F (y+k) = F y + k := by
    intro y
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, lift, ih, add_assoc]
  induction l with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, step', iterate_succ_apply']

/-- The two closed chains control arbitrarily many whole periods.
The starting phases are zero for a cover and in [0,1] for a packing. -/
theorem squeeze (inc : Monotone F) (lift : ∀ x, F (x+1) = F x + 1)
    (C P : ℕ → ℝ) (l k : ℕ)
    (first : C 0 = 0) (start : 0 ≤ P 0 ∧ P 0 ≤ 1)
    (left : ∀ j < l, C (j+1) ≤ F (C j)) (right : ∀ j < l, F (P j) ≤ P (j+1))
    (cend : C l = C 0 + k) (pend : P l = P 0 + k)
    (n : ℕ) :
    n * (k : ℝ) ≤ F^[l*n] 0 ∧ F^[l*n] 0 ≤ n * (k : ℝ) + 1 := by
  have hc := cover inc C l left
  have hp := pack inc P l right
  rw [cend, first, zero_add] at hc
  rw [pend] at hp
  have bounds : (↑(n*k) : ℝ) ≤ F^[l*n] 0 ∧ F^[l*n] (P 0) ≤ P 0 + ↑(n*k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Nat.succ_mul, add_comm (l*n), iterate_add_apply,
          iterate_add_apply, Nat.cast_add]
      constructor
      · have h := (inc.iterate l) ih.1
        rw [show (↑(n*k) : ℝ) = 0 + ↑(n*k) by simp, shift lift l (n*k)] at h
        linarith
      · have h := (inc.iterate l) ih.2
        rw [shift lift] at h
        linarith
  rw [Nat.cast_mul] at bounds
  exact ⟨bounds.1, ((inc.iterate (l*n)) start.1).trans
    (bounds.2.trans (by linarith [start.2]))⟩

/-- Secant bound for the convex cubic on [1,2] used for the
nonoverlap of intervals at the real roots of T_m. -/
theorem cubic (z : ℝ) (l : 1 ≤ z) (u : z ≤ 2) :
    2/3 * (3-2*z+z^2/4+z^3/6) ≤ 17/18 := by
  have pos : 0 ≤ (z-1)*(2-z)*(2*z+9) := by
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

end PQSP.Orbit
