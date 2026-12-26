import CQC.SmallPolynomial

/-! Exact rational checks on the 64 closed subintervals. The
univariate polynomial is the same function over ℚ and ℝ. -/
noncomputable section
namespace CQC.Small

def margin {K : Type} [Field K] (p q : K) :=
  3/20 - (74/100)*q/5 - ((74/100)^2/poly p 10-1+43/100-3/20)/25

def check (i : ℕ) : Bool :=
  let p : ℚ := i/64
  let q : ℚ := (i+1)/64
  let D := margin p q
  decide (0 < D ∧ (145/1000/5)^2*(1-p^2) < D^2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem all_cells : (List.range 64).all check = true := by decide +kernel

theorem poly_cast (p : ℚ) (n : ℕ) :
    ((poly p n : ℚ) : ℝ) = poly (p:ℝ) n := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    rw [poly,poly]
    push_cast
    rw [ih]

theorem margin_cast (p q : ℚ) : ((margin p q : ℚ) : ℝ) = margin (p:ℝ) (q:ℝ) := by
  unfold margin
  push_cast
  rw [poly_cast]

theorem cell {i : ℕ} (hi : i < 64) :
    let p : ℝ := i/64
    let q : ℝ := (i+1)/64
    0 < margin p q ∧ (145/1000/5)^2*(1-p^2) < (margin p q)^2 := by
  have h := List.all_eq_true.mp all_cells i (List.mem_range.mpr hi)
  unfold check at h
  dsimp only at h ⊢
  rw [decide_eq_true_eq] at h
  have e (p q : ℚ) (ha : 0 < margin p q)
      (hb : (145/1000/5)^2*(1-p^2) < (margin p q)^2) :
      0 < margin (p:ℝ) (q:ℝ) ∧ (145/1000/5:ℝ)^2*(1-(p:ℝ)^2) < (margin (p:ℝ) (q:ℝ))^2 := by
    rw [← margin_cast]
    refine ⟨by exact_mod_cast ha,?_⟩
    have hcast := (Rat.cast_lt (K := ℝ)).mpr hb
    push_cast at hcast
    exact hcast
  simpa only [Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one] using
    e _ _ h.1 h.2

end CQC.Small
