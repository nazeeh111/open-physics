import CQC.MatrixSeries

/-! The real coefficients d and e in the trial rows, including
their removable values at zero. The number of terms is free. -/
namespace CQC.Cover.Grid.Series
open CQC.Cover.Vertical CQC.Testing.Trial Finset

def dCoeff (i : ℕ) := I.rat 1 (2*(i:ℤ)+3)
def eCoeff (i : ℕ) := I.rat 1 (2*(i:ℤ)+5) - I.rat 1 (3*(2*(i:ℤ)+3))
def dJet (Z : J) (n : ℕ) := (horner (Z*Z) dCoeff 0 n).attach (tail (Z*Z) n)
def eJet (Z : J) (n : ℕ) := -((Z*horner (Z*Z) eCoeff 0 n).attach (tail (Z*Z) n))

noncomputable section

def dc (i : ℕ) := (1:ℝ)/(2*(i:ℝ)+3)
def ec (i : ℕ) := (1:ℝ)/(2*(i:ℝ)+5)-1/(3*(2*(i:ℝ)+3))

theorem dCoeff_ok (i : ℕ) : (dCoeff i).Has (dc i) := by
  simpa only [dc,dCoeff,Int.cast_natCast,Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_ofNat]
    using I.exact_rat 1 (b := 2*(i:ℤ)+3) (by positivity)

theorem eCoeff_ok (i : ℕ) : (eCoeff i).Has (ec i) := by
  simpa only [ec,eCoeff,Int.cast_natCast,Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_ofNat]
    using (I.exact_rat 1 (b := 2*(i:ℤ)+5) (by positivity)).sub
      (I.exact_rat 1 (b := 3*(2*(i:ℤ)+3)) (by positivity))

variable {Z : J} {w : Point} {z : ℝ}

theorem square (hw : w.Inside) (h : Z.Has w z) : (Z*Z).Has w (z^2) := by
  rw [sq]; exact h.mul hw h

theorem d_partial (hw : w.Inside) (h : Z.Has w z) (n : ℕ) :
    (horner (Z*Z) dCoeff 0 n).Has w (partialSum (dTerm z) n) := by
  have hb := horner_ok hw (square hw h) dCoeff_ok 0 n
  have he (j : ℕ) : dTerm z j = dc (0+j)*(z^2)^j := by
    rw [dTerm,Nat.zero_add,dc]; ring
  simpa only [partialSum,he] using hb

theorem e_partial (hw : w.Inside) (h : Z.Has w z) (n : ℕ) :
    (Z*horner (Z*Z) eCoeff 0 n).Has w (partialSum (eTerm z) n) := by
  have hb := h.mul hw (horner_ok hw (square hw h) eCoeff_ok 0 n)
  have he (j : ℕ) : eTerm z j = z*(ec (0+j)*(z^2)^j) := by
    rw [eTerm,Nat.zero_add,ec]; ring
  simpa only [partialSum,he,mul_sum] using hb

theorem curves (hw : w.Inside) (h : Z.Has w z) (hz : 0 ≤ z)
    (ht : radius (Z*Z) < unit) (n : ℕ) :
    (dJet Z n).Has w (d z) ∧ (eJet Z n).Has w (e z) := by
  have hs := square hw h
  have hd : z^2 < 1 := by
    refine (hs.range hw).2.trans_lt ?_
    rw [← val_unit]
    exact lt_of_not_ge (fun he => (not_le.mpr ht) (val_le.mp he))
  obtain ⟨hd',he'⟩ := curvature_enclosure hz hd n
  refine ⟨completed hw hs (sq_nonneg _) ht n (d_partial hw h n) hd',?_⟩
  have hi := (completed hw hs (sq_nonneg _) ht n (e_partial hw h n) he').neg
  rwa [neg_neg] at hi

end
end CQC.Cover.Grid.Series
