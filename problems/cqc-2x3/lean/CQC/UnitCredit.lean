import CQC.BorderIndices
import CQC.AssembleForms

/-! The first unrestricted test is evaluated after congruence.
Only the numerator of the credit enters the retained diagonal
entry. This calculation itself is valid for every real scale. -/
noncomputable section
namespace CQC.Cover.Boxes.TestMatrix

def withK (A : Coeff) (k : Row) (p : ℝ) :=
  expand (sym A) (fun _ : Unit => k) (fun _ => p)

def mark : WithPivot → ℝ := Sum.elim (coord 1) (fun _ => 0)

theorem credit_entry (A : Coeff) (k : Row) (p q : ℝ) (i j : WithPivot) :
    withK (A + q • squareForm (coord 1)) k p i j =
    withK A k p i j + q*mark i*mark j := by
  cases i <;> cases j <;>
    simp [withK,mark,expand,sym,squareForm,dyad]
  ring

theorem mark_us (x : ℝ) (i : Fin 5) :
    diagonal x i * mark (us.back i) = if i = 1 then x else 0 := by
  fin_cases i <;> norm_num [diagonal,us,mark,coord]
  all_goals decide

theorem diagonal_credit (A : Coeff) (k : Row) (p x q : ℝ) (i j : Fin 5) :
    compress us (diagonal x) (withK (A + (3/2*q) • squareForm (coord 1)) k p) i j =
    compress us (diagonal x) (withK A k p) i j +
      (if i = 1 ∧ j = 1 then 3/2*(x^2*q) else 0) := by
  rw [compress,compress,credit_entry,mul_add]
  congr 1
  calc
    _ = 3/2*q * (diagonal x i*mark (us.back i)) *
        (diagonal x j*mark (us.back j)) := by ring
    _ = _ := by
      rw [mark_us,mark_us]
      by_cases hi : i = 1 <;> by_cases hj : j = 1 <;> simp [hi,hj]
      ring

end CQC.Cover.Boxes.TestMatrix
