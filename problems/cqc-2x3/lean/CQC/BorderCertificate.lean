import CQC.BorderedMatrix

/-! The two scalar forms of a certificate are equivalent to
positivity of bordered matrices, assuming strict positivity of
the scalar weights used in the cost bound. The dummy unit
coordinate can be omitted in the bounded and tail cases. -/
noncomputable section
namespace CQC.Cover.Boxes.TestMatrix
open CQC.Cover.Elimination CQC.Rotation Finset

abbrev Base := Fin 7
abbrev WithPivot := Base ⊕ Unit

variable {r : ℕ} (b : Certificate r)

def small : Form Base := sym (b.E-b.N)
def large : Form Base := sym (b.E-b.N+b.F+b.D)
def main : Form (Base ⊕ Fin r) := expand (large b) b.m b.h
def smallP : Form WithPivot := expand (small b) (fun _ => b.k) (fun _ => b.pivot)
def chargeP : Form WithPivot := expand (large b) (fun _ => b.k) (fun _ => b.pivot)
def extraRow (j : Fin r) : WithPivot → ℝ := Sum.elim (b.m j) (fun _ => 0)
def mainP : Form (WithPivot ⊕ Fin r) := expand (chargeP b) (extraRow b) b.h

theorem sym_small : Elimination.Symmetric (small b) := symmetric _
theorem sym_main : Elimination.Symmetric (main b) := expand_symmetric (symmetric _) _ _
theorem sym_smallP : Elimination.Symmetric (smallP b) := expand_symmetric (sym_small b) _ _
theorem sym_mainP : Elimination.Symmetric (mainP b) :=
  expand_symmetric (expand_symmetric (symmetric _) _ _) _ _

theorem small_value (v : Base → ℝ) :
    quadratic (small b) v = quadratic b.E v - quadratic b.N v := by
  rw [small,quadratic_sym,quadratic_minus]

theorem large_value (v : Base → ℝ) :
    quadratic (large b) v = quadratic b.E v - quadratic b.N v + quadratic b.F v +
      quadratic b.D v := by
  rw [large,quadratic_sym,quadratic_plus,quadratic_plus,quadratic_minus]

def lift (v : Base → ℝ) (t : ℝ) : WithPivot → ℝ := Sum.elim v (fun _ => t)

theorem extra_border (v : Base → ℝ) (t : ℝ) (y : Fin r → ℝ) :
    border (extraRow b) b.h (lift v t) y = border b.m b.h v y := by
  simp [border,row,lift,extraRow,Fintype.sum_sum_type]

theorem one_border (v : Base → ℝ) (t : ℝ) :
    border (fun _ : Unit => b.k) (fun _ => b.pivot) v (fun _ => t) =
      2*t*row b.k v+b.pivot*t^2 := by simp [border]

theorem smallP_value (v : Base → ℝ) (t : ℝ) :
    quadratic (smallP b) (lift v t) = quadratic b.E v - quadratic b.N v +
      2*t*row b.k v + b.pivot*t^2 := by
  rw [smallP,lift,quadratic_expand,small_value,one_border,add_assoc]

theorem mainP_value (v : Base → ℝ) (t : ℝ) (y : Fin r → ℝ) :
    quadratic (mainP b) (Sum.elim (lift v t) y) =
      quadratic b.E v - quadratic b.N v + quadratic b.F v + quadratic b.D v +
        border b.m b.h v y + 2*t*row b.k v + b.pivot*t^2 := by
  rw [mainP,quadratic_expand,extra_border,chargeP,lift,quadratic_expand,one_border,large_value]
  ring

variable {b}

theorem valid_plain (hw : ∀ i, 0 < b.h i) (hp : 0 < b.pivot) (hk : b.k = 0)
    (hs : positive (small b)) (hl : positive (main b)) : b.Valid := by
  have he (v : Base → ℝ) : row b.k v = 0 := by simp [hk,row]
  refine ⟨hw,hp,?_,?_⟩
  · intro v t
    rw [he,mul_zero,add_zero,← small_value]
    exact add_nonneg (hs v) (mul_nonneg hp.le (sq_nonneg t))
  intro v t y
  rw [he,mul_zero,add_zero,← large_value]
  exact add_nonneg (expand_positive (A := large b) (m := b.m) (h := b.h) hl v y)
    (mul_nonneg hp.le (sq_nonneg t))

theorem valid_pivot (hw : ∀ i, 0 < b.h i) (hp : 0 < b.pivot)
    (hs : positive (smallP b)) (hl : positive (mainP b)) : b.Valid := by
  refine ⟨hw,hp,?_,?_⟩
  · intro v t
    rw [← smallP_value]
    exact hs _
  intro v t y
  rw [← mainP_value]
  exact hl _

theorem necessary (h : b.Valid) : positive (smallP b) ∧ positive (mainP b) := by
  have ha (u : WithPivot → ℝ) : lift (fun i => u (.inl i)) (u (.inr ())) = u := by
    funext i
    rcases i with i|⟨⟩ <;> rfl
  constructor
  · intro u
    have hx := h.small (fun i => u (.inl i)) (u (.inr ()))
    rw [← smallP_value,ha] at hx
    exact hx
  intro w
  let v : WithPivot → ℝ := fun i => w (.inl i)
  let y : Fin r → ℝ := fun j => w (.inr j)
  have he : Sum.elim v y = w := by funext i; cases i <;> rfl
  have hx := h.large (fun i => v (.inl i)) (v (.inr ())) y
  rw [← mainP_value,ha,he] at hx
  exact hx

end CQC.Cover.Boxes.TestMatrix
