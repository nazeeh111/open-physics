import CQC.MatrixColumns

/-! Matching the two off-diagonal entries in the unrestricted
system and proving the exact zero columns of both reverse trials. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded

variable {x : ℝ} {p : Params}

theorem first_two (hx : 0 < x) (hp : 0 < p 0) (z : ℝ) (m : Atom) :
    firstVector (firstTrial p x z m) x z 2 = m.D 1 2 := by
  rw [firstVector,Pi.smul_apply,Pi.sub_apply,row_f2,Pi.smul_apply,
      show coord 1 2 = 0 by rfl,smul_zero,sub_zero,smul_eq_mul]
  change (x^2)⁻¹ * (-(((p 20+2*p 8/3)*Vertical.c/2-m.D 1 2)*x^2) +
    p 0*(79/100)/2*(x^2*(p 20/p 0)+2*x/3*(x*(p 8/p 0)))) = _
  unfold Vertical.c
  field_simp
  ring

theorem first_five (hx : 0 < x) (hp : 0 < p 0) (z : ℝ) (m : Atom) :
    firstVector (firstTrial p x z m) x z 5 = m.D 1 5 := by
  rw [firstVector,Pi.smul_apply,Pi.sub_apply,row_f5,Pi.smul_apply,
      show coord 1 5 = 0 by rfl,smul_zero,sub_zero,smul_eq_mul]
  let v := m.D 1 5/Vertical.c-p 10/3
  change (x^2)⁻¹ * (p 0*(79/100)/2*
    (x^2*(v/p 0)+x^2*(v/p 0)+2*x/3*(x*(p 10/p 0)))) = _
  dsimp only [v,Vertical.c]
  field_simp
  ring

theorem reverse_two (hp : 0 < 2-p 0) (x z : ℝ) :
    reverseVector (secondTrial p x z) x z 2 = 0 := by
  rw [reverseVector,Pi.smul_apply,row_r2,smul_eq_mul]
  change x⁻¹ * (-((Vertical.c*p 38/2)*x^2)+(2-p 0)*(79/100)/2*(x^2*(p 38/(2-p 0)))) = 0
  unfold Vertical.c
  have he : (2-p 0)*(79/100)/2*(x^2*(p 38/(2-p 0))) = 79/100*p 38/2*x^2 := by
    field_simp
    ring
  rw [he,neg_add_cancel,mul_zero]

theorem reverse_five (p : Params) (x z : ℝ) :
    reverseVector (secondTrial p x z) x z 5 = 0 := by
  rw [reverseVector,Pi.smul_apply,row_r5,smul_eq_mul]
  change x⁻¹ * ((2-p 0)*(79/100)/2*(x^2*(0/(2-p 0))+x^2*(0/(2-p 0)))) = 0
  simp

theorem tail_inner (p : Params) (x z : ℝ) {i : Fin 7} (hi : i = 2 ∨ i = 5) :
    reverseVector (tailTrial p x z) x z i = 0 := by
  rw [reverseVector,Pi.smul_apply,smul_eq_mul]
  rcases hi with rfl|rfl
  · rw [row_r2]
    change x⁻¹ * (-(0*x^2)+1*(79/100)/2*(x^2*(0/1))) = 0
    simp
  rw [row_r5]
  change x⁻¹ * (1*(79/100)/2*(x^2*(0/1)+x^2*(0/1))) = 0
  simp

theorem upper_match (m : Atom) (f : ℝ) {i : Fin 7} (hi : i = 2 ∨ i = 5) :
    upperRow (m.D 1 2) f (m.D 1 5) i = m.D 1 i := by
  rcases hi with rfl|rfl <;> simp [upperRow,topRow,coord]

theorem match_g (hx : 0 < x) (hp : 0 < p 0) (z : ℝ) (m : Atom)
    {i : Fin 7} (hi : i = 2 ∨ i = 5) :
    (freeCase p x z m).G i = m.D 1 i := by
  dsimp only [FreePlan.G,freeCase]
  rw [add_sub_cancel]
  rcases hi with rfl|rfl
  · exact first_two hx hp z m
  exact first_five hx hp z m

theorem zero_left (hx : 0 < x) (hp : 0 < p 0) (z : ℝ) (m : Atom)
    {i : Fin 7} (hi : i = 2 ∨ i = 5) :
    (freeCase p x z m).L i = 0 := by
  have he := match_g hx hp z m hi
  rw [FreePlan.G,Pi.add_apply] at he
  change upperRow (m.D 1 2) (p 2) (m.D 1 5) i + (freeCase p x z m).L i = m.D 1 i at he
  rw [upper_match m (p 2) hi] at he
  exact add_left_cancel (he.trans (add_zero _).symm)

end CQC.Cover.Boxes.Recorded
