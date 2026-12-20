import CQC.RayGrid

/-! Explicit equality witnesses for the weighted frame bound in
the real parity coordinates. The computation of the cost of these
witnesses works for every nonnegative ratio. -/

noncomputable section
namespace CQC.Ray
open Finset

def plane (i : Grid) : ℝ := if i.1 = 0 ∧ i.2 = 0 then 4 else 1

def direction (u v : ℝ) (i : Grid) : ℝ :=
  (v-u)*plane i + (if i.1 = 0 then 4*u else 0) -
    (if i.2 = 0 then 4*v else 0)

def ellipse (u v : ℝ) : ℝ := u^2+v^2+2*u*v/3

theorem by_values (M N : Form) (h : ∀ a b, M.val a b = N.val a b) : M = N := by
  obtain ⟨l,r,c⟩ := M
  obtain ⟨p,q,s⟩ := N
  have h₁ := h 0 1
  have h₂ := h 1 0
  have h₃ := h 1 1
  simp only [Form.val] at h₁ h₂ h₃
  congr 1 <;> linarith only [h₁,h₂,h₃]

theorem plane_gram (u v : ℝ) :
    joint plane (direction u v) = ⟨24,24*ellipse u v,0⟩ := by
  have h : (2:Fin 3) ≠ 0 := by decide
  simp [joint,Fintype.sum_prod_type,Fin.sum_univ_three,plane,direction,ellipse,h]
  exact ⟨by ring, by ring, by ring⟩

def rayTriple (u v : ℝ) (i : Fin 3) : Form :=
  if i = 0 then ⟨12,12*ellipse u v,12*u+4*v⟩
  else ⟨6,6*ellipse u v,-6*u-2*v⟩

set_option maxHeartbeats 800000 in
theorem first_ray (u v : ℝ) (i : Fin 3) :
    subform (firstGrid i) plane (direction u v) = rayTriple u v i := by
  apply by_values
  intro a b
  rw [subform_val,row_expansion,Fin.sum_univ_three]
  have h₁ : (1:Fin 3) ≠ 0 := by decide
  have h₂ : (2:Fin 3) ≠ 0 := by decide
  have h₃ : (1:Fin 3) ≠ 2 := by decide
  have hh : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hh with rfl|rfl|rfl <;>
    simp [row,combine,plane,direction,rayTriple,Form.val,ellipse,h₁,h₂,h₃,h₁.symm,
      h₂.symm,h₃.symm] <;> ring

theorem swapped_direction (u v : ℝ) (i : Grid) :
    direction u v i.swap = -direction v u i := by
  have he : plane i.swap = plane i := by simp [plane,and_comm]
  simp only [direction,he,Prod.snd_swap,Prod.fst_swap]
  ring

theorem other_ray (u v : ℝ) (i : Fin 3) :
    subform (otherGrid i) plane (direction u v) = (rayTriple v u i).change 1 0 0 (-1) := by
  apply by_values
  intro a b
  have he : (fun j => combine a b plane (direction u v) j.swap) =
      combine a (-b) plane (direction v u) := by
    funext j
    have hp : plane j.swap = plane j := by simp [plane,and_comm]
    simp only [combine,hp,swapped_direction]
    ring
  rw [subform_val,swap_grid,he,← subform_val,first_ray,Form.change_val]
  simp

theorem reflect (F : Form) : (F.change 1 0 0 (-1)).low = F.low := by
  simp [Form.change,Form.val,Form.low,Form.gap]

theorem ray_cost {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : ellipse u v = 1) :
    cost (rayTriple u v) = 24*(1-u-v/3) := by
  have h₁ : (1:Fin 3) ≠ 0 := by decide
  have h₂ : (2:Fin 3) ≠ 0 := by decide
  have hi (a : ℝ) : Real.sqrt (4*a^2) = 2*|a| := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),Real.sqrt_sq_eq_abs]
    have h₂' := Real.sqrt_sq (show 0 ≤ (2:ℝ) by norm_num)
    rw [show (2:ℝ)^2=4 by norm_num] at h₂'
    rw [h₂']
  have hp : 0 ≤ 12*u+4*v := by positivity
  have hn : -6*u-2*v ≤ 0 := by linarith
  simp only [cost,Fin.sum_univ_three,rayTriple,if_true,if_neg h₁,if_neg h₂,
    Form.low,Form.gap,h,mul_one,sub_self,zero_pow (by decide : 2≠0),zero_add,hi,
    abs_of_nonneg hp,abs_of_nonpos hn]
  ring

theorem attains {β L : ℝ} (hβ : 0 ≤ β) (hL : 0 < L)
    (he : L^2 = 1+β^2+2*β/3) :
    ∃ x y : Grid → ℝ, (joint x y).low = 24 ∧
      cost (fun i => subform (firstGrid i) x y) +
        β*cost (fun i => subform (otherGrid i) x y) = 24*(1+β-L) := by
  let u := 1/L
  let v := β/L
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hh : ellipse u v = 1 := by
    unfold ellipse u v
    field_simp
    linear_combination (-3*L^2)*he
  have ht : ellipse v u = 1 := by
    unfold ellipse at hh ⊢
    linarith only [hh]
  refine ⟨plane,direction u v,?_,?_⟩
  · rw [plane_gram]
    norm_num [Form.low,Form.gap,hh]
  · simp only [first_ray,other_ray,cost,reflect]
    change cost (rayTriple u v)+β*cost (rayTriple v u) = _
    rw [ray_cost hu hv hh,ray_cost hv hu ht]
    unfold u v
    field_simp
    linear_combination (72*L)*he

end CQC.Ray
