import CQC.RayCoordinates

/-! The nine real coordinates of the displaced parity basis.
These are the two triples of real rational Jordan forms used in
the certificate for the coordinate and Fourier measurements. -/

noncomputable section
namespace CQC.Ray
open Finset

abbrev Grid := Fin 3 × Fin 3

def firstGrid (i : Fin 3) (r s : Grid) : ℝ :=
  if r.1 = s.1 then
    if r.1 = i then 1/3 else (if r.2 = s.2 then 1/3 else -1/6)
  else 0

def otherGrid (i : Fin 3) (r s : Grid) : ℝ :=
  firstGrid i r.swap s.swap

def row (i j : Fin 3) (x : Grid → ℝ) : ℝ :=
  let a := x (j,0)
  let b := x (j,1)
  let c := x (j,2)
  if j = i then (a+b+c)^2/3 else ((a-b)^2+(b-c)^2+(c-a)^2)/6

theorem row_positive (i j : Fin 3) (x : Grid → ℝ) :
    0 ≤ row i j x := by
  dsimp only [row]
  split <;> positivity

theorem row_expansion (i : Fin 3) (x : Grid → ℝ) :
    bil (firstGrid i) x x = ∑ j, row i j x := by
  rw [bil,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  have e (k : Fin 3) :
      (∑ t, x (j,k) * firstGrid i (j,k) t * x t) =
      ∑ m, x (j,k) * firstGrid i (j,k) (j,m) * x (j,m) := by
    rw [Fintype.sum_prod_type, sum_eq_single j]
    · intro v _ hv
      simp [firstGrid,Ne.symm hv]
    · simp
  simp only [e,Fin.sum_univ_three]
  by_cases he : j = i
  · simp [row,firstGrid,he]
    ring
  · have n02 : (0:Fin 3) ≠ 2 := by decide
    have n12 : (1:Fin 3) ≠ 2 := by decide
    have n01 : (0:Fin 3) ≠ 1 := by decide
    simp [row,firstGrid,he,n01,n12,n02,n01.symm,n12.symm,n02.symm]
    ring

theorem rows_sum (j : Fin 3) (x : Grid → ℝ) :
    (∑ i, row i j x) = ∑ k : Fin 3, x (j,k)^2 := by
  have hx (a b : ℝ) : (∑ i : Fin 3, if j = i then a else b) = a + 2*b := by
    have hv (i : Fin 3) : (if j = i then a else b) =
        (if j = i then a-b else 0)+b := by
      split <;> ring
    simp_rw [hv]
    rw [sum_add_distrib]
    simp
    ring
  dsimp only [row]
  rw [hx,Fin.sum_univ_three]
  ring

theorem first_resolution : Resolution firstGrid where
  pos i x := by
    rw [row_expansion]
    exact sum_nonneg fun j _ => row_positive i j x
  total x := by
    simp only [row_expansion]
    rw [sum_comm,Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ => rows_sum j x

theorem swap_grid (i : Fin 3) (x : Grid → ℝ) :
    bil (otherGrid i) x x =
      bil (firstGrid i) (fun a => x a.swap) (fun a => x a.swap) := by
  let e := Equiv.prodComm (Fin 3) (Fin 3)
  unfold bil
  apply Fintype.sum_equiv e
  intro j
  apply Fintype.sum_equiv e
  intro k
  rfl

theorem other_resolution : Resolution otherGrid where
  pos i x := by
    rw [swap_grid]
    apply first_resolution.pos
  total x := by
    simp only [swap_grid]
    rw [first_resolution.total]
    exact Fintype.sum_equiv (Equiv.prodComm (Fin 3) (Fin 3)) _ _ fun i => rfl

theorem normalized_grid {δ : Type*} [Fintype δ] {L β : ℝ}
    (C : Certificate δ (weighted firstGrid otherGrid β) L) (hL : 0 < L) (hβ : 0 ≤ β)
    (x y : Grid → ℝ) (h : joint x y = Form.idForm) :
    1 + β - L ≤ cost (fun i => subform (firstGrid i) x y) +
      β * cost (fun i => subform (otherGrid i) x y) :=
  frame_bound C (realize first_resolution other_resolution x y h β) hL hβ

end CQC.Ray
