import CQC.AssembleForms
import CQC.ScaleFeature

/-! A set of rows describes seven features in a common basis.
An exchange permutes the rows. A change of scale multiplies each
row by its monomial of the two scale parameters. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix Finset CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing
open scoped Matrix ComplexOrder

abbrev Layout := Fin 7 → Row

namespace Layout

def Reads (L : Layout) (Z : Fin 7 → Mat B) (U V : Mat B) : Prop :=
  ∀ i, Price.linear Z (L i) = features U V i

def flip (L : Layout) : Layout := fun i => L (exchange i)
def scale (L : Layout) (a b : ℝ) : Layout := fun i => scaleAt a b i • L i

theorem base (U V : Mat B) : Reads coord (features U V) U V :=
  fun i => at_coord _ i

variable {L : Layout} {Z : Fin 7 → Mat B} {U V : Mat B}

theorem Reads.flip (h : Reads L Z U V) : Reads (Layout.flip L) Z V U := by
  intro i
  rw [Layout.flip,h]
  exact (exchanged_features U V i).symm

theorem Reads.scale (h : Reads L Z U V) (a b : ℝ) :
    Reads (Layout.scale L a b) Z (a • U) (b • V) := by
  intro i
  rw [Layout.scale,lin_scale,h,scaled_features]

theorem Reads.first (h : Reads L Z U V) : Price.linear Z (L 0) = U := h 0
theorem Reads.second (h : Reads L Z U V) : Price.linear Z (L 1) = V := h 1
theorem Reads.first_sq (h : Reads L Z U V) : Price.linear Z (L 2) = U*U := h 2
theorem Reads.second_sq (h : Reads L Z U V) : Price.linear Z (L 3) = V*V := h 3
theorem Reads.product (h : Reads L Z U V) : Price.linear Z (L 4) = symmProd U V := h 4

def pick : Fin 3 → Fin 7 := ![0,1,4]
def cell : Fin 3 → Fin 3 → Fin 7 := ![![2,4,5],![4,3,6],![5,6,0]]
def triple (U V : Mat B) : Fin 3 → Mat B := ![U,V,symmProd U V]

theorem triple_star (hu : U.IsHermitian) (hv : V.IsHermitian) :
    ∀ i, (triple U V i).IsHermitian := by
  intro i
  fin_cases i
  · exact hu
  · exact hv
  exact prod_star hu hv

theorem Reads.pick (h : Reads L Z U V) (i : Fin 3) :
    Price.linear Z (L (Layout.pick i)) = triple U V i := by
  rw [h]
  fin_cases i <;> rfl

theorem jordan_self (U : Mat B) : symmProd U U = U*U := by
  rw [symmProd]
  module

theorem Reads.cell (h : Reads L Z U V) (i j : Fin 3) (he : i ≠ 2 ∨ j ≠ 2) :
    Price.linear Z (L (Layout.cell i j)) = symmProd (triple U V i) (triple U V j) := by
  rw [h]
  fin_cases i <;> fin_cases j
  · exact (jordan_self U).symm
  · rfl
  · rfl
  · exact jordan_swap U V
  · exact (jordan_self V).symm
  · rfl
  · exact jordan_swap U _
  · exact jordan_swap V _
  · simp at he

end Layout
end CQC.Cover.Boxes
