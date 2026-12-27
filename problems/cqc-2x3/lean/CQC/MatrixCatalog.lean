import CQC.MatrixZeros
import CQC.TileRoute

/-! Exact zero patterns in the fixed comparison catalogue.
The second matrix in the unrestricted test can couple the two
discarded rows only to index 1. All indices here start at zero. -/
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace CQC.Cover.Boxes.Recorded.Masks
open Fixed Finset

def bData : BoundedLabel → Entries
  | .B01 => B01.nData
  | .B02 => B02.nData
  | .B03 => B03.nData
  | .B04 => B04.nData
  | .B05 => B05.nData
  | .B06 => B06.nData
  | .B07 => B07.nData
  | .B08 => B08.nData
  | .B09 => B09.nData
  | .B10 => B10.nData
  | .B11 => B11.nData
  | .B12 => B12.nData
  | .B13 => B13.nData
  | .B14 => B14.nData
  | .B15 => B15.nData
  | .B16 => B16.nData
  | .B17 => B17.nData
  | .B18 => B18.nData
  | .B19 => B19.nData
  | .B20 => B20.nData
  | .B21 => B21.nData
  | .B22 => B22.nData
  | .B23 => B23.nData
  | .B24 => B24.nData
  | .B25 => B25.nData
  | .B26 => B26.nData
  | .B27 => B27.nData
  | .B28 => B28.nData
  | .B29 => B29.nData
  | .B30 => B30.nData
  | .B31 => B31.nData
  | .B32 => B32.nData
  | .B33 => B33.nData
  | .B34 => B34.nData
  | .B35 => B35.nData
  | .B36 => B36.nData
  | .B37 => B37.nData
  | .B38 => B38.nData
  | .B39 => B39.nData
  | .B40 => B40.nData
  | .B41 => B41.nData
  | .B42 => B42.nData
  | .B43 => B43.nData
  | .B44 => B44.nData

def nData : FreeLabel → Entries
  | .T01 => T01.nData
  | .T02 => T02.nData
  | .T03 => T03.nData
  | .T04 => T04.nData
  | .T05 => T05.nData
  | .T06 => T06.nData
  | .T07 => T07.nData
  | .T08 => T08.nData
  | .T09 => T09.nData
  | .U01 => U01.nData
  | .U02 => U02.nData
  | .U03 => U03.nData
  | .U04 => U04.nData
  | .U05 => U05.nData
  | .U06 => U06.nData
  | .U07 => U07.nData
  | .U08 => U08.nData
  | .U09 => U09.nData
  | .U10 => U10.nData
  | .U11 => U11.nData
  | .U12 => U12.nData
  | .U13 => U13.nData
  | .U14 => U14.nData
  | .U15 => U15.nData
  | .U16 => U16.nData
  | .U17 => U17.nData
  | .U18 => U18.nData
  | .U19 => U19.nData
  | .U20 => U20.nData
  | .U21 => U21.nData
  | .U22 => U22.nData
  | .U23 => U23.nData
  | .U24 => U24.nData

def dData : FreeLabel → Entries
  | .T01 => T01.dData
  | .T02 => T02.dData
  | .T03 => T03.dData
  | .T04 => T04.dData
  | .T05 => T05.dData
  | .T06 => T06.dData
  | .T07 => T07.dData
  | .T08 => T08.dData
  | .T09 => T09.dData
  | .U01 => U01.dData
  | .U02 => U02.dData
  | .U03 => U03.dData
  | .U04 => U04.dData
  | .U05 => U05.dData
  | .U06 => U06.dData
  | .U07 => U07.dData
  | .U08 => U08.dData
  | .U09 => U09.dData
  | .U10 => U10.dData
  | .U11 => U11.dData
  | .U12 => U12.dData
  | .U13 => U13.dData
  | .U14 => U14.dData
  | .U15 => U15.dData
  | .U16 => U16.dData
  | .U17 => U17.dData
  | .U18 => U18.dData
  | .U19 => U19.dData
  | .U20 => U20.dData
  | .U21 => U21.dData
  | .U22 => U22.dData
  | .U23 => U23.dData
  | .U24 => U24.dData

def zeros (p : Entries) (i : Fin 7) : Bool :=
  decide (∀ j, p i j = 0 ∧ p j i = 0)

def isolated (p : Entries) (i : Fin 7) : Bool :=
  decide (p i 1 = p 1 i ∧ ∀ j, j ≠ 1 → p i j = 0 ∧ p j i = 0)

theorem bounded_data : ∀ i, zeros (bData i) 5 = true ∧ zeros (bData i) 6 = true := by
  decide +kernel

theorem free_data : ∀ i, zeros (nData i) 2 = true ∧ zeros (nData i) 5 = true ∧
    zeros (nData i) 6 = true := by
  decide +kernel

theorem sparse_data : ∀ i, isolated (dData i) 2 = true ∧ isolated (dData i) 5 = true := by
  decide +kernel

noncomputable section

theorem readB (i : BoundedLabel) : i.atom.N = decode (bData i) := by cases i <;> rfl
theorem readN (i : FreeLabel) : i.atom.N = decode (nData i) := by cases i <;> rfl
theorem readD (i : FreeLabel) : i.atom.D = decode (dData i) := by cases i <;> rfl

def Leg (A : Coeff) (i : Fin 7) : Prop :=
  A i 1 = A 1 i ∧ ∀ j, j ≠ 1 → A i j = 0 ∧ A j i = 0

theorem decode_zeros {p : Entries} {i : Fin 7} (h : zeros p i = true) :
    Silent (decode p) i := by
  rw [zeros,decide_eq_true_eq] at h
  intro j
  simp [decode,(h j).1,(h j).2]

theorem decode_leg {p : Entries} {i : Fin 7} (h : isolated p i = true) :
    Leg (decode p) i := by
  rw [isolated,decide_eq_true_eq] at h
  refine ⟨by rw [decode,decode,h.1],?_⟩
  intro j hj
  simp [decode,(h.2 j hj).1,(h.2 j hj).2]

theorem bounded_zero (a : BoundedLabel) {i : Fin 7} (hi : i = 5 ∨ i = 6) :
    Silent a.atom.N i := by
  rw [readB]
  apply decode_zeros
  rcases hi with rfl|rfl
  · exact (bounded_data a).1
  exact (bounded_data a).2

theorem free_zero (a : FreeLabel) {i : Fin 7} (hi : i = 2 ∨ i = 5 ∨ i = 6) :
    Silent a.atom.N i := by
  rw [readN]
  apply decode_zeros
  rcases hi with rfl|rfl|rfl
  · exact (free_data a).1
  · exact (free_data a).2.1
  exact (free_data a).2.2

theorem free_leg (a : FreeLabel) {i : Fin 7} (hi : i = 2 ∨ i = 5) :
    Leg a.atom.D i := by
  rw [readD]
  apply decode_leg
  rcases hi with rfl|rfl
  · exact (sparse_data a).1
  exact (sparse_data a).2

end
end CQC.Cover.Boxes.Recorded.Masks
