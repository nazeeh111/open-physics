import CQC.DiskBand
import CQC.DiskGain
import CQC.DiskShift

/-! Cover the entire horizontal contact range of the first record.
The basic determinant is too weak on this band. The strengthened
curvature and moving tangent are tested separately. -/
namespace CQC.Cover.Boxes.Recorded.SampleDisk
open CQC.Cover.Grid CQC.Cover.Vertical CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Boxes.Recorded.Sweep

def around : I := ⟨115*(unit/512),119*(unit/512)⟩
def rmax : ℤ := 3*(unit/16)
def slope : ℤ := -3*unit
def ratio0 : ℤ := 7*(unit/8)
def basic (f : Frame) (i : I) := near f (J.zVar i) rmax 7
def boost (f : Frame) (i : I) := gain f (J.zVar i) rmax 7 ratio0
def relocate (f : Frame) (i : I) := moving f (J.zVar i) rmax 7 7 slope

set_option maxHeartbeats 32000000
set_option maxRecDepth 32768

theorem basic_rejected : test sample 7 basic around = false := by decide +kernel
theorem boost_ok : test sample 7 boost around = true := by decide +kernel
theorem shift_ok : test sample 7 relocate around = true := by decide +kernel

theorem around_iff {x : ℝ} : around.Has x ↔ 115/512 ≤ x ∧ x ≤ 119/512 := by
  change val (115*(unit/512)) ≤ x ∧ x ≤ val (119*(unit/512)) ↔ _
  norm_num [val,unit]

theorem contact_inside {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    around.Has (rB01_0001.x u) := by
  rw [around_iff]
  change 115/512 ≤ Geometry.coord 22641509 + u*(Geometry.coord 23038914-Geometry.coord 22641509) ∧
    Geometry.coord 22641509 + u*(Geometry.coord 23038914-Geometry.coord 22641509) ≤ 119/512
  norm_num [Geometry.coord]
  constructor <;> linarith only [hu.1,hu.2]

theorem near_record {u v x y : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (h₀ : 115/512 ≤ x) (h₁ : x ≤ 119/512)
    (hy : x^2+(rB01_0001.z v)^2*y^2 < 1) :
    0 ≤ ((boundedPlan (rB01_0001.atParam u v) (rB01_0001.atParam u v 0) 6).model
      (rB01_0001.x u) (rB01_0001.z v)).E x y := by
  have a : I.zeroOne.Has u := by simpa only [I.zeroOne,I.Has,val_zero,val_unit,Set.mem_Icc] using hu
  have b : I.zeroOne.Has v := by simpa only [I.zeroOne,I.Has,val_zero,val_unit,Set.mem_Icc] using hv
  have c := around_iff.mpr ⟨h₀,h₁⟩
  obtain ⟨w,hw,hX,hY,hx⟩ := J.coordinates a b c
  have e := rB01_0001.leaf_ok hw hX hY
  have hz := position hv rB01_0001
  have h : Correct boost := by
    intro f i h w S t y e _ ht hz hd
    exact gain_ok (a := rmax) (n := 7) (b := ratio0) e ht hz hd h
  apply cleared_ok _ _ hz
  exact test_ok (y := y) h boost_ok (ordinary_has e e.x e.z (e.p 0) 6) c hx hz hy

#print axioms basic_rejected
#print axioms boost_ok
#print axioms shift_ok
#print axioms contact_inside
#print axioms near_record

end CQC.Cover.Boxes.Recorded.SampleDisk
