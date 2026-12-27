import CQC.DiskSample
import CQC.DiskBounded

/-! A continuum consequence for one of the original records. The
horizontal interval and both rectangle coordinates are closed.
The vertical section is the entire open section of the disk. -/

namespace CQC.Cover.Boxes.Recorded.SampleDisk
open CQC.Cover.Grid CQC.Cover.Vertical CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Boxes.Recorded.Sweep

theorem strip {x : ℝ} (h₀ : -(1:ℝ)/2 ≤ x) (h₁ : x ≤ -(31:ℝ)/64) : band.Has x := by
  change val (-(unit/2)) ≤ x ∧ x ≤ val (-(unit/2)+unit/64)
  constructor
  · exact le_trans (by norm_num [unit,val]) h₀
  exact le_trans h₁ (by norm_num [unit,val])

theorem check_correct : Correct check := by
  intro f i h w S u y e hi hu hz hd
  exact far_ok (d := tangentStrip) (mode := .direct (.schur 0)) e hi hu hz hd h

theorem position {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (r : Entry) : 0 < r.z v := by
  have h := (Fifth.InBand.band r hv).lo
  have z : 0 < Geometry.coord r.region.low :=
    div_pos (by exact_mod_cast r.dimensions.2.1) (by norm_num)
  exact z.trans_le h

theorem bounded_band (r : Entry)
    (ok : test (let l := r.leaf I.zeroOne I.zeroOne; ordinary l.x l.z (l.p 0) l.p 6) 4 check band = true)
    {u v x y : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (h₀ : -(1:ℝ)/2 ≤ x) (h₁ : x ≤ -(31:ℝ)/64)
    (hy : x^2+(r.z v)^2*y^2 < 1) :
    0 ≤ ((boundedPlan (r.atParam u v) (r.atParam u v 0) 6).model (r.x u) (r.z v)).E x y := by
  have a : I.zeroOne.Has u := by simpa only [I.zeroOne,I.Has,val_zero,val_unit,Set.mem_Icc] using hu
  have b : I.zeroOne.Has v := by simpa only [I.zeroOne,I.Has,val_zero,val_unit,Set.mem_Icc] using hv
  have c := strip h₀ h₁
  obtain ⟨w,hw,hX,hY,hx⟩ := J.coordinates a b c
  have e := r.leaf_ok hw hX hY
  have hz := position hv r
  apply cleared_ok _ _ hz
  exact test_ok (y := y) check_correct ok (ordinary_has e e.x e.z (e.p 0) 6) c hx hz hy

theorem first_record {u v x y : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (h₀ : -(1:ℝ)/2 ≤ x) (h₁ : x ≤ -(31:ℝ)/64)
    (hy : x^2+(rB01_0001.z v)^2*y^2 < 1) :
    0 ≤ ((boundedPlan (rB01_0001.atParam u v) (rB01_0001.atParam u v 0) 6).model
      (rB01_0001.x u) (rB01_0001.z v)).E x y :=
  bounded_band rB01_0001 accepted hu hv h₀ h₁ hy

#print axioms first_record

end CQC.Cover.Boxes.Recorded.SampleDisk
