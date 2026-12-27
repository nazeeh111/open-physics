import CQC.BorderCertificate
import CQC.BorderCompression

/-! The row orders for the two tests of each of the three trial
systems. Only the small unrestricted test needs a further
congruence by the smaller mean. -/
namespace CQC.Cover.Boxes.TestMatrix
open CQC.Cover.Elimination

def wide : Base → Bool := ![true,true,true,true,true,false,false]
def four : Base → Bool := ![true,true,false,true,true,false,false]
def five : Base → Bool := ![true,true,false,true,true,false,true]

theorem not_wide : ∀ i, wide i = false → i = 5 ∨ i = 6 := by decide +kernel
theorem not_four : ∀ i, four i = false → i = 2 ∨ i = 5 ∨ i = 6 := by decide +kernel
theorem not_five : ∀ i, five i = false → i = 2 ∨ i = 5 := by decide +kernel

def bs : Selection Base (Fin 5) where
  keep := wide
  forward := ![0,1,2,3,4,0,0]
  back := ![0,1,2,3,4]
  read := by decide +kernel

def bl : Selection (Base ⊕ Fin 2) (Fin 9) where
  keep _ := true
  forward := Sum.elim ![0,1,2,3,4,5,6] ![7,8]
  back := ![.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inr 0,.inr 1]
  read := by decide +kernel

def ts : Selection Base (Fin 4) where
  keep := four
  forward := ![0,1,0,2,3,0,0]
  back := ![0,1,3,4]
  read := by decide +kernel

def tl : Selection (Base ⊕ Fin 1) (Fin 6) where
  keep := Sum.elim five (fun _ => true)
  forward := Sum.elim ![0,1,0,2,3,0,4] ![5]
  back := ![.inl 0,.inl 1,.inl 3,.inl 4,.inl 6,.inr 0]
  read := by decide +kernel

def us : Selection WithPivot (Fin 5) where
  keep := Sum.elim four (fun _ => true)
  forward := Sum.elim ![0,1,0,2,3,0,0] (fun _ => 4)
  back := ![.inl 0,.inl 1,.inl 3,.inl 4,.inr ()]
  read := by decide +kernel

def ul : Selection (WithPivot ⊕ Fin 2) (Fin 8) where
  keep := Sum.elim (Sum.elim five (fun _ => true)) (fun _ => true)
  forward := Sum.elim (Sum.elim ![0,1,0,2,3,0,4] (fun _ => 5)) ![6,7]
  back := ![.inl (.inl 0),.inl (.inl 1),.inl (.inl 3),.inl (.inl 4),
    .inl (.inl 6),.inl (.inr ()),.inr 0,.inr 1]
  read := by decide +kernel

noncomputable section

def diagonal (x : ℝ) (i : Fin 5) : ℝ := if i = 1 then x else 1

theorem diag_nonzero {x : ℝ} (hx : 0 < x) (i : Fin 5) : diagonal x i ≠ 0 := by
  unfold diagonal; split
  · exact hx.ne'
  exact one_ne_zero

def bSmall (b : Certificate 2) := compress bs (fun _ => 1) (small b)
def bLarge (b : Certificate 2) := compress bl (fun _ => 1) (main b)
def tSmall (b : Certificate 1) := compress ts (fun _ => 1) (small b)
def tLarge (b : Certificate 1) := compress tl (fun _ => 1) (main b)
def uSmall (b : Certificate 2) (x : ℝ) := compress us (diagonal x) (smallP b)
def uLarge (b : Certificate 2) := compress ul (fun _ => 1) (mainP b)

theorem bounded {b : Certificate 2} (hw : ∀ i, 0 < b.h i) (hp : 0 < b.pivot) (hk : b.k = 0)
    (hz : Quiet (small b) bs) (hs : positive (bSmall b)) (hl : positive (bLarge b)) : b.Valid :=
  valid_plain hw hp hk (decompress (sym_small b) hz (fun _ => one_ne_zero) hs)
    (decompress (sym_main b) (s := bl) (fun _ h => by cases h) (fun _ => one_ne_zero) hl)

theorem tail {b : Certificate 1} (hw : ∀ i, 0 < b.h i) (hp : 0 < b.pivot) (hk : b.k = 0)
    (hz : Quiet (small b) ts) (hy : Quiet (main b) tl)
    (hs : positive (tSmall b)) (hl : positive (tLarge b)) : b.Valid :=
  valid_plain hw hp hk (decompress (sym_small b) hz (fun _ => one_ne_zero) hs)
    (decompress (sym_main b) hy (fun _ => one_ne_zero) hl)

theorem unrestricted {b : Certificate 2} {x : ℝ} (hx : 0 < x)
    (hw : ∀ i, 0 < b.h i) (hp : 0 < b.pivot)
    (hz : Quiet (smallP b) us) (hy : Quiet (mainP b) ul)
    (hs : positive (uSmall b x)) (hl : positive (uLarge b)) : b.Valid :=
  valid_pivot hw hp (decompress (sym_smallP b) hz (diag_nonzero hx) hs)
    (decompress (sym_mainP b) hy (fun _ => one_ne_zero) hl)

end
end CQC.Cover.Boxes.TestMatrix
