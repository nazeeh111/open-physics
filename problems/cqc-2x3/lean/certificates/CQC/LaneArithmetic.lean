import CQC.LaneProduct
import CQC.LaneSigns

/-!
A single natural multiplication supplies all ten rounded coefficients.
The product is first reduced modulo the block length. We then prove a
signed congruence and check that no coefficient exceeded the allowed range.
-/
noncomputable section
namespace CQC.Cover.Grid.Lanes
open CQC.Cover.Packed
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

noncomputable def difference (x y : ℕ) : ℕ := (x + full - y % full) % full

noncomputable def shiftCosts := row (2^135 + 2^42)
noncomputable def joinAdd (x y : ℕ) := difference (x+y) center
noncomputable def joinSub (x y : ℕ) := difference (x+center) y
noncomputable def joint (x y : ℕ) :=
  difference (x*y+center*center+shiftCosts) ((x+y)*center)

theorem modular (x y : ℕ) :
    (difference x y : ℤ) ≡ (x:ℤ)-y [ZMOD (full:ℤ)] := by
  have le : y % full ≤ x + full :=
    (Nat.mod_lt y (by decide : 0 < full)).le.trans (Nat.le_add_left _ _)
  unfold difference
  rw [Int.natCast_emod,Int.natCast_sub le,Nat.cast_add,Int.natCast_emod]
  have a : (x:ℤ) + full ≡ (x:ℤ) [ZMOD (full:ℤ)] := by
    exact Int.add_emod_self
  have b : (y:ℤ) % full ≡ (y:ℤ) [ZMOD (full:ℤ)] := Int.emod_emod _ _
  exact (Int.emod_emod _ _).trans (a.sub b)

variable {p q : Quad} {x y : ℕ}

theorem bias (h : Fits x (digits p)) :
    (x:ℤ) = code (2^192) (digits p) + (center:ℤ) := by
  have h0 : (center:ℤ) = code (2^192) (fun _ : Fin 21 => 2^92) :=
    (repeated (by decide : 2^92 < (2:ℕ)^192)).1
  rw [h.1.1,code_add,h0]

theorem fits_of_mask {a : Digits}
    (lim : ∀ i, |a i| ≤ 2^94)
    (hm : (x:ℤ) ≡ code (2^192) a + (center:ℤ) [ZMOD (full:ℤ)])
    (valid : x &&& row (2^93-1) = x) : Fits x a := by
  have heq : (x:ℤ) ≡ code (2^192) (fun i => a i + 2^92) [ZMOD (full:ℤ)] := by
    have h0 : (center:ℤ) = code (2^192) (fun _ : Fin 21 => 2^92) :=
      (repeated (by decide : 2^92 < (2:ℕ)^192)).1
    rw [code_add,← h0]
    exact hm
  have small (i) : |a i + 2^92| ≤ 2^188 := by
    have := abs_le.mp (lim i)
    rw [abs_le]
    constructor <;> omega
  have recov := recover heq small (by decide : 93 ≤ 136) valid
  refine ⟨recov.1,fun i => ?_⟩
  have lo : 0 ≤ a i+2^92 := (recov.1.2 i).1
  have hi : a i+2^92 < 2^93 := recov.2 i
  omega

theorem addition (h : Fits x (digits p)) (k : Fits y (digits q))
    (ok : joinAdd x y &&& row (2^93-1) = joinAdd x y) :
    Fits (joinAdd x y) (digits (p+q)) := by
  rw [add_digits]
  refine fits_of_mask (fun i => ?_) ?_ ok
  · have a := h.2 i
    have b := k.2 i
    rw [abs_le]
    constructor <;> omega
  · have a := modular (x+y) center
    rw [Nat.cast_add,bias h,bias k] at a
    unfold joinAdd
    rw [code_add]
    convert a using 1
    ring

theorem subtraction (h : Fits x (digits p)) (k : Fits y (digits q))
    (ok : joinSub x y &&& row (2^93-1) = joinSub x y) :
    Fits (joinSub x y) (digits (p + -q)) := by
  rw [sub_digits]
  refine fits_of_mask (fun i => ?_) ?_ ok
  · have a := h.2 i
    have b := k.2 i
    rw [abs_le]
    constructor <;> omega
  · have a := modular (x+center) y
    rw [Nat.cast_add,bias h,bias k] at a
    unfold joinSub
    rw [code_sub]
    convert a using 1
    ring

theorem raw_modular (h : Fits x (digits p)) (k : Fits y (digits q)) :
    (joint x y : ℤ) ≡ code (2^192) (fun i => digits (p.raw q) i + (2^135+2^42))
      [ZMOD (full:ℤ)] := by
  have a := modular (x*y+center*center+shiftCosts) ((x+y)*center)
  have b := raw_product (2^192) p q
  have eq : ((full : ℕ):ℤ) = ((2:ℤ)^192)^21 := by unfold full; push_cast
  rw [← eq] at b
  have sh : (shiftCosts:ℤ) =
      code (2^192) (fun _ : Fin 21 => 2^135+2^42) :=
    (repeated (by decide : 2^135+2^42 < (2:ℕ)^192)).1
  rw [code_add,← sh]
  simp only [Nat.cast_mul,Nat.cast_add,bias h,bias k] at a
  apply a.trans
  convert b.add (Int.ModEq.refl (n := (full:ℤ)) (shiftCosts:ℤ)) using 1
  ring

theorem multiply (h : Fits x (digits p)) (k : Fits y (digits q))
    (ok : joint x y &&& row (2^136-1) = joint x y) :
    Fits (slice (joint x y) 43 93) (digits (p*q)) := by
  let a := fun i => digits (p.raw q) i + (2^135+2^42)
  have small (i) : |a i| ≤ 2^188 := by
    have lo (p : Quad) (u : ℕ) (hu : Fits u (digits p)) : Small p := fun j =>
      abs_le.mpr ⟨(hu.2 j).1,(hu.2 j).2.le⟩
    have lim := abs_le.mp (raw_bound (lo p x h) (lo q y k) i)
    unfold a
    rw [abs_le]
    constructor <;> omega
  have caught := recover (raw_modular h k) small (by decide : 136 ≤ 136) ok
  have res := caught.1.slice_eq (by decide : 43+93 ≤ 192)
  have bounds (i) : 0 ≤ a i ∧ a i < 2^136 := ⟨(caught.1.2 i).1,caught.2 i⟩
  have round (i) : a i / 2^43 % 2^93 = nearest (digits (p.raw q) i) + 2^92 := by
    have ib := bounds i
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    unfold a nearest unit
    omega
  change Fits _ (digits ((p.raw q).map nearest))
  rw [round_digits]
  constructor
  · rw [← funext round]
    exact res
  intro i
  have hl := bounds i
  unfold a at hl
  simp only [nearest,unit]
  omega

end CQC.Cover.Grid.Lanes
#print axioms CQC.Cover.Grid.Lanes.modular
#print axioms CQC.Cover.Grid.Lanes.bias
#print axioms CQC.Cover.Grid.Lanes.fits_of_mask
#print axioms CQC.Cover.Grid.Lanes.addition
#print axioms CQC.Cover.Grid.Lanes.subtraction
#print axioms CQC.Cover.Grid.Lanes.raw_modular
#print axioms CQC.Cover.Grid.Lanes.multiply
