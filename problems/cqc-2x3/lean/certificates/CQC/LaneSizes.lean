import CQC.LaneProduct
import CQC.LaneSigns

/-!
Masked sums for the magnitude of the constant, linear and quadratic
parts. Reduction modulo the radix minus one accumulates one copy of
each coefficient. A size bound proves there is no wraparound.
-/
noncomputable section
namespace CQC.Cover.Grid.Lanes
open CQC.Cover.Packed
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

noncomputable def linearMask : ℕ := (2^93-1)*((2^192)^7+(2^192)^8+(2^192)^10)
noncomputable def squareMask : ℕ := (2^93-1)*((2^192)^14+(2^192)^15+(2^192)^16+
    (2^192)^17+(2^192)^18+(2^192)^20)

noncomputable def lin (x : ℕ) := sumBits (magnitude x &&& linearMask)
noncomputable def sq (x : ℕ) := sumBits (magnitude x &&& squareMask)
noncomputable def size (x : ℕ) := sumBits (magnitude x)

noncomputable def linearOnly (p : Quad) : Quad :=
  ⟨0,|p.dx|,|p.dy|,|p.dz|,0,0,0,0,0,0⟩

noncomputable def squareOnly (p : Quad) : Quad :=
  ⟨0,0,0,0,|p.xx|,|p.xy|,|p.yy|,|p.xz|,|p.yz|,|p.zz|⟩

theorem small_abs {p : Quad} {x : ℕ} (h : Fits x (digits p)) :
    Small p := by
  intro i
  exact abs_le.mpr ⟨(h.2 i).1,(h.2 i).2.le⟩

theorem digit_bounds {p : Quad} (h : Small p) :
    p.linearSize ≤ 3*2^92 ∧ p.squareSize ≤ 6*2^92 ∧ p.size ≤ 10*2^92 := by
  have h0 : |p.a| ≤ 2^92 := h 0
  have h7 : |p.dx| ≤ 2^92 := h 7
  have h8 : |p.dy| ≤ 2^92 := h 8
  have h10 : |p.dz| ≤ 2^92 := h 10
  have h14 : |p.xx| ≤ 2^92 := h 14
  have h15 : |p.xy| ≤ 2^92 := h 15
  have h16 : |p.yy| ≤ 2^92 := h 16
  have h17 : |p.xz| ≤ 2^92 := h 17
  have h18 : |p.yz| ≤ 2^92 := h 18
  have h20 : |p.zz| ≤ 2^92 := h 20
  unfold Quad.size Quad.linearSize Quad.squareSize
  omega

private theorem maskOn {x : ℤ} (h : |x| ≤ 2^92) :
    (((|x|.toNat &&& ((2:ℤ)^93-1).toNat) : ℕ) : ℤ) = |x| := by
  have lt : |x|.toNat < 2^93 := by omega
  change ((|x|.toNat &&& 2^93-1 : ℕ) : ℤ) = _
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow lt,Int.toNat_of_nonneg (abs_nonneg _)]

private theorem maskOff (x : ℤ) : (((|x|.toNat &&& (0:ℤ).toNat) : ℕ) : ℤ) = 0 := by
  simp

private theorem lin_mask : Holds linearMask
    (digits ⟨0,2^93-1,2^93-1,2^93-1,0,0,0,0,0,0⟩) := by
  constructor <;> decide +kernel

private theorem sq_mask : Holds squareMask
    (digits ⟨0,0,0,0,2^93-1,2^93-1,2^93-1,2^93-1,2^93-1,2^93-1⟩) := by
  constructor <;> decide +kernel

variable {p : Quad} {x : ℕ}

theorem lin_eq (h : Fits x (digits p)) : (lin x : ℤ) = p.linearSize := by
  have ok : Holds (magnitude x &&& linearMask) (digits (linearOnly p)) := by
    have t := h.mag.intersect lin_mask
    have same : (fun i => (((|digits p i|.toNat &&& (digits
        ⟨0,2^93-1,2^93-1,2^93-1,0,0,0,0,0,0⟩ i).toNat) : ℕ) : ℤ)) = digits (linearOnly p) := by
      funext i
      fin_cases i
      · exact maskOff (digits p 0)
      · exact maskOff (digits p 1)
      · exact maskOff (digits p 2)
      · exact maskOff (digits p 3)
      · exact maskOff (digits p 4)
      · exact maskOff (digits p 5)
      · exact maskOff (digits p 6)
      · exact maskOn (small_abs h 7)
      · exact maskOn (small_abs h 8)
      · exact maskOff (digits p 9)
      · exact maskOn (small_abs h 10)
      · exact maskOff (digits p 11)
      · exact maskOff (digits p 12)
      · exact maskOff (digits p 13)
      · exact maskOff (digits p 14)
      · exact maskOff (digits p 15)
      · exact maskOff (digits p 16)
      · exact maskOff (digits p 17)
      · exact maskOff (digits p 18)
      · exact maskOff (digits p 19)
      · exact maskOff (digits p 20)
    rw [← same]
    exact t
  have val : code 1 (digits (linearOnly p)) = p.linearSize := by
    rw [formula]
    simp only [first,second,linearOnly,Quad.linearSize]
    ring
  have bounded := (digit_bounds (small_abs h)).1
  exact (ok.total (val.trans_lt (bounded.trans_lt (by decide)))).trans val

theorem sq_eq (h : Fits x (digits p)) : (sq x : ℤ) = p.squareSize := by
  have ok : Holds (magnitude x &&& squareMask) (digits (squareOnly p)) := by
    have t := h.mag.intersect sq_mask
    have same : (fun i => (((|digits p i|.toNat &&& (digits
        ⟨0,0,0,0,2^93-1,2^93-1,2^93-1,2^93-1,2^93-1,2^93-1⟩ i).toNat) : ℕ) : ℤ)) = digits (squareOnly p) := by
      funext i
      fin_cases i
      · exact maskOff (digits p 0)
      · exact maskOff (digits p 1)
      · exact maskOff (digits p 2)
      · exact maskOff (digits p 3)
      · exact maskOff (digits p 4)
      · exact maskOff (digits p 5)
      · exact maskOff (digits p 6)
      · exact maskOff (digits p 7)
      · exact maskOff (digits p 8)
      · exact maskOff (digits p 9)
      · exact maskOff (digits p 10)
      · exact maskOff (digits p 11)
      · exact maskOff (digits p 12)
      · exact maskOff (digits p 13)
      · exact maskOn (small_abs h 14)
      · exact maskOn (small_abs h 15)
      · exact maskOn (small_abs h 16)
      · exact maskOn (small_abs h 17)
      · exact maskOn (small_abs h 18)
      · exact maskOff (digits p 19)
      · exact maskOn (small_abs h 20)
    rw [← same]
    exact t
  have val : code 1 (digits (squareOnly p)) = p.squareSize := by
    rw [formula]
    simp only [first,second,squareOnly,Quad.squareSize]
    ring
  have bounded := (digit_bounds (small_abs h)).2.1
  exact (ok.total (val.trans_lt (bounded.trans_lt (by decide)))).trans val

theorem size_eq (h : Fits x (digits p)) : (size x : ℤ) = p.size := by
  have eq : (fun i => |digits p i|) = digits (p.map (fun v => |v|)) := by
    funext i
    fin_cases i <;> rfl
  have val : code 1 (fun i => |digits p i|) = p.size := by
    rw [eq,formula]
    simp only [first,second,Quad.map,Quad.size,Quad.linearSize,Quad.squareSize]
    ring
  have bounded := (digit_bounds (small_abs h)).2.2
  exact (h.mag.total (val.trans_lt (bounded.trans_lt (by decide)))).trans val

end CQC.Cover.Grid.Lanes
#print axioms CQC.Cover.Grid.Lanes.small_abs
#print axioms CQC.Cover.Grid.Lanes.digit_bounds
#print axioms CQC.Cover.Grid.Lanes.lin_eq
#print axioms CQC.Cover.Grid.Lanes.sq_eq
#print axioms CQC.Cover.Grid.Lanes.size_eq
