import CQC.AnchorCriterion
import CQC.PrivateCorners

/-! The exact frontier of simultaneous readout bounds.
The order here is by increasing smaller bias, hence decreasing larger
bias. The last obstruction is on the diagonal. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor
open CQC.Cover.Geometry
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

noncomputable def limits : List (ℕ × ℕ) :=
  [(2000000,88800000),
   (9000000,88000000),
   (12000000,83000000),
   (15000000,78000000),
   (16000000,68000000),
   (19500000,60000000),
   (22641509,40000000),
   (23436320,29916666),
   (24628536,27666666),
   (25025942,25999999),
   (25423348,25666666)]

noncomputable def witnesses : List (Address × ℕ × ℕ) :=
  [(993,0,88800000),
   (998,2000000,88000000),
   (856,9000000,83000000),
   (879,12000000,78000000),
   (587,15000000,68000000),
   (601,16000000,60000000),
   (217,19500000,40000000),
   (7,22641509,29916666),
   (26,23436320,27666666),
   (47,24628536,25999999),
   (51,25025942,25666666),
   (58,25423348,25423348)]

def clear (s : List Address) : Bool :=
  (List.finRange 1753).all fun i => (Index.mask s).testBit i.val ||
    limits.all (fun p => decide (p.1 ≤ left i ∨ p.2 ≤ bottom i))

def authentic (s : List Address) : Bool :=
  witnesses.all (fun t => !(Index.mask s).testBit t.1.val &&
    decide (left t.1 = t.2.1 ∧ bottom t.1 = t.2.2))

def Within (A B : ℝ) : Prop :=
  ∃ p ∈ limits, A ≤ Geometry.coord p.1 ∧ B ≤ Geometry.coord p.2

theorem bounds : ∀ p ∈ limits,
    p.1^2+p.2^2 < 8510000000000000 ∧ 0 < p.1 ∧ p.1 ≤ p.2 := by decide +kernel

variable {s : List Address} {A B : ℝ}

theorem tight_upper (h : clear s = true) {p : ℕ × ℕ} (hp : p ∈ limits) :
    Fits s (Geometry.coord p.1) (Geometry.coord p.2) := by
  obtain ⟨small,pos,ord⟩ := bounds p hp
  have size : Geometry.coord p.1 ^ 2 + Geometry.coord p.2 ^ 2 < 851/1000 := by
    have v : (p.1:ℝ)^2+(p.2:ℝ)^2 < 8510000000000000 := by exact_mod_cast small
    unfold Geometry.coord
    linarith only [v]
  refine fill ?_ ?_ (coord_mono ord) size
  · intro i out
    have a := List.all_eq_true.mp h i (List.mem_finRange i)
    rw [Bool.or_eq_true,Index.bit] at a
    have b := List.all_eq_true.mp (a.resolve_left out) p hp
    rcases of_decide_eq_true b with e | e
    · exact .inl (coord_mono e)
    exact .inr (coord_mono e)
  unfold Geometry.coord
  positivity

theorem witness {i : Address} {x z : ℕ} (cert : authentic s = true)
    (a : Avoids s A B) (hi : (i,x,z) ∈ witnesses) :
    A ≤ Geometry.coord x ∨ B ≤ Geometry.coord z := by
  have p := List.all_eq_true.mp cert (i,x,z) hi
  have h : (!(Index.mask s).testBit i.val) = true ∧ (left i = x ∧ bottom i = z) := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using p
  have e : i ∉ s := by
    intro m
    have b := (Index.bit s i).mpr m
    simp only [b, Bool.not_true, Bool.false_eq_true] at h
    exact h.1
  simpa only [h.2.1,h.2.2] using a i e

/-- Every bound with positive width is contained in one of the eleven. -/
theorem exhaustive (cert : authentic s = true) (avoid : Avoids s A B)
    (pos : 0 < A) (ord : A ≤ B) : Within A B := by
  have a0 : Geometry.coord 0 < A := by simpa [Geometry.coord] using pos
  have b0 := (witness (i := 993) (x := 0) (z := 88800000)
    cert avoid (by decide +kernel)).resolve_left (not_le.mpr a0)
  rcases le_or_gt A (Geometry.coord 2000000) with le | a1
  · exact ⟨(2000000,88800000),by decide +kernel,le,b0⟩
  have b1 := (witness (i := 998) (x := 2000000) (z := 88000000)
    cert avoid (by decide +kernel)).resolve_left (not_le.mpr a1)
  rcases le_or_gt A (Geometry.coord 9000000) with le | a2
  · exact ⟨(9000000,88000000),by decide +kernel,le,b1⟩
  have b2 := (witness (i := 856) (x := 9000000) (z := 83000000)
    cert avoid (by decide +kernel)).resolve_left (not_le.mpr a2)
  rcases le_or_gt A (Geometry.coord 12000000) with le | a3
  · exact ⟨(12000000,83000000),by decide +kernel,le,b2⟩
  have b3 := (witness (i := 879) (x := 12000000) (z := 78000000)
    cert avoid (by decide +kernel)).resolve_left (not_le.mpr a3)
  rcases le_or_gt A (Geometry.coord 15000000) with le | a4
  · exact ⟨(15000000,78000000),by decide +kernel,le,b3⟩
  have b4 := (witness (i := 587) (x := 15000000) (z := 68000000)
    cert avoid (by decide +kernel)).resolve_left (not_le.mpr a4)
  rcases le_or_gt A (Geometry.coord 16000000) with le | a5
  · exact ⟨(16000000,68000000),by decide +kernel,le,b4⟩
  have b5 := (witness (i := 601) (x := 16000000) (z := 60000000)
    cert avoid (by decide +kernel)).resolve_left (not_le.mpr a5)
  rcases le_or_gt A (Geometry.coord 19500000) with le | a6
  · exact ⟨(19500000,60000000),by decide +kernel,le,b5⟩
  have b6 := (witness (i := 217) (x := 19500000) (z := 40000000)
    cert avoid (by decide +kernel)).resolve_left (not_le.mpr a6)
  rcases le_or_gt A (Geometry.coord 22641509) with le | a7
  · exact ⟨(22641509,40000000),by decide +kernel,le,b6⟩
  have b7 := (witness (i := 7) (x := 22641509) (z := 29916666)
    cert avoid (by decide +kernel)).resolve_left (not_le.mpr a7)
  rcases le_or_gt A (Geometry.coord 23436320) with le | a8
  · exact ⟨(23436320,29916666),by decide +kernel,le,b7⟩
  have b8 := (witness (i := 26) (x := 23436320) (z := 27666666)
    cert avoid (by decide +kernel)).resolve_left (not_le.mpr a8)
  rcases le_or_gt A (Geometry.coord 24628536) with le | a9
  · exact ⟨(24628536,27666666),by decide +kernel,le,b8⟩
  have b9 := (witness (i := 47) (x := 24628536) (z := 25999999)
    cert avoid (by decide +kernel)).resolve_left (not_le.mpr a9)
  rcases le_or_gt A (Geometry.coord 25025942) with le | a10
  · exact ⟨(25025942,25999999),by decide +kernel,le,b9⟩
  have b10 := (witness (i := 51) (x := 25025942) (z := 25666666)
    cert avoid (by decide +kernel)).resolve_left (not_le.mpr a10)
  rcases le_or_gt A (Geometry.coord 25423348) with le | a11
  · exact ⟨(25423348,25666666),by decide +kernel,le,b10⟩
  have hx := (witness (i := 58) (x := 25423348) (z := 25423348)
    cert avoid (by decide +kernel)).resolve_left (not_le.mpr a11)
  exact (not_le.mpr a11 (ord.trans hx)).elim

theorem exact_limits (cert : authentic s = true) (ok : clear s = true)
    (pos : 0 < A) (ord : A ≤ B) : Fits s A B ↔ Within A B := by
  constructor
  · exact fun h => exhaustive cert (stop Inventory.exposed h) pos ord
  rintro ⟨p,hp,a,b⟩ x z hx ho xa zb
  exact tight_upper ok hp x z hx ho (xa.trans a) (zb.trans b)

end CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.bounds
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.tight_upper
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.witness
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.exhaustive
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.exact_limits
