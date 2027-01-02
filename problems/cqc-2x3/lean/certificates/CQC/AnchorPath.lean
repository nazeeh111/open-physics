import CQC.AnchorCriterion
import CQC.PrivateCorners

/-! A certificate for maximal pairs of ordered bias bounds. The input is
a path of omitted addresses. Pair each corner's height with the next
corner's width. A valid path suffices for every positive-width test.
This proof is independent of the number of rows in either list. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.Path
open CQC.Cover.Geometry
set_option maxRecDepth 131072
set_option maxHeartbeats 4000000

/-- Pair the first height with the more width, then move one step. -/
noncomputable def steps (i : Address) (is : List Address) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => Address → List (ℕ × ℕ))
    (fun _ => []) (fun j _ more k => (left j,bottom k) :: more j) is i

/-- The path must end on the diagonal. All its vertices are omitted. -/
noncomputable def blocked (s : List Address) (i : Address) (is : List Address) : Bool :=
  List.rec (motive := fun _ => Address → Bool)
    (fun k => !(Index.mask s).testBit k.val && decide (bottom k ≤ left k))
    (fun j _ more k => !(Index.mask s).testBit k.val && more j) is i

noncomputable def valid (s : List Address) (ps : List (ℕ × ℕ)) : Bool :=
  ps.all (fun p => decide (p.1^2 + p.2^2 < 8510000000000000 ∧ 0 < p.1 ∧ p.1 ≤ p.2)) &&
    (List.finRange 1753).all fun i => (Index.mask s).testBit i.val ||
      ps.all (fun p => decide (p.1 ≤ left i ∨ p.2 ≤ bottom i))

def Below (ps : List (ℕ × ℕ)) (A B : ℝ) : Prop :=
  ∃ p ∈ ps, A ≤ Geometry.coord p.1 ∧ B ≤ Geometry.coord p.2

variable {s : List Address} {i : Address} {is : List Address}
  {ps : List (ℕ × ℕ)} {A B : ℝ}

theorem obstruction (a : Avoids s A B) (out : (!(Index.mask s).testBit i.val) = true)
    (lt : Geometry.coord (left i) < A) : B ≤ Geometry.coord (bottom i) := by
  have e : i ∉ s := by
    intro m
    have b := (Index.bit s i).mpr m
    simp only [b, Bool.not_true, Bool.false_eq_true] at out
  exact (a i e).resolve_left (not_le.mpr lt)

theorem walk (h : blocked s i is = true) (avoid : Avoids s A B)
    (lt : Geometry.coord (left i) < A) (ord : A ≤ B) : Below (steps i is) A B := by
  induction is generalizing i with
  | nil =>
    change ((!(Index.mask s).testBit i.val) && decide (bottom i ≤ left i)) = true at h
    obtain ⟨out,diag⟩ := Bool.and_eq_true_iff.mp h
    have e := obstruction avoid out lt
    exact (not_le.mpr lt (ord.trans (e.trans (coord_mono (of_decide_eq_true diag))))).elim
  | cons j tail ih =>
    change ((!(Index.mask s).testBit i.val) && blocked s j tail) = true at h
    obtain ⟨out,more⟩ := Bool.and_eq_true_iff.mp h
    change Below ((left j,bottom i) :: steps j tail) A B
    rcases le_or_gt A (Geometry.coord (left j)) with le|hi
    · exact ⟨(left j,bottom i),List.mem_cons_self,le,obstruction avoid out lt⟩
    obtain ⟨p,hp,xa,zb⟩ := ih more hi
    exact ⟨p,List.mem_cons_of_mem _ hp,xa,zb⟩

theorem fits_step (h : valid s ps = true) {p : ℕ × ℕ} (hp : p ∈ ps) :
    Fits s (Geometry.coord p.1) (Geometry.coord p.2) := by
  unfold valid at h
  obtain ⟨sizeMask,cover⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨small,pos,ord⟩ := of_decide_eq_true (List.all_eq_true.mp sizeMask p hp)
  have size : Geometry.coord p.1 ^ 2 + Geometry.coord p.2 ^ 2 < 851/1000 := by
    have v : (p.1:ℝ)^2+(p.2:ℝ)^2 < 8510000000000000 := by exact_mod_cast small
    unfold Geometry.coord
    linarith only [v]
  refine fill ?_ ?_ (coord_mono ord) size
  · intro k out
    have a := List.all_eq_true.mp cover k (List.mem_finRange k)
    rw [Bool.or_eq_true,Index.bit] at a
    have b := List.all_eq_true.mp (a.resolve_left out) p hp
    rcases of_decide_eq_true b with e | e
    · exact .inl (coord_mono e)
    exact .inr (coord_mono e)
  unfold Geometry.coord
  positivity

theorem characterize (start : left i = 0) (miss : blocked s i is = true)
    (ok : valid s (steps i is) = true) (pos : 0 < A) (ord : A ≤ B) :
    Fits s A B ↔ Below (steps i is) A B := by
  constructor
  · intro h
    refine walk miss (stop Inventory.exposed h) ?_ ord
    simpa [start,Geometry.coord] using pos
  rintro ⟨p,hp,a,b⟩ x z hx ho xa zb
  exact fits_step ok hp x z hx ho (xa.trans a) (zb.trans b)

end CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.Path
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.Path.obstruction
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.Path.walk
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.Path.fits_step
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.Path.characterize
