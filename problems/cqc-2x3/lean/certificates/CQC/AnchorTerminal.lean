import CQC.AnchorPath

/-! If the last omitted corner lies strictly above the diagonal, its
height bounds both coordinates of every remaining ordered pair. Thus
the last step reaches the diagonal at that height. No rectangle need
have its left edge at the last height. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.Path.Terminal
open CQC.Cover.Geometry
set_option maxRecDepth 131072
set_option maxHeartbeats 4000000

noncomputable def steps (i : Address) (is : List Address) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => Address → List (ℕ × ℕ))
    (fun k => [(bottom k,bottom k)]) (fun j _ more k => (left j,bottom k) :: more j) is i

/-- All the corners along the path belong to omitted rectangles. -/
noncomputable def blocked (s : List Address) (i : Address) (is : List Address) : Bool :=
  List.rec (motive := fun _ => Address → Bool)
    (fun k => !(Index.mask s).testBit k.val)
    (fun j _ more k => !(Index.mask s).testBit k.val && more j) is i

variable {s : List Address} {i : Address} {is : List Address}
  {A B : ℝ}

theorem walk (h : blocked s i is = true) (avoid : Avoids s A B)
    (lt : Geometry.coord (left i) < A) (ord : A ≤ B) : Below (steps i is) A B := by
  induction is generalizing i with
  | nil =>
    have e := obstruction (i := i) avoid h lt
    exact ⟨(bottom i,bottom i),List.mem_cons_self,ord.trans e,e⟩
  | cons j tail ih =>
    change ((!(Index.mask s).testBit i.val) && blocked s j tail) = true at h
    obtain ⟨out,more⟩ := Bool.and_eq_true_iff.mp h
    change Below ((left j,bottom i) :: steps j tail) A B
    rcases le_or_gt A (Geometry.coord (left j)) with le|hi
    · exact ⟨(left j,bottom i),List.mem_cons_self,le,obstruction avoid out lt⟩
    obtain ⟨p,hp,xa,zb⟩ := ih more hi
    exact ⟨p,List.mem_cons_of_mem _ hp,xa,zb⟩

theorem characterize (start : left i = 0) (miss : blocked s i is = true)
    (ok : valid s (steps i is) = true) (pos : 0 < A) (ord : A ≤ B) :
    Fits s A B ↔ Below (steps i is) A B := by
  constructor
  · intro h
    refine walk miss (stop Inventory.exposed h) ?_ ord
    simpa [start,Geometry.coord] using pos
  rintro ⟨p,hp,a,b⟩ x z hx ho xa zb
  exact fits_step ok hp x z hx ho (xa.trans a) (zb.trans b)

end CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.Path.Terminal
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.Path.Terminal.walk
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.Path.Terminal.characterize
