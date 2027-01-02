import CQC.LaneShortcut
import CQC.SparseWeight

/-! An ordered traversal of the nonzero comparison labels. The sum of
packed jets is computed as a list fold, so there is no requirement that
the checked arithmetic extend to a monoid on bad machine words. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Fragments.PackedSum
open CQC.Cover.Grid CQC.Cover.Grid.Lanes Scaling
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000

noncomputable def labels : List Label :=
  [(.B01,true),(.B01,false),
   (.B02,true),(.B02,false),
   (.B03,true),(.B03,false),
   (.B04,true),(.B04,false),
   (.B05,true),(.B05,false),
   (.B06,true),(.B06,false),
   (.B07,true),(.B07,false),
   (.B08,true),(.B08,false),
   (.B09,true),(.B09,false),
   (.B10,true),(.B10,false),
   (.B11,true),(.B11,false),
   (.B12,true),(.B12,false),
   (.B13,true),(.B13,false),
   (.B14,true),(.B14,false),
   (.B15,true),(.B15,false),
   (.B16,true),(.B16,false),
   (.B17,true),(.B17,false),
   (.B18,true),(.B18,false),
   (.B19,true),(.B19,false),
   (.B20,true),(.B20,false),
   (.B21,true),(.B21,false),
   (.B22,true),(.B22,false),
   (.B23,true),(.B23,false),
   (.B24,true),(.B24,false),
   (.B25,true),(.B25,false),
   (.B26,true),(.B26,false),
   (.B27,true),(.B27,false),
   (.B28,true),(.B28,false),
   (.B29,true),(.B29,false),
   (.B30,true),(.B30,false),
   (.B31,true),(.B31,false),
   (.B32,true),(.B32,false),
   (.B33,true),(.B33,false),
   (.B34,true),(.B34,false),
   (.B35,true),(.B35,false),
   (.B36,true),(.B36,false),
   (.B37,true),(.B37,false),
   (.B38,true),(.B38,false),
   (.B39,true),(.B39,false),
   (.B40,true),(.B40,false),
   (.B41,true),(.B41,false),
   (.B42,true),(.B42,false),
   (.B43,true),(.B43,false),
   (.B44,true),(.B44,false)]

theorem distinct : labels.Nodup :=
  List.Nodup.of_map place (by decide +kernel : (labels.map place).Nodup)

noncomputable def keep (r : Entry) : List Label :=
  labels.filter (fun k => !(emptyB r k))

noncomputable def accumulate (s : List Label) (f : Label → Word) : Word :=
  List.rec (motive := fun _ => Word) zword (fun k _ w => (f k).plus w) s

open scoped Classical in
theorem list_eq (r : Entry) : (keep r).toFinset = present r := by
  have h : labels.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup distinct]
    decide +kernel
  ext k
  have a : k ∈ labels := List.mem_toFinset.mp (by rw [h]; exact Finset.mem_univ _)
  simp [keep,a,present]

open scoped Classical in
theorem pickup (g : Label → J) (f : Label → Word)
    (match_all : ∀ k, Tracks (g k) (f k)) (s : List Label) (h : s.Nodup) :
    Tracks (∑ k ∈ s.toFinset, g k) (accumulate s f) := by
  induction s with
  | nil =>
    rw [List.toFinset_nil,Finset.sum_empty]
    exact track_zero
  | cons k l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp h
    have u : k ∉ l.toFinset := fun p => out (List.mem_toFinset.mp p)
    rw [List.toFinset_cons,Finset.sum_insert u]
    exact (match_all k).plus (ih nd)

theorem total (r : Entry) (g : Label → J) (f : Label → Word)
    (match_all : ∀ k, Tracks (g k) (f k)) :
    Tracks (∑ k ∈ present r, g k) (accumulate (keep r) f) := by
  classical
  rw [← list_eq r]
  exact pickup g f match_all _ (distinct.filter _)

end CQC.Cover.Boxes.Recorded.Concrete.Fragments.PackedSum
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.PackedSum.distinct
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.PackedSum.list_eq
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.PackedSum.pickup
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.PackedSum.total
