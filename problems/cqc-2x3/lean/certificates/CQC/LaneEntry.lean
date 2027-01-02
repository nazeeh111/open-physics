import CQC.LaneSum
import CQC.ScaledAtom

/-! Evaluate a bounded comparison with the lane arithmetic. Both
orientations, every signed coefficient and all rounding shortcuts are
handled before the checked sum. The result can only be used on success. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Fragments.PackedSum
open CQC.Cover.Grid CQC.Cover.Grid.Lanes Scaling
set_option maxRecDepth 131072
set_option maxHeartbeats 14000000

noncomputable def seven (a b : Word) : Fin 7 → Word :=
  ![a,b,a.times a,b.times b,a.short b,(a.times a).short b,a.short (b.times b)]

theorem seven_ok {a b : J} {u v : Word} (ha : Tracks a u) (hb : Tracks b v) (i : Fin 7) :
    Tracks (scaleAtJ a b i) (seven u v i) := by
  rw [← Sparse.powers_eq]
  fin_cases i
  · exact ha
  · exact hb
  · exact ha.times ha
  · exact hb.times hb
  · exact ha.short hb
  · exact (ha.times ha).short hb
  · exact ha.short (hb.times hb)

noncomputable def term (r : Entry) (L : Leaf) (d : Bool) (i j : Fin 7) (k : Label) : Word :=
  let u := swap k.2 i
  let v := swap k.2 j
  let m := matrixB k.1 d u v
  if m = 0 then zword
  else
    let a := Word.wrap (factor r L k.2 (first k.1))
    let b := Word.wrap (factor r L (!k.2) (second k.1))
    let p := seven a b
    (Word.wrap (L.unsigned (place k))).short ((cash m).short ((p u).short (p v)))

theorem term_ok (r : Entry) (L : Leaf) (d : Bool) (i j : Fin 7) (k : Label) :
    Tracks (Sparse.contribution r L d i j k) (term r L d i j k) := by
  simp only [Sparse.contribution,term]
  split
  · exact track_zero
  exact (wrapped _).short ((tracks_cash _).short
    ((seven_ok (wrapped _) (wrapped _) _).short (seven_ok (wrapped _) (wrapped _) _)))

noncomputable def value (r : Entry) (L : Leaf) (d : Bool) (i j : Fin 7) : Word :=
  accumulate (keep r) (term r L d i j)

theorem value_ok (r : Entry) (L : Leaf) (d : Bool) (i j : Fin 7) :
    Tracks (active r L d i j) (value r L d i j) := by
  rw [← Sparse.exact_total]
  exact total r _ _ (term_ok r L d i j)

noncomputable def test (r : Entry) (L : Leaf) (d : Bool) (W : Table (Fin 7))
    (i j : Fin 7) : Bool :=
  if i ≤ j then
    if Triangle.used d i j then
      let p := value r L d i j
      p.ok && decide (p.extract = W i j)
    else decide ((0:J) = W i j)
  else decide (W j i = W i j)

theorem one {r : Entry} {L : Leaf} {d : Bool} {W : Table (Fin 7)}
    {i j : Fin 7} (h : test r L d W i j = true) :
    Triangle.recover (active r L d) W d i j = W i j := by
  simp only [test] at h
  unfold Triangle.recover
  split
  next le =>
    rw [if_pos le] at h
    split
    next nz =>
      rw [if_pos nz,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ((value_ok r L d i j).extract h.1).symm.trans h.2
    next z =>
      rw [if_neg z] at h
      exact of_decide_eq_true h
  next gt =>
    rw [if_neg gt] at h
    exact of_decide_eq_true h

theorem correct {r : Entry} {L : Leaf} {d : Bool} {W : Table (Fin 7)}
    (pass : ∀ i j, test r L d W i j = true) : active r L d = W :=
  Triangle.restore rfl (fun i j => one (pass i j))

end CQC.Cover.Boxes.Recorded.Concrete.Fragments.PackedSum
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.PackedSum.seven_ok
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.PackedSum.term_ok
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.PackedSum.value_ok
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.PackedSum.one
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.PackedSum.correct
