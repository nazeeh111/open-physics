import CQC.JetSupport
import CQC.JetShort

/-! An enclosure of each orientation of a bounded comparison,
followed by a sum of the 88 weighted contributions. -/
namespace CQC.Cover.Boxes.Recorded.Scaling
open CQC.Cover.Grid Fixed Finset

def scaleAtJ (a b : J) (i : Fin 7) :=
  (a.power (degU i)).times (b.power (degV i))

def cell (m : Entries) (a b : J) (i j : Fin 7) :=
  if m i j = 0 then (0:J) else
    (J.fraction (m i j) 10000000000000).times ((scaleAtJ a b i).times (scaleAtJ a b j))

def swap (forward : Bool) (i : Fin 7) := if forward then i else exchange i
def matrixB (t : BoundedLabel) (useD : Bool) := if useD then bOther t else Masks.bData t

def boundedPart (r : Entry) (L : Leaf) (useD : Bool) (i j : Fin 7) (k : Label) :=
  if emptyB r k then (0:J) else
    (L.unsigned (place k)).times (cell (matrixB k.1 useD)
      (factor r L k.2 (first k.1)) (factor r L (!k.2) (second k.1)) (swap k.2 i) (swap k.2 j))

def bounded (r : Entry) (L : Leaf) (useD : Bool) (i j : Fin 7) :=
  ∑ k, boundedPart r L useD i j k

noncomputable section

def select (useD : Bool) (m : Atom) : Coeff := if useD then m.D else m.N

variable {r : Entry} {L : Leaf} {w : Point} {u v : ℝ}

theorem scale_ok {a b : J} {x y : ℝ} (hw : w.Inside)
    (ha : a.Has w x) (hb : b.Has w y) (i : Fin 7) :
    (scaleAtJ a b i).Has w (scaleAt x y i) :=
  (ha.power hw _).times hw (hb.power hw _)

theorem cell_ok (m : Entries) {a b : J} {x y : ℝ} (hw : w.Inside)
    (ha : a.Has w x) (hb : b.Has w y) (i j : Fin 7) :
    (cell m a b i j).Has w (rescale (decode m) x y i j) := by
  rw [cell,rescale,decode]
  split
  next h =>
    rw [h,Int.cast_zero,zero_div,zero_mul]
    exact J.zero_ok w
  have he : (J.fraction (m i j) 10000000000000).Has w ((m i j:ℝ)/10000000000000) := by
    simpa only [Int.cast_ofNat] using J.fraction_ok w (m i j)
      (b := 10000000000000) (by decide)
  exact he.times hw ((scale_ok hw ha hb i).times hw (scale_ok hw ha hb j))

theorem oriented (k : Label) (useD : Bool) (x z : ℝ) (i j : Fin 7) :
    select useD (k.1.atom.atPoint x z k.2) i j =
      rescale (decode (matrixB k.1 useD))
        (k.1.atom.p.factor (if k.2 then x else z))
        (k.1.atom.q.factor (if !k.2 then x else z)) (swap k.2 i) (swap k.2 j) := by
  rcases k with ⟨t,f⟩
  cases f <;> cases useD <;>
    simp only [select,BAtom.atPoint,Boxes.oriented,matrixB,swap,transposeScores,
      Bool.false_eq_true,Bool.not_false,Bool.not_true,if_true,if_false,Masks.readB,other_ok]

theorem bounded_one (h : At r L u v w) (ht : allowB r L = true)
    (useD : Bool) (i j : Fin 7) (k : Label) :
    (boundedPart r L useD i j k).Has w
      (r.boundedMix u v k * select useD (k.1.atom.atPoint (r.x u) (r.z v) k.2) i j) := by
  rw [allowB,decide_eq_true_eq] at ht
  rw [boundedPart]
  split
  next he =>
    rw [missingB he,zero_mul]
    exact J.zero_ok _
  next he =>
    have hp := (ht k).resolve_left he
    rw [oriented]
    exact (h.unsigned _).times h.inside (cell_ok _ h.inside
      (h.scale (first_ok k.1) hp.1) (h.scale (second_ok k.1) hp.2) _ _)

theorem bounded_ok (h : At r L u v w) (ht : allowB r L = true)
    (useD : Bool) (i j : Fin 7) :
    (bounded r L useD i j).Has w (select useD (r.boundedAtom u v) i j) := by
  have he := J.Has.sum _ _ (bounded_one h ht useD i j) univ
  cases useD <;> exact he

end
end CQC.Cover.Boxes.Recorded.Scaling
