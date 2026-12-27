import CQC.JetBoundedAtoms

/-! Enclosures of the two unrestricted coefficient matrices
and mixed scalar. The degree in the first observable selects the
diagonal or off-diagonal coordinate of a signed weight. -/
namespace CQC.Cover.Boxes.Recorded.Scaling
open CQC.Cover.Grid Fixed Finset

def matrixF (k : FreeLabel) (useD : Bool) := if useD then Masks.dData k else Masks.nData k

def coordinate (L : Leaf) (k : FreeLabel) (i j : Fin 7) :=
  let w := L.signed (indexFree k).val
  match degU i + degU j with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | _ => (0:J)

def freePart (r : Entry) (L : Leaf) (useD : Bool) (i j : Fin 7) (k : FreeLabel) :=
  if emptyF r k then (0:J) else
    (coordinate L k i j).times (cell (matrixF k useD) (J.integer 1)
      (factor r L false (freeSwitch k)) i j)

def free (r : Entry) (L : Leaf) (useD : Bool) (i j : Fin 7) :=
  ∑ k, freePart r L useD i j k

def mixedPart (r : Entry) (L : Leaf) (k : FreeLabel) :=
  if emptyF r k then (0:J) else
    (L.signed (indexFree k).val 2).times
      ((J.fraction (Fifth.skew k) 10000000000000).times
        ((factor r L false (freeSwitch k)).power 2))

def mixedValue (r : Entry) (L : Leaf) := ∑ k, mixedPart r L k

noncomputable section

def pick (w : Weight) (i j : Fin 7) : ℝ :=
  match degU i+degU j with
  | 0 => w.a
  | 1 => w.b
  | 2 => w.d
  | _ => 0

theorem pick_exact (p : Coeff) (w : Weight) (i j : Fin 7) :
    weights p w.a w.b w.d i j = pick w i j * p i j := by
  rw [pick,weights]
  unfold slice
  generalize degU i+degU j = n
  rcases n with _|(_|(_|n)) <;> simp

theorem raw (k : FreeLabel) (d : Bool) (z : ℝ) (w : Weight) (i j : Fin 7) :
    select d (k.atom.atPoint z w) i j =
      pick w i j * rescale (decode (matrixF k d)) 1 (k.atom.p.factor z) i j := by
  cases d <;> simp only [select,UAtom.atPoint,matrixF,Bool.false_eq_true,if_true,if_false,
    Masks.readN,Masks.readD,pick_exact]

variable {r : Entry} {L : Leaf} {w : Point} {u v : ℝ}

theorem coordinate_ok (h : At r L u v w) (k : FreeLabel) (i j : Fin 7) :
    (coordinate L k i j).Has w (pick (r.freeMix u v k) i j) := by
  dsimp only [coordinate,pick]
  generalize degU i+degU j = n
  rcases n with _|(_|(_|n))
  · exact h.signed (indexFree k).val 0
  · exact h.signed (indexFree k).val 1
  · exact h.signed (indexFree k).val 2
  exact J.zero_ok _

theorem free_one (h : At r L u v w) (ht : allowF r L = true)
    (useD : Bool) (i j : Fin 7) (k : FreeLabel) :
    (freePart r L useD i j k).Has w
      (select useD (k.atom.atPoint (r.z v) (r.freeMix u v k)) i j) := by
  rw [allowF,decide_eq_true_eq] at ht
  rw [freePart,raw]
  split
  next he =>
    rw [missingF he]
    have he' : pick ⟨0,0,0⟩ i j = 0 := by unfold pick; split <;> rfl
    rw [he',zero_mul]
    exact J.zero_ok _
  next he =>
    exact (coordinate_ok h _ _ _).times h.inside (cell_ok _ h.inside (J.one_ok _)
      (h.scale (freeSwitch_ok k) ((ht k).resolve_left he)) _ _)

theorem free_ok (h : At r L u v w) (ht : allowF r L = true)
    (useD : Bool) (i j : Fin 7) :
    (free r L useD i j).Has w (select useD (r.freeAtom u v) i j) := by
  have he := J.Has.sum _ _ (free_one h ht useD i j) univ
  cases useD <;> simpa only [free,select,Entry.freeAtom,freeSum,Atom.combine,
    Bool.false_eq_true,if_true,if_false,one_mul] using he

theorem mixed_one (h : At r L u v w) (ht : allowF r L = true) (k : FreeLabel) :
    (mixedPart r L k).Has w (k.atom.atPoint (r.z v) (r.freeMix u v k)).θ := by
  rw [allowF,decide_eq_true_eq] at ht
  rw [mixedPart]
  split
  next he =>
    simp only [missingF he,UAtom.atPoint,zero_mul]
    exact J.zero_ok _
  next he =>
    have ha := h.scale (freeSwitch_ok k) ((ht k).resolve_left he)
    have hd : (L.signed (indexFree k).val 2).Has w (r.freeMix u v k).d :=
      h.signed (indexFree k).val 2
    have hb : (J.fraction (Fifth.skew k) 10000000000000).Has w k.atom.θ := by
      rw [Fifth.theta]
      simpa only [Int.cast_ofNat] using J.fraction_ok w (Fifth.skew k)
        (b := 10000000000000) (by decide)
    exact hd.times h.inside (hb.times h.inside (ha.power h.inside 2))

theorem mixed_ok (h : At r L u v w) (ht : allowF r L = true) :
    (mixedValue r L).Has w (r.freeAtom u v).θ := by
  simp only [Entry.freeAtom,freeSum,Atom.combine,one_mul]
  exact J.Has.sum _ _ (mixed_one h ht) univ

end
end CQC.Cover.Boxes.Recorded.Scaling
