import CQC.LaneJet
import CQC.JetTriangle

/-! Detect exact zero and unit jets in the packed representation.
The numerical contents are compared without converting all ten fields
back to signed integers. Either bad input propagates a rejection. -/
noncomputable section
namespace CQC.Cover.Grid.Lanes
set_option maxRecDepth 131072
set_option maxHeartbeats 8000000

noncomputable def Word.same (u v : Word) : Bool :=
  u.number == v.number && u.lower == v.lower && u.upper == v.upper

noncomputable def zword : Word := Word.unitPoint 0 (I.point 0)
noncomputable def oword : Word := Word.unitPoint (1*unit) (I.point 0)
noncomputable def rejected : Word := ⟨0,0,0,false⟩

noncomputable def Word.short (u v : Word) : Word :=
  if u.ok && v.ok then
    if u.same zword || v.same zword then zword
    else if u.same oword then v
    else if v.same oword then u
    else u.times v
  else rejected

variable {p q : J} {u v : Word}

theorem track_zero : Tracks 0 zword := point 0 (I.point 0)
theorem track_one : Tracks (J.integer 1) oword := point (1*unit) (I.point 0)
theorem zero_ok : zword.ok = true := by decide +kernel
theorem one_ok : oword.ok = true := by decide +kernel

theorem Tracks.compare (hu : Tracks p u) (hv : Tracks q v)
    (a : u.ok = true) (b : v.ok = true) :
    u.same v = true ↔ p = q := by
  simp only [Word.same,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨n,l⟩,r⟩
    rw [← hu.extract a,← hv.extract b]
    simp only [Word.extract,n,l,r]
  rintro rfl
  have x := hu a
  have y := hv b
  have eq : (u.number : ℤ) = v.number := x.1.1.1.trans y.1.1.1.symm
  have lo : - (u.lower : ℤ) = - (v.lower : ℤ) := x.2.1.symm.trans y.2.1
  have hi : (u.upper : ℤ) = v.upper := x.2.2.symm.trans y.2.2
  exact ⟨⟨by omega,by omega⟩,by omega⟩

theorem Tracks.short (hu : Tracks p u) (hv : Tracks q v) :
    Tracks (p.times q) (u.short v) := by
  by_cases ok : (u.ok && v.ok) = true
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Word.short,ok,if_true,Bool.or_eq_true,
      hu.compare track_zero a zero_ok,hv.compare track_zero b zero_ok,
      hu.compare track_one a one_ok,hv.compare track_one b one_ok,J.times]
    split
    · exact track_zero
    split
    · exact hv
    split
    · exact hu
    exact hu.times hv
  simp only [Word.short,if_neg ok]
  intro bad
  cases bad

noncomputable def cash (m : ℤ) : Word :=
  let x := I.rat m 10000000000000
  Word.unitPoint x.mid (x-I.point x.mid)

theorem tracks_cash (m : ℤ) : Tracks (J.fraction m 10000000000000) (cash m) := point _ _

theorem cases_checked :
    (zword.short oword).same zword = true ∧ (oword.short oword).same oword = true ∧
    (rejected.short zword).ok = false ∧ (oword.short rejected).ok = false ∧
    ((cash (-17)).short oword).same (cash (-17)) = true ∧
    ((Word.unitPoint (2^92) (I.point 0)).short zword).ok = false := by
  decide +kernel

end CQC.Cover.Grid.Lanes
#print axioms CQC.Cover.Grid.Lanes.track_zero
#print axioms CQC.Cover.Grid.Lanes.track_one
#print axioms CQC.Cover.Grid.Lanes.zero_ok
#print axioms CQC.Cover.Grid.Lanes.one_ok
#print axioms CQC.Cover.Grid.Lanes.Tracks.compare
#print axioms CQC.Cover.Grid.Lanes.Tracks.short
#print axioms CQC.Cover.Grid.Lanes.tracks_cash
#print axioms CQC.Cover.Grid.Lanes.cases_checked
