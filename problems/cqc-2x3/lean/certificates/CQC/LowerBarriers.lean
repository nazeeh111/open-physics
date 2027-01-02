import CQC.LowerFamilies

/-! The full array of rectangles has only 47 relevant upper-right
obstructions away from the vertical axis. A separate height bound
handles the axis. Every statement below concerns the original
rectangles with the central triangle, without other analytic tests. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet
open CQC.Cover.Geometry
open CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory
set_option maxRecDepth 131072
set_option maxHeartbeats 380000000

/-- The listed pairs and all rectangle endpoints are in units of ten
to the power minus eight. Larger abscissas come first. -/
noncomputable def barriers : List (ℕ × ℕ) :=
  [(64467174,66000000),
   (62394213,68000000),
   (60233514,70000000),
   (57204831,72666666),
   (53990099,75333333),
   (50565879,78000000),
   (48121152,79800000),
   (45555537,81600000),
   (42854462,83400000),
   (39999563,85200000),
   (36967112,87000000),
   (33973658,88666666),
   (30800000,90333333),
   (30300000,90666666),
   (29100000,91166666),
   (29000000,91333333),
   (27298000,92000000),
   (26383600,92416000),
   (25496400,92810368),
   (24635600,93184229),
   (23800800,93538649),
   (22991200,93874639),
   (22206200,94193158),
   (21445300,94495114),
   (20707700,94781368),
   (19601400,95198859),
   (18548300,95582950),
   (17546400,95936314),
   (17362200,96000000),
   (16418300,96320000),
   (14944600,96798400),
   (13591500,97214608),
   (12350400,97576709),
   (11213000,97891737),
   (9672500,98292307),
   (8327400,98616769),
   (7155600,98879583),
   (6136900,99092462),
   (4911600,99328422),
   (3916100,99503032),
   (3110900,99632244),
   (2462500,99727861),
   (1942600,99798617),
   (1527500,99850977),
   (1197500,99889723),
   (936100,99918395),
   (729700,99939612)]

noncomputable def free (p : ℕ × ℕ) : Bool :=
  Search.unique 0 p.1 p.2 inventory && Search.unique 1 p.1 p.2 inventory

noncomputable def detects (q : Slice) : Bool :=
  decide (q.high ≤ q.edge) ||
    barriers.any (fun p => decide (p.1 ≤ q.edge ∧ p.2 ≤ q.low))

theorem count : barriers.length = 47 ∧ barriers.Nodup ∧
    (∀ p ∈ barriers, 0 < p.1 ∧ p.1 ≤ p.2 ∧ 20000000 ≤ p.2 ∧ p.2 < 99950000 ∧
      (p.1+1)^2+(p.2+1)^2 < 10000000000000000) ∧
    (∀ p ∈ barriers, ∀ q ∈ barriers, p.1 ≤ q.1 → p.2 ≤ q.2 → p = q) := by
  decide +kernel

theorem all_free : barriers.all free = true := by decide +kernel

theorem every_strip : strips.all detects = true := by decide +kernel

theorem height :
    (List.finRange 1753).all (fun i =>
      decide ((Index.entry i).region.high ≤ 99950000)) = true := by decide +kernel

/-- If an address contained this corner, it would have two distinct
indices. The checked search tree prunes comparisons by proven bounds. -/
theorem vacant {p : ℕ × ℕ} (hp : p ∈ barriers) (i : Address) :
    ¬ Contains (get i) p.1 p.2 := by
  intro h
  have checks := List.all_eq_true.mp all_free p hp
  unfold free at checks
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp checks
  have c : i ∈ inventory.addresses := by simpa using Index.listed total i
  have e : (0 : Address) = 1 :=
    (Search.found Inventory.valid a c h).trans (Search.found Inventory.valid b c h).symm
  exact (by decide +kernel : (0 : Address) ≠ 1) e

/-- Points below the height limit that do not strictly dominate a barrier. -/
def Admissible (x z : ℝ) : Prop :=
  z ≤ 1999/2000 ∧
  ∀ p ∈ barriers, x ≤ Geometry.coord p.1 ∨ z ≤ Geometry.coord p.2

theorem restriction {K : Region} (down : Down K) (f : Feasible K)
    {x z : ℝ} (hx : 0 ≤ x) (ho : x ≤ z) (q : K x z) : Admissible x z := by
  constructor
  · rcases f x z hx ho q with s|⟨i,_,_,v⟩
    · linarith only [s]
    have hi : (Index.entry i).region.high ≤ 99950000 :=
      of_decide_eq_true (List.all_eq_true.mp height i (List.mem_finRange i))
    refine v.2.trans ((coord_mono hi).trans ?_)
    norm_num [Geometry.coord]
  intro p hp
  by_contra! fail
  obtain ⟨a,b⟩ := fail
  have ha : 0 < 100000000*x-(p.1:ℝ) := by
    unfold Geometry.coord at a
    linarith only [a]
  have hb : 0 < 100000000*z-(p.2:ℝ) := by
    unfold Geometry.coord at b
    linarith only [b]
  obtain ⟨t,ht,limit⟩ := exists_between (lt_min zero_lt_one (lt_min ha hb))
  obtain ⟨hs,ht'⟩ := lt_min_iff.mp limit
  obtain ⟨ta,tb⟩ := lt_min_iff.mp ht'
  let u := ((p.1:ℝ)+t)/100000000
  let v := ((p.2:ℝ)+t)/100000000
  obtain ⟨_,ord,lb,_,_⟩ := count.2.2.1 p hp
  have hu : 0 ≤ u := by unfold u; positivity
  have hov : u ≤ v := by
    have e : (p.1:ℝ) ≤ (p.2:ℝ) := by exact_mod_cast ord
    dsimp [u,v]
    linarith only [e]
  have big : 1/5 < v := by
    have e : (20000000:ℝ) ≤ (p.2:ℝ) := by exact_mod_cast lb
    dsimp [v]
    linarith only [e,ht]
  have du : u ≤ x := by dsimp [u]; linarith only [ta]
  have dv : v ≤ z := by dsimp [v]; linarith only [tb]
  obtain ⟨i,_,ri,si⟩ :=
    (f u v hu hov (down x z hx ho q u v hu hov du dv)).resolve_left (not_le.mpr big)
  have m := half_open (a := p.1) ht hs ri
  have n := half_open (a := p.2) ht hs si
  exact vacant hp i ⟨m.1,m.2,n.1,n.2⟩

end CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.count
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.all_free
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.every_strip
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.height
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.vacant
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.restriction
