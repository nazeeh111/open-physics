import CQC.LowerFeasible
import CQC.AnchorPath

/-! All 1,753 closed rectangles together with the small triangle form a
lower set. Its 48 maximal points give an alternative, short membership
test for the full geometric cover. A rectangle can cross the diagonal:
we use the ordered upper corner (min(right,high),high). -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet
open CQC.Cover.Geometry
set_option maxRecDepth 131072
set_option maxHeartbeats 600000000

noncomputable def caps : List (ℕ × ℕ) :=
  [(729700,99950000),
   (936100,99939612),
   (1197500,99918395),
   (1527500,99889723),
   (1942600,99850977),
   (2462500,99798617),
   (3110900,99727861),
   (3916100,99632244),
   (4911600,99503032),
   (6136900,99328422),
   (7155600,99092462),
   (8327400,98879583),
   (9672500,98616769),
   (11213000,98292307),
   (12350400,97891737),
   (13591500,97576709),
   (14944600,97214608),
   (16418300,96798400),
   (17362200,96320000),
   (17546400,96000000),
   (18548300,95936314),
   (19601400,95582950),
   (20707700,95198859),
   (21445300,94781368),
   (22206200,94495114),
   (22991200,94193158),
   (23800800,93874639),
   (24635600,93538649),
   (25496400,93184229),
   (26383600,92810368),
   (27298000,92416000),
   (29000000,92000000),
   (29100000,91333333),
   (30300000,91166666),
   (30800000,90666666),
   (33973658,90333333),
   (36967112,88666666),
   (39999563,87000000),
   (42854462,85200000),
   (45555537,83400000),
   (48121152,81600000),
   (50565879,79800000),
   (53990099,78000000),
   (57204831,75333333),
   (60233514,72666666),
   (62394213,70000000),
   (64467174,68000000),
   (66000000,66000000)]

noncomputable def enclosed (i : Address) : Bool :=
  let q := (Index.entry i).region
  caps.any (fun p => decide (min q.right q.high ≤ p.1 ∧ q.high ≤ p.2))

noncomputable def safe (p : ℕ × ℕ) : Bool :=
  decide (p.2 ≤ 99950000) &&
    barriers.all (fun b => decide (p.1 ≤ b.1 ∨ p.2 ≤ b.2))

theorem antichain : caps.length = 48 ∧ caps.Nodup ∧
    (∀ p ∈ caps, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.1^2+p.2^2 < 10000000000000000) ∧
    (∀ p ∈ caps, ∀ q ∈ caps, p.1 ≤ q.1 → p.2 ≤ q.2 → p = q) := by
  decide +kernel

theorem upper : (List.finRange 1753).all enclosed = true := by decide +kernel
theorem lower : caps.all safe = true := by decide +kernel

noncomputable def full : Region := region (List.finRange 1753)

variable {x z : ℝ}

theorem above (ho : x ≤ z) (h : full x z) : Anchor.Path.Below caps x z := by
  unfold full region at h
  rcases h with small|⟨i,_,hx,hz⟩
  · have e : z ≤ Geometry.coord 66000000 := by
      norm_num [Geometry.coord]
      linarith only [small]
    exact ⟨(66000000,66000000),by decide +kernel,ho.trans e,e⟩
  have yes := List.all_eq_true.mp upper i (List.mem_finRange i)
  unfold enclosed at yes
  obtain ⟨p,hp,cert⟩ := List.any_eq_true.mp yes
  obtain ⟨a,b⟩ := of_decide_eq_true cert
  refine ⟨p,hp,?_,hz.2.trans (coord_mono b)⟩
  rcases le_total (Index.entry i).region.right (Index.entry i).region.high with e|e
  · rw [min_eq_left e] at a
    exact hx.2.trans (coord_mono a)
  rw [min_eq_right e] at a
  exact ho.trans (hz.2.trans (coord_mono a))

theorem beneath (h : Anchor.Path.Below caps x z) : Admissible x z := by
  obtain ⟨p,hp,xp,zp⟩ := h
  have ok := List.all_eq_true.mp lower p hp
  rw [safe,Bool.and_eq_true,decide_eq_true_eq] at ok
  constructor
  · refine zp.trans ((coord_mono ok.1).trans ?_)
    norm_num [Geometry.coord]
  intro b hb
  rcases of_decide_eq_true (List.all_eq_true.mp ok.2 b hb) with e|e
  · exact .inl (xp.trans (coord_mono e))
  exact .inr (zp.trans (coord_mono e))

theorem exact_domain (hx : 0 ≤ x) (ho : x ≤ z) :
    full x z ↔ Anchor.Path.Below caps x z :=
  ⟨above ho,fun p => available hx ho (beneath p)⟩

theorem downward : Down full := by
  intro a b _ ho h u v hu hv ua vb
  obtain ⟨p,hp,pa,pb⟩ := above ho h
  exact (exact_domain hu hv).mpr ⟨p,hp,ua.trans pa,vb.trans pb⟩

theorem simultaneous {A B : ℝ} (ha : 0 ≤ A) (order : A ≤ B) :
    Anchor.Fits (List.finRange 1753) A B ↔ Anchor.Path.Below caps A B := by
  constructor
  · exact fun h => above order (h A B ha order le_rfl le_rfl)
  exact fun h => downward A B ha order ((exact_domain ha order).mpr h)

theorem axis_iff (hz : 0 ≤ z) : full 0 z ↔ z ≤ 1999/2000 := by
  constructor
  · exact fun h => (beneath (above hz h)).1
  intro h
  apply available le_rfl hz
  exact ⟨h,fun b _ => Or.inl (coord_nonnegative _)⟩

theorem diagonal (hx : 0 ≤ x) : full x x ↔ x ≤ 33/50 := by
  constructor
  · intro h
    have q := above le_rfl h
    obtain ⟨p,hp,a,_⟩ := q
    have test : ∀ s ∈ caps, s.1 ≤ 66000000 := by decide +kernel
    refine a.trans ((coord_mono (test p hp)).trans ?_)
    norm_num [Geometry.coord]
  intro h
  have h' : x ≤ Geometry.coord 66000000 := by
    norm_num [Geometry.coord]
    linarith only [h]
  exact (exact_domain hx le_rfl).mpr ⟨(66000000,66000000),by decide +kernel,h',h'⟩

end CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.antichain
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.upper
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.lower
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.above
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.beneath
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.exact_domain
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.downward
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.simultaneous
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.axis_iff
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.diagonal
