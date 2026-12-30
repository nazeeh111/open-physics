import CQC.ClosedAxis
import CQC.ArchiveTable
import CQC.PlaneRegion

/-! Which states need the smaller supporting-plane coefficient?
The coordinate test below is independent of the numerical tests on a
row. In the middle band it also locates a concrete row for a point
on the closed edge x = 0. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete
open CQC.Cover.Geometry CQC.Cover.Margin CQC.Cover.Physical
open scoped Matrix ComplexOrder
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def outerCut (s : Slice) : Bool :=
  decide (s.high ≤ s.edge ∨ 8510000000000000 ≤ s.edge^2 + s.low^2)

theorem cuts_checked : strips.all outerCut = true := by decide +kernel

theorem outside_radius {s : Slice} (hs : s ∈ strips)
    (he : s.edge < s.high) {x z : ℝ}
    (hx : Geometry.coord s.edge ≤ x) (hz : Geometry.coord s.low ≤ z) :
    851/1000 ≤ x^2+z^2 := by
  have check := List.all_eq_true.mp cuts_checked s hs
  rw [outerCut,decide_eq_true_eq] at check
  have h : 8510000000000000 ≤ s.edge^2+s.low^2 := check.resolve_left (not_le.mpr he)
  have h' : (8510000000000000:ℝ) ≤ (s.edge:ℝ)^2 + (s.low:ℝ)^2 := by
    exact_mod_cast h
  refine le_trans ?_ (add_le_add (pow_le_pow_left₀ (coord_nonnegative _) hx 2)
    (pow_le_pow_left₀ (coord_nonnegative _) hz 2))
  unfold Geometry.coord
  linarith only [h']

def inRow (x z : ℝ) : Prop :=
  ∃ i : Address, x ∈ Set.Icc (Geometry.coord (Index.entry i).region.left)
    (Geometry.coord (Index.entry i).region.right) ∧
    z ∈ Set.Icc (Geometry.coord (Index.entry i).region.low) (Geometry.coord (Index.entry i).region.high)

theorem indexed_tiles :
    ∀ s ∈ strips, ∀ t ∈ s.tiles, Holds inRow t := by
  have hv : ∀ u ∈ itinerary, ∀ r ∈ u.entries, ∃ i : Address, Index.entry i = r :=
    (Index.exactly (fun r => ∃ i : Address, Index.entry i = r)).mp (fun i => ⟨i,rfl⟩)
  rw [← itinerary_ok]
  intro s hs
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  obtain ⟨i,rfl⟩ := hv u hu r hr
  intro x z a b c d
  exact ⟨i,⟨a,b⟩,c,d⟩

/-- Use the first tile on the zero edge. All subsequent steps are
covered by the existing strict-left-endpoint lemma. -/
theorem closed_span {l h e : ℕ} (rs : List Tile)
    (hi : ∀ r ∈ rs, Holds inRow r)
    (ok : span l h e 0 rs = true) (he : 0 < Geometry.coord e)
    {x z : ℝ} (hx : 0 ≤ x) (he' : x ≤ Geometry.coord e)
    (hl : Geometry.coord l ≤ z) (hh : z ≤ Geometry.coord h) : inRow x z := by
  cases rs with
  | nil =>
    rw [span,decide_eq_true_eq] at ok
    have k := coord_mono ok
    have h₀ : Geometry.coord 0 = 0 := by norm_num [Geometry.coord]
    exact False.elim ((not_le.mpr he) (k.trans_eq h₀))
  | cons r tail =>
    simp only [span,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hr,ha⟩,hb⟩,rest⟩ := ok
    rcases le_or_gt x (Geometry.coord r.right) with h₁|h₁
    · have hlx : Geometry.coord 0 ≤ x := by simpa [Geometry.coord] using hx
      exact hi r List.mem_cons_self x z ((coord_mono hr).trans hlx)
        h₁ ((coord_mono ha).trans hl) (hh.trans (coord_mono hb))
    exact span_sound tail (fun t ht => hi t (List.mem_cons_of_mem _ ht)) rest h₁ he' hl hh

theorem locate_in (ss : List Slice) (sub : ∀ s ∈ ss, s ∈ strips)
    {first stop : ℕ} (ok : check stop first ss = true)
    {x z : ℝ} (hx : 0 ≤ x) (hz : x ≤ z)
    (hl : Geometry.coord first < z) (hh : z ≤ Geometry.coord stop) :
    inRow x z ∨ (Plane.Above x z ∧ 851/1000 ≤ x^2 + z^2) := by
  induction ss generalizing first with
  | nil =>
    simp only [check,decide_eq_true_eq] at ok
    exact False.elim ((not_le.mpr hl) (hh.trans (coord_mono ok)))
  | cons s ss ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hs,sp⟩,rest⟩ := ok
    rcases le_or_gt z (Geometry.coord s.high) with t|t
    · have h₀ := sub s List.mem_cons_self
      have lb := (coord_mono hs).trans hl.le
      have hr := right_margin s h₀
      have he : 0 < Geometry.coord s.edge := by
        rcases hr with e|e
        · exact ((coord_nonnegative first).trans_lt hl).trans_le (t.trans (coord_mono e))
        exact lt_trans (by norm_num : (0:ℝ) < 1/200) e.1
      rcases le_or_gt x (Geometry.coord s.edge) with j|j
      · exact .inl (closed_span s.tiles (indexed_tiles s h₀) sp he hx j lb t)
      have kn : s.edge < s.high :=
        lt_of_not_ge (fun k => (not_le.mpr j) (hz.trans (t.trans (coord_mono k))))
      exact .inr ⟨⟨_,_,hr.resolve_left (not_le.mpr kn),j.le,lb⟩,outside_radius h₀ kn j.le lb⟩
    exact ih (fun r hr => sub r (List.mem_cons_of_mem _ hr)) rest t

theorem locate {x z : ℝ} (hx : 0 ≤ x) (hz : x ≤ z)
    (lo : 1/5 < z) (hi : z ≤ 1999/2000) :
    inRow x z ∨ (Plane.Above x z ∧ 851/1000 ≤ x^2 + z^2) := by
  refine locate_in strips (fun _ hs => hs) endpoints_checked hx hz ?_ ?_
  · norm_num [Geometry.coord]
    linarith only [lo]
  norm_num [Geometry.coord]
  linarith only [hi]

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.cuts_checked
#print axioms CQC.Cover.Boxes.Recorded.Concrete.outside_radius
#print axioms CQC.Cover.Boxes.Recorded.Concrete.indexed_tiles
#print axioms CQC.Cover.Boxes.Recorded.Concrete.closed_span
#print axioms CQC.Cover.Boxes.Recorded.Concrete.locate_in
#print axioms CQC.Cover.Boxes.Recorded.Concrete.locate
