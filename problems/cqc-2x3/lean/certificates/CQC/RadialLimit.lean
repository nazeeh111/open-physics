import CQC.RadialOptimal
import CQC.RadialPhysical

/-! Maximal squared radius for the union of the original rectangles and
the central triangle. The first gap is a one-sided limit.
Use the 250 horizontal strips for inclusion and a single empty
half-open incidence for sharpness. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial.Edge
open CQC.Cover.Geometry CQC.Cover.Margin CQC.Cover.Physical CQC.Entropy Set
open scoped Matrix ComplexOrder
set_option maxHeartbeats 64000000
set_option maxRecDepth 131072

noncomputable def extendsTo (s : Slice) : Bool :=
  decide (s.high ≤ s.edge ∨ 8512016523546276 ≤ s.edge^2 + s.low^2)

theorem radii : strips.all extendsTo = true := by decide +kernel

theorem outside_radius {s : Slice} (hs : s ∈ strips)
    (he : s.edge < s.high) {x z : ℝ}
    (hx : Geometry.coord s.edge ≤ x) (hz : Geometry.coord s.low ≤ z) :
    8512016523546276/10000000000000000 ≤ x^2+z^2 := by
  have check := List.all_eq_true.mp radii s hs
  rw [extendsTo,decide_eq_true_eq] at check
  have h : 8512016523546276 ≤ s.edge^2+s.low^2 := check.resolve_left (not_le.mpr he)
  have h' : (8512016523546276:ℝ) ≤ (s.edge:ℝ)^2 + (s.low:ℝ)^2 := by
    exact_mod_cast h
  refine le_trans ?_ (add_le_add (pow_le_pow_left₀ (coord_nonnegative _) hx 2)
    (pow_le_pow_left₀ (coord_nonnegative _) hz 2))
  unfold Geometry.coord
  linarith only [h']

theorem locate_strip (ss : List Slice) (sub : ∀ s ∈ ss, s ∈ strips)
    {first stop : ℕ} (ok : check stop first ss = true)
    {x z : ℝ} (hx : 0 ≤ x) (hz : x ≤ z)
    (hl : Geometry.coord first < z) (hh : z ≤ Geometry.coord stop) :
    inRow x z ∨ (Plane.Above x z ∧ 8512016523546276/10000000000000000 ≤ x^2 + z^2) := by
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

theorem locate_point {x z : ℝ} (hx : 0 ≤ x) (hz : x ≤ z)
    (lo : 1/5 < z) (hi : z ≤ 1999/2000) :
    inRow x z ∨ (Plane.Above x z ∧ 8512016523546276/10000000000000000 ≤ x^2 + z^2) := by
  refine locate_strip strips (fun _ hs => hs) endpoints_checked hx hz ?_ ?_
  · norm_num [Geometry.coord]
    linarith only [lo]
  norm_num [Geometry.coord]
  linarith only [hi]

theorem disk_of_needed {s : List Address} {R : ℝ} (bound : R ≤ 8512016523546276)
    (includeAll : ∀ i, Needed R i → i ∈ s) : CoversDisk s R := by
  intro x z hx ho hr
  by_cases small : z ≤ 1/5
  · exact Or.inl small
  have hz : 1/5 < z := not_le.mp small
  have pos : 0 < x^2 + z^2 := by
    have zpos : 0 < z := by linarith only [hz]
    exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos zpos)
  have top : z ≤ 1999/2000 := by
    by_contra! h
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1999/2000) h.le 2
    linarith only [hr,bound,h',sq_nonneg x]
  let S := {t : ℝ | t*z ≤ 1/5} ∪ {t : ℝ | hit s (t*x) (t*z)}
  have hc : IsClosed S :=
    (isClosed_le (continuous_id.mul continuous_const) continuous_const).union (closed_hits s x z)
  have hi : Ico (0:ℝ) 1 ⊆ S := by
    intro t ht
    rcases le_or_gt (t*z) (1/5) with a|a
    · exact Or.inl a
    have ts : t^2 < 1 := by nlinarith only [ht.1,ht.2]
    have drop : 10000000000000000 * ((t*x)^2 + (t*z)^2) < R := by
      linarith only [hr,mul_pos (sub_pos.mpr ts) pos]
    have htop : t*z ≤ 1999/2000 :=
      (mul_le_of_le_one_left (hx.trans ho) ht.2.le).trans top
    have horder := mul_le_mul_of_nonneg_left ho ht.1
    rcases locate_point (mul_nonneg ht.1 hx) horder a htop with ⟨i,u,v⟩ | m
    · exact Or.inr ⟨i, includeAll i ((lower_bound u.1 v.1 horder).trans_lt drop),u,v⟩
    linarith only [drop,bound,m.2]
  have h : (1:ℝ) ∈ closure (Ico (0:ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have r : (1:ℝ)*z ≤ 1/5 ∨ hit s (1*x) (1*z) := (closure_minimal hi hc) h
  simpa only [one_mul] using r

/-- A rectangle contains points sufficiently close on the upper
right precisely when its half-open version contains the corner. -/
noncomputable def misses (i : Address) : Bool :=
  let a := (Index.entry i).region
  decide (¬ (a.left ≤ 64467174 ∧ 64467174 < a.right ∧
    a.low ≤ 66000000 ∧ 66000000 < a.high))

theorem obstruction : (List.finRange 1753).all misses = true := by decide +kernel

theorem necessary {s : List Address} {R : ℝ} (cov : CoversDisk s R) :
    R ≤ 8512016523546276 := by
  by_contra! h
  let F : ℝ → ℝ := fun t => (64467174+t)^2 + (66000000+t)^2
  have h0 : F 0 < R := by norm_num [F]; exact h
  have cont : Continuous F := by unfold F; fun_prop
  have op : IsOpen {t : ℝ | F t < R} := isOpen_lt cont continuous_const
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp op 0 h0
  let t := min d 1 / 2
  have pos : 0 < min d 1 := lt_min hd zero_lt_one
  have ht : 0 < t := by dsimp [t]; linarith only [pos]
  have ht' : t < 1 := by dsimp [t]; linarith only [min_le_right d (1:ℝ)]
  have ht0 : t < d := by dsimp [t]; linarith only [pos,min_le_left d (1:ℝ)]
  have htR : F t < R := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact ht0

  let x := (64467174+t)/100000000
  let z := (66000000+t)/100000000
  have hx : 0 ≤ x := by unfold x; positivity
  have ho : x ≤ z := by dsimp [x,z]; linarith only
  have hr : 10000000000000000 * (x^2+z^2) ≤ R := by
    have eq : 10000000000000000 * (x^2+z^2) = F t := by dsimp [x,z,F]; ring
    exact eq.le.trans htR.le
  have hz : 1/5 < z := by dsimp [z]; linarith only [ht]
  obtain ⟨j,_,u,v⟩ := (cov x z hx ho hr).resolve_left (not_le.mpr hz)
  have a := half_open (a := 64467174) ht ht' u
  have b := half_open (a := 66000000) ht ht' v
  have m := List.all_eq_true.mp obstruction j (List.mem_finRange j)
  unfold misses at m
  exact (of_decide_eq_true m) ⟨a.1,a.2,b.1,b.2⟩

theorem criterion (private_all : ∀ i, PrivateCorner i) {s : List Address} {R : ℝ} :
    CoversDisk s R ↔ R ≤ 8512016523546276 ∧ ∀ i, Needed R i → i ∈ s := by
  refine ⟨fun h => ⟨necessary h, fun i => indispensable (private_all i) h⟩,?_⟩
  exact fun h => disk_of_needed h.1 h.2

theorem closed_test {s : List Address} {k : ℕ}
    (pass : test s k = true) (bound : k < 8512016523546276) :
    CoversDisk s ((k : ℝ)+1) := by
  have b : (k:ℝ)+1 ≤ 8512016523546276 := by exact_mod_cast (Nat.succ_le_of_lt bound)
  apply disk_of_needed b
  intro i h
  apply eligible pass i
  have l : lower i < k+1 := by
    change (lower i : ℝ) < (k:ℝ)+1 at h
    exact_mod_cast h
  exact Nat.le_of_lt_succ l

theorem state {s : List Address} {R : ℝ} (cov : CoversDisk s R)
    {Q T : Setting} {M : Mat AB} (hp : paired Q T) (hs : State M)
    (hq : (Matrix.trace (redA M * redA M)).re ≤ 1/2 + R/20000000000000000) :
    region s (smallMean Q T M) (largeMean Q T M) := by
  have h := mean_order Q T M
  exact cov _ _ h.1 h.2 (by linarith only [Bloch.mean_purity hp.1 hs,hq])

end CQC.Cover.Boxes.Recorded.Concrete.Radial.Edge
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Edge.radii
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Edge.outside_radius
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Edge.locate_strip
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Edge.locate_point
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Edge.disk_of_needed
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Edge.obstruction
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Edge.necessary
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Edge.criterion
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Edge.closed_test
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Edge.state
