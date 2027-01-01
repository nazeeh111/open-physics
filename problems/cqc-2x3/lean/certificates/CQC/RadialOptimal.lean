import CQC.RadialBands

/-! The least set of addresses needed to cover a disk of squared radius
R / 10^16, in addition to the analytic triangle. A row at the cutoff
is not required. Approach the boundary on the ray from the origin. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial
open CQC.Cover.Geometry Set
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000

/-- The constant R is the squared radius in integer coordinate units. -/
def CoversDisk (s : List Address) (R : ℝ) : Prop :=
  ∀ x z : ℝ, 0 ≤ x → x ≤ z →
    10000000000000000 * (x^2+z^2) ≤ R → z ≤ 1/5 ∨ hit s x z

def Needed (R : ℝ) (i : Address) : Prop := (lower i : ℝ) < R

theorem disk_of_needed {s : List Address} {R : ℝ} (bound : R ≤ 8510000000000000)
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
    rcases locate (mul_nonneg ht.1 hx) horder a htop with ⟨i,u,v⟩ | m
    · exact Or.inr ⟨i, includeAll i ((lower_bound u.1 v.1 horder).trans_lt drop),u,v⟩
    linarith only [drop,bound,m.2]
  have h : (1:ℝ) ∈ closure (Ico (0:ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have r : (1:ℝ)*z ≤ 1/5 ∨ hit s (1*x) (1*z) := (closure_minimal hi hc) h
  simpa only [one_mul] using r

noncomputable def left (i : Address) : ℕ := (Index.entry i).region.left
noncomputable def bottom (i : Address) : ℕ := max (left i) (Index.entry i).region.low

/-- Test the ordered lower corner against half-open rectangles. -/
def PrivateCorner (i : Address) : Prop :=
  20000000 ≤ bottom i ∧
    ∀ j : Address, (Index.entry j).region.left ≤ left i →
      left i < (Index.entry j).region.right →
      (Index.entry j).region.low ≤ bottom i →
      bottom i < (Index.entry j).region.high → i = j

/-- Moving by less than one unit makes a closed incidence imply the
half-open incidence at the original integer coordinate. -/
theorem half_open {a l u : ℕ} {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (h : ((a:ℝ)+t)/100000000 ∈ Icc (Geometry.coord l) (Geometry.coord u)) :
    l ≤ a ∧ a < u := by
  rcases h with ⟨hl,hu⟩
  unfold Geometry.coord at hl hu
  constructor
  · by_contra! lt
    have hcast : (a:ℝ)+1 ≤ (l:ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr lt
    linarith only [hcast,ht',hl]
  have hcast : (a:ℝ) < (u:ℝ) := by linarith only [ht,hu]
  exact_mod_cast hcast

theorem indispensable {s : List Address} {R : ℝ} {i : Address}
    (alone : PrivateCorner i) (cov : CoversDisk s R) (hi : Needed R i) : i ∈ s := by
  let F : ℝ → ℝ := fun t => ((left i : ℝ)+t)^2 + ((bottom i : ℝ)+t)^2
  have h0 : F 0 < R := by
    change (((left i)^2+(bottom i)^2 : ℕ) : ℝ) < R at hi
    simpa only [F, Nat.cast_add, Nat.cast_pow, add_zero] using hi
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
  let x := ((left i : ℝ)+t)/100000000
  let z := ((bottom i : ℝ)+t)/100000000
  have hx : 0 ≤ x := by unfold x; positivity
  have ho : x ≤ z := by
    have hlo : left i ≤ bottom i := le_max_left _ _
    have h : (left i:ℝ) ≤ (bottom i:ℝ) := by exact_mod_cast hlo
    dsimp [x,z]; linarith only [h]
  have hr : 10000000000000000 * (x^2+z^2) ≤ R := by
    have eq : 10000000000000000 * (x^2+z^2) = F t := by dsimp [x,z,F]; ring
    exact eq.le.trans htR.le
  have hz : 1/5 < z := by
    have h : (20000000:ℝ) ≤ (bottom i : ℝ) := by exact_mod_cast alone.1
    dsimp [z]; linarith only [ht,h]
  obtain ⟨j,hj,u,v⟩ := (cov x z hx ho hr).resolve_left (not_le.mpr hz)
  have l := half_open (a := left i) ht ht' u
  have b := half_open (a := bottom i) ht ht' v
  exact (alone.2 j l.1 l.2 b.1 b.2).symm ▸ hj

theorem exact_disk (corner : ∀ i, PrivateCorner i)
    {s : List Address} {R : ℝ} (bound : R ≤ 8510000000000000) :
    CoversDisk s R ↔ ∀ i, Needed R i → i ∈ s :=
  ⟨fun cov i => indispensable (corner i) cov, disk_of_needed bound⟩

end CQC.Cover.Boxes.Recorded.Concrete.Radial
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.disk_of_needed
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.half_open
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.indispensable
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.exact_disk
