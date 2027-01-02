import CQC.AnchorCriterion
import CQC.PrivateCorners
import CQC.RadialPhysical

/-! The least subfamily of the bias rectangles covering a lower set.
The full cover may itself fail. When it succeeds, every subcover must
contain precisely specified addresses, and those addresses suffice.
The vertical axis requires a one-coordinate perturbation. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet
open CQC.Cover.Geometry Set
set_option maxHeartbeats 30000000
set_option maxRecDepth 131072

abbrev Region := ℝ → ℝ → Prop

/-- Membership is inherited by every smaller nonnegative ordered pair. -/
def Down (K : Region) : Prop :=
  ∀ x z : ℝ, 0 ≤ x → x ≤ z → K x z →
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → u ≤ x → v ≤ z → K u v

def Covered (K : Region) (s : List Address) : Prop :=
  ∀ x z : ℝ, 0 ≤ x → x ≤ z → K x z → region s x z

/-- A boundary on the axis may demand a rectangle of left endpoint zero. -/
def Forces (K : Region) (i : Address) : Prop :=
  ∃ x z : ℝ, 0 ≤ x ∧ x ≤ z ∧ K x z ∧ Geometry.coord (bottom i) < z ∧
    (Geometry.coord (left i) < x ∨ (x = 0 ∧ left i = 0))

def Feasible (K : Region) : Prop := Covered K (List.finRange 1753)

variable {K : Region} {s : List Address}

theorem positive_right : ∀ i : Address, 0 < (Index.entry i).region.right := by
  have h : (List.finRange 1753).all
      (fun j => decide (0 < (Index.entry j).region.right)) = true := by decide +kernel
  exact fun i => of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

theorem axis {B : ℝ} {i : Address} (h : Anchor.Fits s 0 B) (a : left i = 0)
    (b : Geometry.coord (bottom i) < B) : i ∈ s := by
  have bz : 0 < 100000000*B-(bottom i : ℝ) := by
    unfold Geometry.coord at b
    linarith only [b]
  obtain ⟨t,ht,limit⟩ := exists_between (lt_min zero_lt_one bz)
  obtain ⟨ht',small⟩ := lt_min_iff.mp limit
  let z := ((bottom i : ℝ)+t)/100000000
  have hz : 1/5 < z := by
    have le : (20000000:ℝ) ≤ (bottom i : ℝ) := by exact_mod_cast (Inventory.exposed i).1
    dsimp [z]
    linarith only [ht,le]
  have hb : z ≤ B := by dsimp [z]; linarith only [small]
  have z0 : 0 ≤ z := by linarith only [hz]
  obtain ⟨j,hj,u,v⟩ := (h 0 z le_rfl z0 le_rfl hb).resolve_left (not_le.mpr hz)
  have l : (Index.entry j).region.left ≤ left i := by
    rw [a]
    have ul := u.1
    unfold Geometry.coord at ul
    have le : ((Index.entry j).region.left : ℝ) ≤ 0 := by linarith only [ul]
    exact_mod_cast le
  have r : left i < (Index.entry j).region.right := by rw [a]; exact positive_right j
  have t' := half_open (a := bottom i) ht ht' v
  exact (Inventory.exposed i).2 j l r t'.1 t'.2 ▸ hj

theorem necessary (down : Down K) (cov : Covered K s) {i : Address}
    (need : Forces K i) : i ∈ s := by
  obtain ⟨x,z,hx,ho,q,b,a⟩ := need
  have h : Anchor.Fits s x z := fun u v hu hv m n =>
    cov u v hu hv (down x z hx ho q u v hu hv m n)
  rcases a with lt|⟨rfl,h0⟩
  · by_contra out
    rcases Anchor.stop Inventory.exposed h i out with h'|h'
    · exact (not_le.mpr lt) h'
    · exact (not_le.mpr b) h'
  exact axis h h0 b

theorem feasible (cov : Covered K s) : Feasible K := by
  intro x z hx ho q
  rcases cov x z hx ho q with h|⟨i,_,u,v⟩
  · exact .inl h
  exact .inr ⟨i,List.mem_finRange i,u,v⟩

theorem enough (down : Down K) (full : Feasible K)
    (takeAll : ∀ i, Forces K i → i ∈ s) : Covered K s := by
  intro x z hx ho q
  let S := {t : ℝ | t*z ≤ 1/5} ∪ {t : ℝ | hit s (t*x) (t*z)}
  have hc : IsClosed S :=
    (isClosed_le (continuous_id.mul continuous_const) continuous_const).union (closed_hits s x z)
  have hi : Ico (0:ℝ) 1 ⊆ S := by
    intro t ht
    have px := mul_nonneg ht.1 hx
    have ox := mul_le_mul_of_nonneg_left ho ht.1
    have tx := mul_le_of_le_one_left hx ht.2.le
    have tz := mul_le_of_le_one_left (hx.trans ho) ht.2.le
    have scaled := down x z hx ho q (t*x) (t*z) px ox tx tz
    rcases le_or_gt (t*z) (1/5) with small|large
    · exact .inl small
    obtain ⟨i,_,u,v⟩ := (full _ _ px ox scaled).resolve_left (not_le.mpr large)
    have b : Geometry.coord (bottom i) ≤ t*z := by
      unfold bottom
      rcases le_total (left i) (Index.entry i).region.low with e|e
      · rw [max_eq_right e]; exact v.1
      rw [max_eq_left e]; exact u.1.trans ox
    have hz : 0 < z := by linarith only [large,tz]
    refine Or.inr ⟨i,takeAll i ⟨x,z,hx,ho,q,b.trans_lt (mul_lt_of_lt_one_left hz ht.2),?_⟩,u,v⟩
    rcases hx.eq_or_lt with h|pos
    · refine Or.inr ⟨h.symm,?_⟩
      have l : Geometry.coord (left i) ≤ t*x := u.1
      unfold Geometry.coord at l
      have e : ((left i) : ℝ) ≤ 0 := by
        rw [← h,mul_zero] at l
        linarith only [l]
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast e)
    exact Or.inl (u.1.trans_lt (mul_lt_of_lt_one_left pos ht.2))
  have one : (1:ℝ) ∈ closure (Ico (0:ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact ⟨zero_le_one,le_rfl⟩
  have r : (1:ℝ)*z ≤ 1/5 ∨ hit s (1*x) (1*z) := (closure_minimal hi hc) one
  simpa only [region,one_mul] using r

theorem criterion (down : Down K) :
    Covered K s ↔ Feasible K ∧ ∀ i, Forces K i → i ∈ s :=
  ⟨fun h => ⟨feasible h,fun _ => necessary down h⟩,fun h => enough down h.1 h.2⟩

/-- No computability assumption on the target set is needed. -/
noncomputable def minimum (K : Region) : Finset Address := by
  classical
  exact Finset.univ.filter (Forces K)

theorem least (down : Down K) :
    Covered K s ↔ Feasible K ∧ minimum K ⊆ s.toFinset := by
  classical
  rw [criterion down]
  simp only [Finset.subset_iff,minimum,Finset.mem_filter,Finset.mem_univ,true_and,List.mem_toFinset]

theorem cost (down : Down K) (n : ℕ) :
    (∃ s : List Address, s.toFinset.card ≤ n ∧ Covered K s) ↔
      Feasible K ∧ (minimum K).card ≤ n := by
  constructor
  · rintro ⟨l,b,h⟩
    have k := (least down).mp h
    exact ⟨k.1,(Finset.card_le_card k.2).trans b⟩
  rintro ⟨f,b⟩
  refine ⟨(minimum K).toList,?_,(least down).mpr ⟨f,?_⟩⟩
  · rw [Finset.toList_toFinset]; exact b
  rw [Finset.toList_toFinset]

end CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.positive_right
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.axis
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.necessary
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.feasible
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.enough
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.criterion
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.least
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.cost
