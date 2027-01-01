import CQC.RadialOptimal
import CQC.RadialBands

/-! Characterize simultaneous bounds on the two ordered readout means.
The cover is closed, so strict dominance of an omitted lower corner is
the obstruction. This works on the diagonal and on the fair axis. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor
open CQC.Cover.Geometry Set
set_option maxHeartbeats 2800000
set_option maxRecDepth 65536

/-- A, B are upper bounds on the smaller and larger biases. -/
def Fits (s : List Address) (A B : ℝ) : Prop :=
  ∀ x z : ℝ, 0 ≤ x → x ≤ z → x ≤ A → z ≤ B → z ≤ 1/5 ∨ hit s x z

def Avoids (s : List Address) (A B : ℝ) : Prop :=
  ∀ i : Address, i ∉ s → A ≤ Geometry.coord (left i) ∨ B ≤ Geometry.coord (bottom i)

variable {s : List Address} {A B : ℝ}

theorem stop (allPrivate : ∀ i, PrivateCorner i) (h : Fits s A B) :
    Avoids s A B := by
  intro i out
  by_contra! lt
  obtain ⟨ma,mb⟩ := lt
  have ax : 0 < 100000000*A-(left i : ℝ) := by
    unfold Geometry.coord at ma
    linarith only [ma]
  have bz : 0 < 100000000*B-(bottom i : ℝ) := by
    unfold Geometry.coord at mb
    linarith only [mb]
  obtain ⟨t,ht,hh⟩ := exists_between
    (lt_min zero_lt_one (lt_min ax bz))
  obtain ⟨ht',bounds⟩ := lt_min_iff.mp hh
  obtain ⟨hx',hz'⟩ := lt_min_iff.mp bounds
  let x := ((left i : ℝ)+t)/100000000
  let z := ((bottom i : ℝ)+t)/100000000
  have hx : 0 ≤ x := by unfold x; positivity
  have ho : x ≤ z := by
    have hlo : left i ≤ bottom i := le_max_left _ _
    have le : (left i:ℝ) ≤ (bottom i:ℝ) := by exact_mod_cast hlo
    dsimp [x,z]; linarith only [le]
  have hz : 1/5 < z := by
    have le : (20000000:ℝ) ≤ (bottom i : ℝ) := by exact_mod_cast (allPrivate i).1
    dsimp [z]; linarith only [ht,le]
  have ha : x ≤ A := by dsimp [x]; linarith only [hx']
  have hb : z ≤ B := by dsimp [z]; linarith only [hz']
  obtain ⟨j,hj,u,v⟩ := (h x z hx ho ha hb).resolve_left (not_le.mpr hz)
  have l := half_open (a := left i) ht ht' u
  have b := half_open (a := bottom i) ht ht' v
  exact out ((allPrivate i).2 j l.1 l.2 b.1 b.2 ▸ hj)

theorem fill (test : Avoids s A B) (pos : 0 < A) (ord : A ≤ B)
    (size : A^2 + B^2 < 851/1000) : Fits s A B := by
  intro x z hx ho ha hb
  have scaled (u v : ℝ) (hv : 0 < v) (hu : u ≤ v) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
      t*u < v :=
    (mul_le_mul_of_nonneg_left hu ht.1).trans_lt (mul_lt_of_lt_one_left hv ht.2)
  have hB : B ≤ 1999/2000 := by
    nlinarith only [size,sq_nonneg A,sq_nonneg (B-1999/2000)]
  let S := {t : ℝ | t*z ≤ 1/5} ∪ {t : ℝ | hit s (t*x) (t*z)}
  have hc : IsClosed S :=
    (isClosed_le (continuous_id.mul continuous_const) continuous_const).union (closed_hits s x z)
  have hi : Ico (0:ℝ) 1 ⊆ S := by
    intro t ht
    rcases le_or_gt (t*z) (1/5) with small|large
    · exact Or.inl small
    have ax := scaled x A pos ha ht
    have bz := scaled z B (pos.trans_le ord) hb ht
    have px := mul_nonneg ht.1 hx
    have ox := mul_le_mul_of_nonneg_left ho ht.1
    rcases locate px ox large (bz.le.trans hB) with ⟨i,u,v⟩|m
    · refine Or.inr ⟨i, ?_,u,v⟩
      by_contra out
      rcases test i out with a|b
      · exact (not_le.mpr ax) (a.trans u.1)
      have c : Geometry.coord (bottom i) ≤ t*z := by
        unfold bottom
        rcases le_total (left i) (Index.entry i).region.low with e|e
        · rw [max_eq_right e]; exact v.1
        rw [max_eq_left e]; exact u.1.trans ox
      exact (not_le.mpr bz) (b.trans c)
    linarith only [pow_le_pow_left₀ px ax.le 2,pow_le_pow_left₀ (px.trans ox) bz.le 2,
      size,m.2]
  have h : (1:ℝ) ∈ closure (Ico (0:ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact ⟨zero_le_one,le_rfl⟩
  have v : (1:ℝ)*z ≤ 1/5 ∨ hit s (1*x) (1*z) := (closure_minimal hi hc) h
  simpa only [one_mul] using v

end CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.stop
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.fill
