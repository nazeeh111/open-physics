import CQC.CornerSchur
import CQC.TileWeights

/-! Convexity before normalization. Both signed matrices and
the height are affine in the unnormalized coefficient data. -/
noncomputable section
namespace CQC.Cover.MomentBlock.Corner
open CQC.Rotation CQC.Cover.Boxes Finset

def join (t a b : ℝ) := (1-t)*a+t*b

def blend (t : ℝ) (p q : Data ℝ) : Data ℝ where
  h := join t p.h q.h
  j i := join t (p.j i) (q.j i)
  l i := join t (p.l i) (q.l i)
  U i k := join t (p.U i k) (q.U i k)
  V i k := join t (p.V i k) (q.V i k)

theorem join_nonneg {t a b : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ join t a b :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 hb)

theorem join_pos {t a b : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) : 0 < join t a b := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,join]; simpa using ha
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos h hb)

theorem interpolate_join (x z a b d e : ℝ) :
    interpolate x z a b d e = join x (join z a b) (join z d e) := by
  unfold interpolate join
  ring

theorem interpolate_pos {x z a b d e : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e) :
    0 < interpolate x z a b d e := by
  rw [interpolate_join]
  exact join_pos hx (join_pos hz ha hb) (join_pos hz hd he)

theorem q_join (U V : Three ℝ) (v : Triple ℝ) (t : ℝ) :
    quadratic (fun i k => join t (U i k) (V i k)) v =
      join t (quadratic U v) (quadratic V v) := by
  simp only [quadratic,join,Fin.sum_univ_three]
  ring

theorem r_join (j l v : Triple ℝ) (t : ℝ) :
    row (fun i => join t (j i) (l i)) v = join t (row j v) (row l v) := by
  simp only [row,join,Fin.sum_univ_three]
  ring

theorem Raw.blend {p q : Data ℝ} {t : ℝ} (hp : Raw p) (hq : Raw q)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : Raw (Corner.blend t p q) := by
  refine ⟨join_pos ht hp.1 hq.1,?_⟩
  intro s hs v a b
  dsimp only [Corner.blend]
  rw [q_join,q_join,r_join,r_join]
  refine (join_nonneg ht (hp.2 s hs v a b) (hq.2 s hs v a b)).trans_eq ?_
  unfold join
  ring

end CQC.Cover.MomentBlock.Corner
