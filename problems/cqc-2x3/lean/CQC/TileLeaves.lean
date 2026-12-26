import CQC.JetTree
import CQC.JetWeight
import CQC.TileExact

/-! At a leaf of the certified subdivision every recorded input,
including the signed weights, is represented at the same point
of the normalized cube. -/
namespace CQC.Cover.Boxes.Recorded
open CQC.Cover.Grid

structure Leaf where
  x : J
  z : J
  p : ℕ → J
  unsigned : ℕ → J
  signed : ℕ → Fin 3 → J

def Entry.leaf (r : Entry) (a b : I) : Leaf :=
  let X := J.xVar a
  let Y := J.yVar b
  ⟨linear r.region.left r.region.right X,linear r.region.low r.region.high Y,
   r.trials X Y,r.unsignedJets X Y,r.signedJets X Y⟩

structure Leaf.Contains (L : Leaf) (r : Entry) (u v : ℝ) (w : Point) : Prop where
  inside : w.Inside
  x : L.x.Has w (r.x u)
  z : L.z.Has w (r.z v)
  p : ∀ i, (L.p i).Has w (r.atParam u v i)
  unsigned : ∀ i, (L.unsigned i).Has w (scalar r.bank i u v)
  signed : ∀ i k, (L.signed i k).Has w (part (triple r.bank i u v) k)

theorem Entry.leaf_ok (r : Entry) {w : Point} {u v : ℝ} {a b : I} (hw : w.Inside)
    (hu : (J.xVar a).Has w u) (hv : (J.yVar b).Has w v) :
    (r.leaf a b).Contains r u v w :=
  ⟨hw,linear_ok hw hu _ _,linear_ok hw hv _ _,r.trials_ok hw hu hv,
    r.unsigned_ok hw hu hv,r.signed_ok hw hu hv⟩

theorem Entry.by_leaves {α : Type} {r : Entry} {p : α → Leaf → Bool} {tree : Cuts α}
    (sound : ∀ t L, p t L = true → ∀ u v w, L.Contains r u v w → r.Pass u v)
    (h : tree.verify (fun t a b => p t (r.leaf a b)) = true) : r.Verified := by
  exact Cuts.verify_on_square (P := r.Pass)
    (fun t a b hb w u v hw hu hv => sound t _ hb u v w (r.leaf_ok hw hu hv)) h

end CQC.Cover.Boxes.Recorded
