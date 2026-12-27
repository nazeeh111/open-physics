import CQC.BoundInput
import CQC.BoundPlain

/-! A cover by independent cuts proves the matrix predicate on
all admissible points of the rectangle, including its edges. -/
noncomputable section
namespace CQC.Cover.Boxes.Enclose
open CQC.Cover.Grid Recorded

theorem byCuts {r : Entry} {α : Type} {test : α → Leaf → Bool} {tree : Cuts α}
    (leaf : ∀ plan L, test plan L = true → ∀ t : Sample r L, r.Matrices t.u t.v)
    (checked : tree.verify (fun p a b => test p (r.leaf a b)) = true) :
    r.Throughout Entry.Matrices := by
  let P := fun u v => u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 →
    0 < r.x u → r.x u ≤ r.z v → (r.x u)^2 + (r.z v)^2 < 1 → r.Matrices u v
  have trial : ∀ p a b, test p (r.leaf a b) = true → ∀ (w : Point) (u v : ℝ), w.Inside →
      (J.xVar a).Has w u → (J.yVar b).Has w v → P u v := by
    intro p a b h w u v hw hu hv ju jv hx ho hd
    exact leaf p (r.leaf a b) h ⟨u,v,w,⟨r.leaf_ok hw hu hv,ju,jv,hx,ho,hd⟩⟩
  intro u hu v hv
  exact Cuts.verify_on_square (P := P) (p := fun p a b => test p (r.leaf a b))
    trial checked u hu v hv hu hv

structure Steps (a b : ℕ) where
  nx : ℕ
  nz : ℕ
  nw : ℕ
  nr : ℕ
  low : Order a
  high : Order b

def common (r : Entry) (L : Leaf) := Scaling.allowF r L = true ∧
  valid L.x ∧ joint L.z L.x

instance (r : Entry) (L : Leaf) : Decidable (common r L) := by
  unfold common
  infer_instance

end CQC.Cover.Boxes.Enclose
