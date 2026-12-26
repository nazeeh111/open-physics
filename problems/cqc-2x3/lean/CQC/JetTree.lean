import CQC.JetInputs

/-! Soundness of binary subdivisions with an untrusted choice of
axis, depth and auxiliary leaf data. Both children include the cut.
The third normalized coordinate may be chosen independently. -/
namespace CQC.Cover.Grid

def I.firstHalf (a : I) : I := ⟨a.lo,a.mid⟩
def I.lastHalf (a : I) : I := ⟨a.mid,a.hi⟩

theorem I.Has.halves {a : I} {x : ℝ} (h : a.Has x) :
    a.firstHalf.Has x ∨ a.lastHalf.Has x := by
  rcases le_total x (val a.mid) with e|e
  · exact Or.inl ⟨h.1,e⟩
  exact Or.inr ⟨e,h.2⟩

inductive Cuts (α : Type) where
  | leaf (tag : α)
  | first (left right : Cuts α)
  | second (low high : Cuts α)

namespace Cuts

variable {α : Type}

def run (p : α → I → I → Bool) : Cuts α → I → I → Bool
  | .leaf tag,a,b => p tag a b
  | .first L R,a,b => run p L a.firstHalf b && run p R a.lastHalf b
  | .second L R,a,b => run p L a b.firstHalf && run p R a b.lastHalf

def verify (tree : Cuts α) (p : α → I → I → Bool) :=
  run p tree I.zeroOne I.zeroOne

theorem sound {p : α → I → I → Bool} {P : ℝ → ℝ → Prop}
    (ok : ∀ tag a b, p tag a b = true → ∀ x y, a.Has x → b.Has y → P x y)
    {tree : Cuts α} {a b : I} (h : run p tree a b = true) {x y : ℝ}
    (hx : a.Has x) (hy : b.Has y) : P x y := by
  induction tree generalizing a b with
  | leaf tag => exact ok tag a b h x y hx hy
  | first L R ih ik =>
    rw [run,Bool.and_eq_true] at h
    exact hx.halves.elim (fun ha => ih h.1 ha hy) (fun ha => ik h.2 ha hy)
  | second L R ih ik =>
    rw [run,Bool.and_eq_true] at h
    exact hy.halves.elim (fun hb => ih h.1 hx hb) (fun hb => ik h.2 hx hb)

theorem verify_on_square {p : α → I → I → Bool} {P : ℝ → ℝ → Prop}
    (ok : ∀ tag a b, p tag a b = true → ∀ (w : Point) (x y : ℝ), w.Inside →
      (J.xVar a).Has w x → (J.yVar b).Has w y → P x y)
    {tree : Cuts α} (h : tree.verify p = true)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    P x y := by
  have base {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : I.zeroOne.Has t := by
    simpa only [I.zeroOne,I.Has,val_zero,val_unit,Set.mem_Icc] using ht
  refine sound (p := p) (tree := tree) (P := P) ?_ h (base hx) (base hy)
  intro tag a b hb u v hu hv
  obtain ⟨w,hw,ha,hc,_⟩ := J.coordinates hu hv I.has_zero
  exact ok tag a b hb w u v hw ha hc

end Cuts
end CQC.Cover.Grid
