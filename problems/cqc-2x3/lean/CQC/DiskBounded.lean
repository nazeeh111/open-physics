import CQC.DiskScale
import CQC.DiskSeed

/-! The two bounded trials and the reverse trials of both limiting
systems. In the latter formulas the common x² factor has already
cancelled at strictly positive x. -/
namespace CQC.Cover.Boxes.Recorded.Sweep
open CQC.Cover.Grid CQC.Cover.Vertical CQC.Cover.Vertical.Arithmetic

def ordinary (X Z h : J) (p : ℕ → J) (i : ℕ) : Seed :=
  ⟨X,Z,square Z*h,Z*p (i+18),Z*p (i+17),p (i+21),p (i+22),p (i+23),false⟩

def backward (L : Leaf) (h : J) (i : ℕ) : Seed :=
  ⟨L.z,L.x,h,L.p i,zeroJ,L.p (i+1),L.p (i+2),L.p (i+3),true⟩

variable {r : Entry} {L : Leaf} {u v : ℝ} {w : Point}

theorem ordinary_has (e : L.Contains r u v w)
    {X Z h : J} {x z k : ℝ} (hx : X.Has w x) (hz : Z.Has w z) (hk : h.Has w k) (i : ℕ) :
    (ordinary X Z h L.p i).Has w (cleared (boundedPlan (r.atParam u v) k i) x z) := by
  have hw := e.inside
  refine ⟨hw,hx,hz,(square_ok hw hz).mul hw hk,hz.mul hw (e.p (i+18)),
    fun _ => hz.mul hw (e.p (i+17)),?_,by intro h; cases h⟩
  intro b a hb
  exact ((e.p (i+21)).add ((e.p (i+22)).mul hw hb)).add
    ((e.p (i+23)).mul hw (square_ok hw hb))

theorem backward_has (e : L.Contains r u v w)
    {h : J} {k : ℝ} (hk : h.Has w k) (i : ℕ) :
    let p := r.atParam u v
    let z := r.z v
    let x := r.x u
    (backward L h i).Has w
      ⟨z,x,k,p i,z*(p i+k*W (z^2) (x^2)),fun b => p (i+1)+p (i+2)*b+p (i+3)*b^2⟩ := by
  have hw := e.inside
  refine ⟨hw,e.z,e.x,hk,e.p i,(by intro h; cases h),?_,fun _ => reverse_zero _ _ _ _ _⟩
  intro b a hb
  exact ((e.p (i+1)).add ((e.p (i+2)).mul hw hb)).add
    ((e.p (i+3)).mul hw (square_ok hw hb))

theorem tail_has (e : L.Contains r u v w) (hx : 0 < r.x u) :
    (backward L (J.point unit) 20).Has w
      ((tailTrial (r.atParam u v) (r.x u) (r.z v)).model (r.z v) (r.x u)) := by
  rw [tailTrial,reverse_eq (r.x u) (r.z v) 1 _ _ _ _ _ _ hx
    (tailMoment (r.atParam u v)) rfl]
  have h : (J.point unit).Has w 1 := by simpa only [val_unit] using J.exact_point unit w
  exact backward_has e h 20

theorem second_has (e : L.Contains r u v w) (hx : 0 < r.x u) :
    (backward L (two-L.p 0) 43).Has w
      ((secondTrial (r.atParam u v) (r.x u) (r.z v)).model (r.z v) (r.x u)) := by
  rw [secondTrial,reverse_eq (r.x u) (r.z v) (2-r.atParam u v 0) _ _ _ _ _ _ hx
    (secondMoment (r.atParam u v)) rfl]
  exact backward_has e ((two_ok _).sub (e.p 0)) 43

end CQC.Cover.Boxes.Recorded.Sweep
