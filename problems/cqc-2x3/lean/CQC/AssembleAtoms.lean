import CQC.ScaleSum

/-! Fixed comparisons versus varying weights. Only the atom tests
quantify over qutrits. The weights, scales, and orientations at an
individual point are scalar data. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix Finset CQC.Cover.Physical CQC.Cover.Physical.Bloch
open scoped Matrix ComplexOrder

structure BAtom where
  N : Coeff
  D : Coeff
  d : ℝ
  f : ℝ
  e : ℝ
  p : Pivot d e
  q : Pivot f e

structure UAtom where
  N : Coeff
  D : Coeff
  θ : ℝ
  d : ℝ
  p : Pivot d 0
  nSparse : sparse N
  dSparse : sparse D

def BAtom.Test (a : BAtom) := Comparison a.N a.D 0 (Band a.d a.e) (Band a.f a.e)

def UAtom.Test (a : UAtom) := Comparison a.N a.D a.θ (fun _ => True) (Band a.d 0)

def BAtom.atPoint (a : BAtom) (x z : ℝ) (k : Bool) : Atom :=
  oriented a.N a.D (a.p.factor (if k then x else z))
    (a.q.factor (if k then z else x)) k

structure Weight where
  a : ℝ
  b : ℝ
  d : ℝ

def Weight.Valid (w : Weight) := 0 ≤ w.a ∧ 0 ≤ w.d ∧ w.b^2 ≤ w.a*w.d

def UAtom.atPoint (a : UAtom) (z : ℝ) (w : Weight) : Atom where
  N := weights (rescale a.N 1 (a.p.factor z)) w.a w.b w.d
  D := weights (rescale a.D 1 (a.p.factor z)) w.a w.b w.d
  θ := w.d*(a.θ*(a.p.factor z)^2)

variable {ι : Type} [Fintype ι]

def boundedSum (T : ι → BAtom) (w : ι × Bool → ℝ) (x z : ℝ) :=
  Atom.combine (fun i : ι × Bool => (T i.1).atPoint x z i.2) w

def freeSum (T : ι → UAtom) (w : ι → Weight) (z : ℝ) :=
  Atom.combine (fun i => (T i).atPoint z (w i)) (fun _ => 1)

variable {x z : ℝ} {C : Mat B} {X Y : Readout}

theorem bounded_sum {T : ι → BAtom} (ht : ∀ i, (T i).Test) {w : ι × Bool → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hx : 0 ≤ x) (hx' : x < 1) (hz : 0 ≤ z) (hz' : z < 1)
    (h : Legal C X Y x z) :
    0 ≤ core C X.op Y.op (boundedSum T w x z).N (boundedSum T w x z).D := by
  have he : 0 ≤ (boundedSum T w x z).value C X.op Y.op := by
    apply Atom.nonnegative _ _ hw
    intro i
    exact orientation h hx hx' hz hz' (T i.1).p (T i.1).q (ht i.1) i.2
  have hz₀ : (boundedSum T w x z).θ = 0 := by
    simp [boundedSum,Atom.combine,BAtom.atPoint,oriented]
  simpa only [Atom.value,augmented,hz₀,zero_mul,add_zero] using he

theorem free_sum {T : ι → UAtom} (ht : ∀ i, (T i).Test) {w : ι → Weight}
    (hw : ∀ i, (w i).Valid) (hz : 0 ≤ z) (hz' : z < 1) (h : Legal C X Y x z) :
    0 ≤ (freeSum T w z).value C (normal X x) Y.op := by
  apply Atom.nonnegative _ _ (fun _ => zero_le_one)
  intro i
  obtain ⟨ha,hd,hb⟩ := hw i
  exact unbounded_transfer h hz hz' (T i).p (ht i) (T i).nSparse (T i).dSparse ha hd hb

end CQC.Cover.Boxes
