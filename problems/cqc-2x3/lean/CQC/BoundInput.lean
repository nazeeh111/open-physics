import CQC.JetFreeAtoms
import CQC.JetCarrier
import CQC.MatrixCurvature
import CQC.MatrixW

/-! The domain of one numerical check. A single coordinate triple
represents all atom entries, parameters and Taylor polynomials.
There is no assumption that an arbitrary point in the enclosing
box represents a physical state. -/
noncomputable section
namespace CQC.Cover.Boxes.Enclose
open CQC.Cover.Grid Recorded CQC.Testing.Trial

structure Sample (r : Entry) (L : Leaf) where
  u : ℝ
  v : ℝ
  w : Point
  belongs : Scaling.At r L u v w

def zone (r : Entry) (L : Leaf) : Zone :=
  ⟨Sample r L,Sample.w,fun i => i.belongs.inside⟩

variable (r : Entry) (L : Leaf)

def first : Bound (zone r L) :=
  ⟨L.x,fun t : Sample r L => r.x t.u,fun t : Sample r L => t.belongs.x⟩
def second : Bound (zone r L) :=
  ⟨L.z,fun t : Sample r L => r.z t.v,fun t : Sample r L => t.belongs.z⟩
def param (i : ℕ) : Bound (zone r L) :=
  ⟨L.p i,fun t : Sample r L => r.atParam t.u t.v i,fun t : Sample r L => t.belongs.p i⟩

def boundedAtom (h : Scaling.allowB r L = true) (d : Bool) (i j : Fin 7) :
    Bound (zone r L) :=
  ⟨Scaling.bounded r L d i j,
   fun t : Sample r L => Scaling.select d (r.boundedAtom t.u t.v) i j,
   fun t : Sample r L => Scaling.bounded_ok t.belongs h d i j⟩

def freeAtom (h : Scaling.allowF r L = true) (d : Bool) (i j : Fin 7) :
    Bound (zone r L) :=
  ⟨Scaling.free r L d i j,
   fun t : Sample r L => Scaling.select d (r.freeAtom t.u t.v) i j,
   fun t : Sample r L => Scaling.free_ok t.belongs h d i j⟩

def mixed (h : Scaling.allowF r L = true) : Bound (zone r L) :=
  ⟨Scaling.mixedValue r L,fun t : Sample r L => (r.freeAtom t.u t.v).θ,
   fun t : Sample r L => Scaling.mixed_ok t.belongs h⟩

variable {V : Zone}

def valid (a : J) : Prop := Series.radius (a*a) < unit
def joint (a b : J) : Prop := Series.radius (a*a+b*b) < unit

instance (a : J) : Decidable (valid a) := inferInstanceAs (Decidable (Series.radius (a*a) < unit))
instance (a b : J) : Decidable (joint a b) :=
  inferInstanceAs (Decidable (Series.radius (a*a+b*b) < unit))

def alongD (a : Bound V) (n : ℕ) (ha : ∀ t, 0 ≤ a.real t) (hs : valid a.jet) : Bound V :=
  ⟨Series.dJet a.jet n,fun t => d (a.real t),
   fun t => (Series.curves (V.inside t) (a.ok t) (ha t) hs n).1⟩

def alongE (a : Bound V) (n : ℕ) (ha : ∀ t, 0 ≤ a.real t) (hs : valid a.jet) : Bound V :=
  ⟨Series.eJet a.jet n,fun t => e (a.real t),
   fun t => (Series.curves (V.inside t) (a.ok t) (ha t) hs n).2⟩

def alongW (a b : Bound V) (n : ℕ) (hs : joint a.jet b.jet) : Bound V :=
  ⟨Series.wJet (a.jet*a.jet) (b.jet*b.jet) n,
   fun t => Vertical.W (a.real t^2) (b.real t^2),
   fun t => Series.wJet_ok (V.inside t) (Series.square (V.inside t) (a.ok t))
    (Series.square (V.inside t) (b.ok t)) (sq_nonneg _) (sq_nonneg _) hs n⟩

theorem first_nonneg (t : Sample r L) : 0 ≤ (first r L).real t := t.belongs.hx.le
theorem second_nonneg (t : Sample r L) : 0 ≤ (second r L).real t := t.belongs.z_pos.le

end CQC.Cover.Boxes.Enclose
