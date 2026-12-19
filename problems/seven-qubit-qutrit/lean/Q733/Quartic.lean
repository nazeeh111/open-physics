import Q733.Orbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic core of the obstruction for the cyclic spectra. The
coordinates used for the three vectors may have different dimensions. -/

namespace Q733.Quartic
noncomputable section
open scoped ComplexConjugate
set_option maxHeartbeats 1000000

variable {I J : Type*} [Fintype I] [Fintype J]

def prodv (x : I → ℂ) (y : J → ℂ) (i : I × J) : ℂ := x i.1 * y i.2
def mix (x : I → ℂ) (y : J → ℂ) (i : I × J) : ℂ := x i.1 * conj (y i.2)

def form {A B : Type*} [Fintype A] [Fintype B] (W : A → B → ℂ)
    (u : A → ℂ) (v : B → ℂ) : ℂ :=
  ∑ i : A × B, conj (u i.1) * W i.1 i.2 * v i.2

def pt (W : I × J → I × J → ℂ) (p q : I × J) : ℂ :=
  W (p.1,q.2) (q.1,p.2)

def across (W : I × I → J × J → ℂ) (p q : I × J) : ℂ :=
  W (p.1,q.1) (q.2,p.2)

theorem partial_transpose (W : I × J → I × J → ℂ) (x : I → ℂ) (y : J → ℂ) :
    form W (mix x y) (mix x y) = form (pt W) (prodv x y) (prodv x y) := by
  let e : ((I × J) × (I × J)) ≃ ((I × J) × (I × J)) :=
    ⟨fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2)),
     fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2)), fun _ => rfl, fun _ => rfl⟩
  unfold form
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp [e, pt, prodv, mix]
  ring

theorem realignment (W : I × I → J × J → ℂ) (x : I → ℂ) (y : J → ℂ) :
    form W (mix x x) (mix y y) = form (across W) (prodv x y) (prodv x y) := by
  let e : ((I × I) × (J × J)) ≃ ((I × J) × (I × J)) :=
    ⟨fun p => ((p.1.1,p.2.2),(p.1.2,p.2.1)),
     fun p => ((p.1.1,p.2.1),(p.2.2,p.1.2)), fun _ => rfl, fun _ => rfl⟩
  unfold form
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp [e, across, prodv, mix]
  ring

theorem pair (W : I × I → J × J → ℂ) (B : I × J → I × J → ℂ)
    (x : I → ℂ) (y : J → ℂ) (h : (form B (mix x y) (mix x y)).re ≤ 0)
    (p : 0 < (form (pt B) (prodv x y) (prodv x y)).re +
      2 * (form (across W) (prodv x y) (prodv x y)).re) :
    0 < (form W (mix x x) (mix y y)).re := by
  rw [realignment]
  rw [partial_transpose] at h
  linarith

theorem diagonal (W : I × I → I × I → ℂ) (x : I → ℂ)
    (p : 0 < (form (pt W) (prodv x x) (prodv x x)).re) :
    0 < (form W (mix x x) (mix x x)).re := by
  rw [partial_transpose]
  exact p

theorem no_joint_form (a b c d e f : ℝ) (h : a+b+c+2*(d+e+f) ≤ 0)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) : False := by
  linarith

end
end Q733.Quartic
