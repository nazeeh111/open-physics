import CQC.VerticalCurvature
import CQC.VerticalFirst
import CQC.JetInputs

/-! A single rational recurrence for the interval and quadratic evaluations
of the three power series, including the slope used for a horizontal tangent.
All equations are for finite sums. No assumption about convergence is made. -/

namespace CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Grid

class Fractions (R : Type) where
  ratio : ℕ → ℕ → R

export Fractions (ratio)

instance : Fractions I where
  ratio a b := I.rat a b

instance : Fractions J where
  ratio a b := J.fromInterval (I.rat a b)

structure Acc (R : Type) where
  left : R
  right : R
  p : R
  q : R
  f : R
  k : R
  d : R
  w : R
  dx : R

variable {R : Type} [Add R] [Sub R] [Mul R] [Fractions R]

def step (s t : R) (n : ℕ) (h : Acc R) : Acc R :=
  let a := s*h.left
  let b := t*h.right
  let m : R := ratio 1 (2*n+3)
  let c₀ : R := ratio 79 100
  let sum := s+t
  ⟨a,b,sum*h.p+b,sum*h.q+a,sum*h.f+h.p,
    h.k+((h.p+h.q)*ratio 1 (n+2)-c₀*h.right)*m,
    h.d+(h.q-c₀*h.right)*m,
    h.w+(h.p-c₀*ratio (n+1) 1*h.right)*m,
    h.dx+h.f*m⟩

def eval (s t : R) : ℕ → Acc R
  | 0 =>
    let z : R := ratio 0 1
    let o : R := ratio 1 1
    ⟨o,o,o,o,z,z,z,z,z⟩
  | n+1 => step s t n (eval s t n)

structure Encloses (H : R → ℝ → Prop) : Prop where
  rat : ∀ a b : ℕ, 0 < b → H (ratio a b) ((a:ℝ)/b)
  add : ∀ {x y : R} {s t : ℝ}, H x s → H y t → H (x+y) (s+t)
  sub : ∀ {x y : R} {s t : ℝ}, H x s → H y t → H (x-y) (s-t)
  mul : ∀ {x y : R} {s t : ℝ}, H x s → H y t → H (x*y) (s*t)

theorem interval : Encloses I.Has := by
  refine ⟨?_,fun h k => h.add k,fun h k => h.sub k,fun h k => h.mul k⟩
  intro a b hb
  change (I.rat a b).Has _
  simpa only [Int.cast_natCast] using
    (I.exact_rat (a : ℤ) (b := (b:ℤ)) (by exact_mod_cast hb))

theorem quadratic {v : Point} (hv : v.Inside) :
    Encloses (fun p : J => p.Has v) :=
  ⟨fun a b h => J.interval_ok v (interval.rat a b h),
    fun h k => J.Has.add h k, fun h k => J.Has.sub h k, fun h k => J.Has.mul hv h k⟩

structure Contains (H : R → ℝ → Prop) (r : Acc R) (s t : ℝ) (n : ℕ) : Prop where
  left : H r.left (s^n)
  right : H r.right (t^n)
  p : H r.p (base t s n)
  q : H r.q (base s t n)
  f : H r.f (firstX s t s n)
  k : H r.k (partialK s t n)
  d : H r.d (partialSum (termD s t) n)
  w : H r.w (partialW s t n)
  dx : H r.dx (partialSum (deltaX s t s) n)

private theorem partial_next (a : ℕ → ℝ) (n : ℕ) :
    partialSum a (n+1) = partialSum a n + a n := Finset.sum_range_succ _ _

variable {H : R → ℝ → Prop} {s t : ℝ} {x y : R}

set_option maxHeartbeats 1200000 in
theorem contains_step (e : Encloses H) (hx : H x s) (hy : H y t)
    {n : ℕ} {r : Acc R} (h : Contains H r s t n) :
    Contains H (step x y n r) s t (n+1) := by
  have a := e.mul hx h.left
  have b := e.mul hy h.right
  rw [← pow_succ'] at a b
  have z := e.add hx hy
  have m := e.rat 1 (2*n+3) (by omega)
  have q := e.rat 1 (n+2) (by omega)
  have g := e.rat (n+1) 1 (by omega)
  have k : H (ratio 79 100) c := by simpa only [c,Nat.cast_ofNat] using e.rat 79 100 (by decide)
  push_cast at m q g
  rw [div_one] at g
  refine ⟨a,b,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [base_next,add_comm t s]
    exact e.add (e.mul z h.p) b
  · rw [base_next]
    exact e.add (e.mul z h.q) a
  · rw [firstX]
    exact e.add (e.mul z h.f) h.p
  · rw [partialK,partial_next,k_base,both]
    simpa only [partialK,div_eq_mul_inv,one_mul] using
      e.add h.k (e.mul (e.sub (e.mul (e.add h.p h.q) q) (e.mul k h.right)) m)
  · rw [partial_next,d_base]
    simpa only [div_eq_mul_inv,one_mul] using
      e.add h.d (e.mul (e.sub h.q (e.mul k h.right)) m)
  · rw [partialW,partial_next,w_base]
    simpa only [partialW,div_eq_mul_inv,one_mul] using
      e.add h.w (e.mul (e.sub h.p (e.mul (e.mul k g) h.right)) m)
  rw [partial_next,deltaX]
  simpa only [div_eq_mul_inv,one_mul] using e.add h.dx (e.mul h.f m)

theorem contains (e : Encloses H) (hx : H x s) (hy : H y t) (n : ℕ) :
    Contains H (eval x y n) s t n := by
  induction n with
  | zero =>
    have z : H (ratio 0 1) 0 := by simpa using e.rat 0 1 (by decide)
    have o : H (ratio 1 1) 1 := by simpa using e.rat 1 1 (by decide)
    constructor <;>
      simp only [eval,partialK,partialW,partialSum,Finset.range_zero,Finset.sum_empty,
        pow_zero,base_zero,firstX] <;> first | exact z | exact o
  | succ n ih => exact contains_step e hx hy ih

end CQC.Cover.Vertical.Arithmetic
