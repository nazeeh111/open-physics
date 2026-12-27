import CQC.JetShort
import CQC.JetInverse
import CQC.JetMatrix

/-! A scalar and its verified enclosure over a common family of
evaluation points. The integer projection is independent of the
real witness. Only that projection enters a matrix decision. -/
namespace CQC.Cover.Grid
open Finset

structure Zone where
  Domain : Type
  point : Domain → Point
  inside : ∀ i, (point i).Inside

noncomputable section

structure Bound (V : Zone) where
  jet : J
  real : V.Domain → ℝ
  ok : ∀ t, jet.Has (V.point t) (real t)

namespace Bound
variable {V : Zone}

theorem ext {a b : Bound V} (h : a.jet = b.jet) (g : ∀ t, a.real t = b.real t) : a = b := by
  rcases a with ⟨x,y,_⟩
  rcases b with ⟨x',y',_⟩
  change x = x' at h
  have he : y = y' := funext g
  subst x'; subst y'; rfl

instance : Zero (Bound V) := ⟨⟨0,fun _ => 0,fun _ => J.zero_ok _⟩⟩
instance : One (Bound V) := ⟨⟨J.integer 1,fun _ => 1,fun _ => J.one_ok _⟩⟩
instance : Add (Bound V) := ⟨fun a b =>
  ⟨a.jet+b.jet,fun t => a.real t+b.real t,fun t => (a.ok t).add (b.ok t)⟩⟩
instance : Neg (Bound V) := ⟨fun a =>
  ⟨-a.jet,fun t => -a.real t,fun t => (a.ok t).neg⟩⟩
instance : Sub (Bound V) := ⟨fun a b => a + -b⟩
instance : Mul (Bound V) := ⟨fun a b => ⟨a.jet.times b.jet,fun t => a.real t*b.real t,
  fun t => (a.ok t).times (V.inside t) (b.ok t)⟩⟩

instance : AddCommMonoid (Bound V) where
  zero := 0
  add := (· + ·)
  add_assoc a b c := ext (add_assoc a.jet b.jet c.jet)
    (fun t => add_assoc (a.real t) (b.real t) (c.real t))
  add_zero a := ext (add_zero a.jet) (fun t => add_zero (a.real t))
  zero_add a := ext (zero_add a.jet) (fun t => zero_add (a.real t))
  add_comm a b := ext (add_comm a.jet b.jet) (fun t => add_comm (a.real t) (b.real t))
  nsmul := nsmulRec

def fraction (a b : ℤ) (h : 0 < b := by decide) : Bound V :=
  ⟨J.fraction a b,fun _ => (a:ℝ)/b,fun _ => J.fraction_ok _ _ h⟩

def inverse (p : Bound V) (hc : ∀ _ : V.Domain, p.jet.Safe = true) : Bound V :=
  ⟨p.jet.inverse,fun t => (p.real t)⁻¹,fun t => ((p.ok t).inverse (V.inside t) (hc t)).2⟩

@[simp] theorem real_zero (t : V.Domain) : (0 : Bound V).real t = 0 := rfl
@[simp] theorem real_one (t : V.Domain) : (1 : Bound V).real t = 1 := rfl
@[simp] theorem real_add (a b : Bound V) (t : V.Domain) :
    (a+b).real t = a.real t+b.real t := rfl
@[simp] theorem real_neg (a : Bound V) (t : V.Domain) :
    (-a).real t = -a.real t := rfl
@[simp] theorem real_sub (a b : Bound V) (t : V.Domain) :
    (a-b).real t = a.real t-b.real t := rfl
@[simp] theorem real_mul (a b : Bound V) (t : V.Domain) :
    (a*b).real t = a.real t*b.real t := rfl
@[simp] theorem real_fraction (a b : ℤ) (h : 0 < b) (t : V.Domain) :
    (fraction a b h).real t = (a:ℝ)/b := rfl
@[simp] theorem real_inverse (a : Bound V) (h) (t : V.Domain) :
    (a.inverse h).real t = (a.real t)⁻¹ := rfl

@[simp] theorem real_sum {ι : Type} (f : ι → Bound V) (s : Finset ι) (t : V.Domain) :
    (∑ i ∈ s, f i).real t = ∑ i ∈ s, (f i).real t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [sum_insert hi,real_add,ih]

@[simp] theorem real_if (p : Prop) [Decidable p] (a b : Bound V) (t : V.Domain) :
    (if p then a else b).real t = if p then a.real t else b.real t := by
  split <;> rfl

def table {ι : Type} (M : ι → ι → Bound V) : Table ι := fun i j => (M i j).jet

theorem certify {ι : Type} [LinearOrder ι] [Fintype ι]
    (M : ι → ι → Bound V) {s : Schedule ι} (h : passes (table M) s = true)
    (t : V.Domain) (A : Elimination.Form ι) (hs : Elimination.Symmetric A)
    (hr : ∀ i j, (M i j).real t = A i j) :
    ∀ v, 0 ≤ CQC.Rotation.quadratic A v := by
  refine positive_form (V.inside t) hs ?_ h
  intro i j _
  rw [← hr i j]
  exact (M i j).ok t

end Bound
end
end CQC.Cover.Grid
