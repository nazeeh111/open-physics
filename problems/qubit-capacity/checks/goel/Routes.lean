import Packed
import Six

/-! Comparison with two independent half-erasure channels. -/
noncomputable section
namespace QubitCapacity.Packed
open QubitCapacity.Rail

def indic {α : Type} [DecidableEq α] (x y : α) : ℝ := if x = y then 1 else 0

lemma indic_prod {α β : Type} [DecidableEq α] [DecidableEq β] (x y : α × β) :
    indic x y = indic x.1 y.1 * indic x.2 y.2 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  by_cases h : a = c <;> simp [indic,h]

def keep {α : Type} (a : α) (e : Bool) := if e then none else some a
def loss {α : Type} (a : α) (e : Bool) := if e then some a else none

def route {α : Type} [DecidableEq α] (a b : α) (x y : Option α) (e : Bool) :=
  indic (loss a e) (loss b e) * indic x (keep a e) * indic y (keep b e)

lemma er_eq {α : Type} [DecidableEq α] (a b : α) (x y : Option α) :
    er a b x y = (∑ e : Bool, route a b x y e) / 2 := by
  simp only [er, Fintype.sum_bool, route, keep, loss, indic]
  simp [ite_and, add_comm]
  split_ifs <;> rfl

lemma dep_eq (q : ℝ) (a b i j : Bool) :
    dep q a b i j = if a = b then
      Six.p (t q) * indic i a * indic j b + Six.r (t q) * indic i (!a) * indic j (!b)
    else t q * indic i a * indic j b := by
  cases a <;> cases b <;> cases i <;> cases j <;>
    simp [dep, indic, t, Six.p, Six.r, r] <;> ring

lemma delta (i : Out) (a : In) (f g x : Bool) :
    Six.ket i (Six.surviving a f g x) =
      indic i.1 x * (indic i.2.1 (keep a.2.1 f) * indic i.2.2 (keep a.2.2 g)) := by
  change indic i (Six.surviving a f g x) = _
  rw [indic_prod, indic_prod (i.2)]
  rfl

lemma absorb (H : Prop) [Decidable H] (r : ℝ) : (if H then r else 0) =
    (if H then 1 else 0) * r := by
  split <;> simp

lemma route_eq (q : ℝ) (a b : In) (i j : Out) (f g : Bool) :
    (if Six.lost a f g = Six.lost b f g then
      Six.branch (t q) a b f g (Six.ket i) (Six.ket j) else 0) =
      dep q a.1 b.1 i.1 j.1 * route a.2.1 b.2.1 i.2.1 j.2.1 f *
      route a.2.2 b.2.2 i.2.2 j.2.2 g := by
  rw [absorb]
  change indic (Six.lost a f g) (Six.lost b f g) * _ = _
  rw [indic_prod,dep_eq]
  simp only [Six.branch, delta, route]
  change indic (loss a.2.1 f) (loss b.2.1 f) * indic (loss a.2.2 g) (loss b.2.2 g) * _ = _
  split <;> ring

theorem effective (q : ℝ) (a b : In) (i j : Out) :
    eff q a b i j = Six.onUnit (t q) a b (Six.ket i) (Six.ket j) := by
  simp only [eff, er_eq, Six.onUnit, route_eq, Fintype.sum_bool]
  ring

end QubitCapacity.Packed
