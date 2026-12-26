import CQC.WeylRectangles

/-! Shared unit trace expansions with independent integer multipliers. -/

noncomputable section
namespace CQC.Cover.Weyl.Rectangle
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Packed CQC.Cover.Boxes CQC.Cover.Weyl.Square
/-- The table for a unit trace. Its coefficients are small integers.
Only the multiplier changes between catalogue entries. -/
structure Pattern where
  tail : List Letter
  extra : Letter
  terms : Nodes

namespace Pattern
variable (p : Pattern)

def row (m : ℤ) : TraceRow := ⟨p.tail,p.extra,m⟩
def packet (m : ℤ) := array [(0,m)] p.terms

def tested (a : Plan) :=
  arrayOK [(0,1)] p.terms && checkRows [p.row 1] (p.packet 1) a

structure Correct : Prop where
  range : arrayOK [(0,1)] p.terms = true
  exact_one : Encoded [p.row 1] (p.packet 1)

theorem of_test {a : Plan} (h : p.tested a = true) : p.Correct := by
  simp only [tested,Bool.and_eq_true] at h
  exact ⟨h.1,encode h.2⟩

theorem single_array {m : ℤ} (h : arrayOK [(0,m)] p.terms = true) (f : ℕ → ℂ) :
    (p.packet m).eval f = (m:ℂ)*nodesEval p.terms f := by
  rw [packet,array_expand h,nodes_cons]
  simp [nodesEval]

variable {p}

theorem Correct.scale (hc : p.Correct) {m : ℤ} (hm : |m| < 2^135) :
    Encoded [p.row m] (p.packet m) := by
  intro w
  have he : arrayOK [(0,m)] p.terms = true := by
    have h := hc.range
    simp only [arrayOK,Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1,by
      simp only [sane,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨by decide +kernel,hm⟩,trivial⟩⟩,h.2⟩
  have hu := hc.exact_one w
  rw [single_array _ hc.range,Int.cast_one,one_mul] at hu
  rw [single_array _ he,hu,mul_neg,← orbit_mul]
  congr 1
  apply orbit_congr
  intro v
  simp only [Square.total,TraceRow.cost,row,Int.cast_one,one_mul,add_zero,mul_assoc]

end Pattern

abbrev InstanceList := List (Pattern × ℤ)

def bundle : InstanceList → Batch
  | [] => .void 0
  | (p,m)::t => (p.packet m).merge (bundle t)

def rows : InstanceList → List TraceRow
  | [] => []
  | (p,m)::t => p.row m :: rows t

def good : InstanceList → Prop
  | [] => True
  | (p,_)::t => p.Correct ∧ good t

def smallMultipliers (z : InstanceList) := z.all (fun t => decide (|t.2| < 2^135))

theorem bundle_encoded {z : InstanceList} (h : good z) (hs : smallMultipliers z = true) :
    Encoded (rows z) (bundle z) := by
  induction z with
  | nil => exact Encoded.empty
  | cons t l ih =>
    obtain ⟨p,m⟩ := t
    rw [good] at h
    simp only [smallMultipliers,List.all_cons,decide_eq_true_eq,Bool.and_eq_true] at hs
    exact (h.1.scale hs.1).join (ih h.2 hs.2)

end CQC.Cover.Weyl.Rectangle
