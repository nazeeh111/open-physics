import CQC.TilePacked
import CQC.CoverGeometry

/-! A rectangle and its four integer vertices. Only unsigned
orientation weights or positive semidefinite weight triples enter
the atom mixture. The remaining signed trial parameters are stored
separately, in the order of the paper's coefficient arrays. -/
set_option maxRecDepth 16384
namespace CQC.Cover.Boxes.Recorded
open CQC.Cover.Packed

inductive Kind where
  | bounded
  | unrestricted
  | tail
  deriving DecidableEq

def Kind.width : Kind → ℕ
  | .bounded => 54
  | .unrestricted => 47
  | .tail => 24

structure Entry where
  region : Geometry.Tile
  kind : Kind
  bank : ℕ
  params : ℕ
  dimensions : region.left < region.right ∧ 0 < region.low ∧ region.low < region.high ∧
    region.right^2+region.high^2 < 100000000^2
  ok : (if kind = .bounded then decide (0 < region.left) else checked bank (4*33)) = true

def signedWord (p i : ℕ) : ℤ :=
  let n := word 64 p i
  if n % 2 = 0 then (n/2 : ℕ) else -((n/2 : ℕ) : ℤ)

noncomputable section

def param (p i : ℕ) := (signedWord p i : ℝ)/100000000000

def Entry.atParam (r : Entry) (u v : ℝ) (i : ℕ) := interpolate u v
  (param r.params (4*i)) (param r.params (4*i+1))
  (param r.params (4*i+2)) (param r.params (4*i+3))

def axis (a b : ℕ) (u : ℝ) := Geometry.coord a + u*(Geometry.coord b-Geometry.coord a)

def Entry.x (r : Entry) (u : ℝ) := axis r.region.left r.region.right u
def Entry.z (r : Entry) (v : ℝ) := axis r.region.low r.region.high v

theorem Entry.free (r : Entry) (h : r.kind ≠ .bounded) : checked r.bank (4*33) = true := by
  simpa only [if_neg h] using r.ok

theorem Entry.weight (r : Entry) (h : r.kind ≠ .bounded) (i : Fin 33)
    {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    (triple r.bank i u v).Valid :=
  triple_ok (n := 33) (r.free h) i.isLt hu hv

theorem axis_surjective {a b : ℕ} (h : a < b) {x : ℝ}
    (hl : Geometry.coord a ≤ x) (hr : x ≤ Geometry.coord b) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, x = axis a b u := by
  have h₀ : Geometry.coord a < Geometry.coord b := by
    unfold Geometry.coord
    exact div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)
  have hd := sub_pos.mpr h₀
  refine ⟨(x-Geometry.coord a)/(Geometry.coord b-Geometry.coord a),
    ⟨div_nonneg (sub_nonneg.mpr hl) hd.le,?_⟩,?_⟩
  · rw [div_le_iff₀ hd,one_mul]
    linarith only [hr]
  rw [axis,div_mul_cancel₀ _ hd.ne',add_sub_cancel]

theorem Entry.transfer (r : Entry) (P : ℝ → ℝ → Prop)
    (h : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1, P (r.x u) (r.z v)) :
    Geometry.Holds P r.region := by
  intro x z hx hx' hz hz'
  obtain ⟨u,hu,rfl⟩ := axis_surjective r.dimensions.1 hx hx'
  obtain ⟨v,hv,rfl⟩ := axis_surjective r.dimensions.2.2.1 hz hz'
  exact h u hu v hv

end
end CQC.Cover.Boxes.Recorded
