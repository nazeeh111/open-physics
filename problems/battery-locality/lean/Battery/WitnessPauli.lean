import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.ConjTranspose

/-!
# Pauli matrices in a qubit basis

Each matrix in the construction is a signed permutation. We use a dedicated
battery qubit for each vertex and a shared battery qubit for each unordered
pair of vertices. The auxiliary Hilbert space has one qubit per such pair.
-/

noncomputable section

namespace Battery.Witness

open Finset Matrix

section Signed

variable {β : Type} [DecidableEq β]

/-- The action on a vector `v` at row `x` is `w x * v (f x)`. -/
def signed (f : β → β) (w : β → ℂ) : Matrix β β ℂ :=
  Matrix.of fun x y => if y = f x then w x else 0

@[simp]
theorem signed_apply (f : β → β) (w : β → ℂ) (x y : β) :
    signed f w x y = if y = f x then w x else 0 := rfl

theorem signed_star (f : β → β) (w : β → ℂ)
    (hf : Function.Involutive f) (hw : ∀ x, w (f x) = w x)
    (hr : ∀ x, star (w x) = w x) : star (signed f w) = signed f w := by
  ext x y
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, signed_apply, signed_apply]
  by_cases h : y = f x
  · subst y
    simp [hf x, hw, hr]
  · have h' : x ≠ f y := by
      intro hx
      apply h
      rw [hx, hf y]
    simp [h, h']

variable [Fintype β]

theorem signed_mul (f : β → β) (w : β → ℂ) (A : Matrix β β ℂ) (x y : β) :
    (signed f w * A) x y = w x * A (f x) y := by
  rw [Matrix.mul_apply, sum_eq_single (f x)]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem signed_square (f : β → β) (w : β → ℂ)
    (hf : Function.Involutive f) (hw : ∀ x, w (f x) = w x)
    (hsq : ∀ x, w x * w x = 1) :
    signed f w * signed f w = 1 := by
  ext x y
  rw [signed_mul, signed_apply, hf x, hw, Matrix.one_apply]
  by_cases h : y = x
  · subst y
    simp [hsq]
  · simp [h, Ne.symm h]

end Signed

/-- Diagonal entry of `Z`. -/
def zBit (b : Bool) : ℂ := if b then -1 else 1

@[simp] theorem zBit_star (b : Bool) : star (zBit b) = zBit b := by
  cases b <;> simp [zBit]

@[simp] theorem zBit_sq (b : Bool) : zBit b * zBit b = 1 := by
  cases b <;> simp [zBit]

@[simp] theorem zBit_not (b : Bool) : zBit (!b) = -zBit b := by
  cases b <;> simp [zBit]

/-- Unnormalised `I` eigenvector of `ZX`, with entries `1` and `I`. -/
def phaseBit (b : Bool) : ℂ := if b then Complex.I else 1

theorem phaseBit_flip (b : Bool) :
    zBit b * phaseBit (!b) = Complex.I * phaseBit b := by
  cases b <;> simp [phaseBit, zBit, Complex.I_mul_I]

section Index

variable (ι : Type) [LinearOrder ι]

/-- Every unordered pair is indexed just once, with the smaller vertex first. -/
abbrev Edge := {p : ι × ι // p.1 < p.2}
abbrev Site := ι ⊕ Edge ι
abbrev Bits := Site ι → Bool
abbrev Aux := Edge ι → Bool
abbrev Basis := Bits ι × Aux ι
abbrev Op := Matrix (Basis ι) (Basis ι) ℂ

end Index

variable {ι : Type} [LinearOrder ι]

def edges (x : Bits ι) : Aux ι := fun p => x (.inr p)

/-- Toggle the pair register on edges from vertex `i` to higher vertices. -/
def toggle (i : ι) (x : Aux ι) : Aux ι :=
  fun p => if p.val.1 = i then !(x p) else x p

@[simp] theorem toggle_twice (i : ι) (x : Aux ι) : toggle i (toggle i x) = x := by
  funext p
  by_cases h : p.val.1 = i <;> simp [toggle, h]

theorem toggle_comm (i j : ι) (x : Aux ι) :
    toggle i (toggle j x) = toggle j (toggle i x) := by
  funext p
  unfold toggle
  split_ifs <;> simp

theorem toggle_eq_iff (i : ι) (x y : Aux ι) :
    toggle i x = toggle i y ↔ x = y := by
  exact (show Function.Involutive (toggle i) from toggle_twice i).injective.eq_iff

/-- The battery term flips just the outgoing edges. -/
def bFlip (i : ι) (x : Basis ι) : Basis ι :=
  (Sum.elim (fun j => x.1 (.inl j)) (toggle i (edges x.1)), x.2)

/-- The charging term flips the dedicated qubit and outgoing auxiliary edges. -/
def cFlip (i : ι) (x : Basis ι) : Basis ι :=
  (fun q => if q = .inl i then !(x.1 q) else x.1 q, toggle i x.2)

@[simp] theorem bFlip_private (i j : ι) (x : Basis ι) :
    (bFlip i x).1 (.inl j) = x.1 (.inl j) := rfl
@[simp] theorem bFlip_edges (i : ι) (x : Basis ι) :
    edges (bFlip i x).1 = toggle i (edges x.1) := rfl
@[simp] theorem bFlip_aux (i : ι) (x : Basis ι) :
    (bFlip i x).2 = x.2 := rfl
@[simp] theorem cFlip_aux (i : ι) (x : Basis ι) :
    (cFlip i x).2 = toggle i x.2 := rfl
@[simp] theorem cFlip_edges (i : ι) (x : Basis ι) :
    edges (cFlip i x).1 = edges x.1 := by
  funext p
  simp [edges, cFlip]

theorem bFlip_inv (i : ι) : Function.Involutive (bFlip i) := by
  intro x
  apply Prod.ext
  · funext q
    cases q with
    | inl j => rfl
    | inr p => exact congrFun (toggle_twice i (edges x.1)) p
  · rfl

theorem cFlip_inv (i : ι) : Function.Involutive (cFlip i) := by
  intro x
  apply Prod.ext
  · funext q
    by_cases h : q = .inl i <;> simp [cFlip, h]
  · exact toggle_twice i x.2

theorem cFlip_comm (i j : ι) (x : Basis ι) :
    cFlip i (cFlip j x) = cFlip j (cFlip i x) := by
  apply Prod.ext
  · funext q
    simp only [cFlip]
    split_ifs <;> simp
  · exact toggle_comm i j x.2

theorem bcFlip_comm (i j : ι) (x : Basis ι) :
    bFlip i (cFlip j x) = cFlip j (bFlip i x) := by
  apply Prod.ext
  · funext q
    cases q with
    | inl a => rfl
    | inr p =>
      change toggle i (edges (cFlip j x).1) p = _
      rw [cFlip_edges]
      simp [cFlip, bFlip]
  · rfl

end Battery.Witness
