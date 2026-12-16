import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Exact cancellation and information algebra in "Surface entropy and
periodic preparation of Wilson block marginals". Projection, locality
and limiting estimates are hypotheses, not conclusions of these lemmas.
-/

namespace SurfaceEntropy

variable {α : Type*} [Fintype α]

/-- Single-tile potentials cancel without any assumptions on the
volume dependence or values of those potentials. -/
theorem exchange (x y u dx dy : α → ℝ) (c X Y : ℝ) :
    (c + ∑ i, x i) + X - ((c + ∑ i, y i) + Y) +
      ∑ i, ((c + y i + u i + dy i) - (c + x i + u i + dx i)) =
    X - Y + ∑ i, (dy i - dx i) := by
  have h (i : α) :
      (c + y i + u i + dy i) - (c + x i + u i + dx i) =
      y i - x i + (dy i - dx i) := by ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- Summed expected tail cost and the base relative entropy. -/
theorem tail_area (I : α → ℝ) (surface perTile base joint : ℝ)
    (hbase : base ≤ surface)
    (hi : ∀ i, I i ≤ perTile) (hchain : joint = base + ∑ i, I i) :
    joint ≤ surface + (Fintype.card α : ℝ) * perTile := by
  rw [hchain]
  apply add_le_add hbase
  calc
    _ ≤ ∑ _i : α, perTile := Finset.sum_le_sum (fun i _ => hi i)
    _ = _ := by simp

section Entropy

variable {γ : Type*} [SemilatticeSup γ]

def info (h : γ → ℝ) (a b j : γ) :=
  h (a ⊔ j) + h (b ⊔ j) - h j - h (a ⊔ b ⊔ j)

/-- Passing from all coarse observations to finitely many of them.
The only inequality is nonnegativity of one conditional information. -/
theorem condition_less (h : γ → ℝ) (a b j k : γ)
    (hp : 0 ≤ info h a k (b ⊔ j)) :
    info h a b j ≤ info h a k j + info h a b (j ⊔ k) := by
  simp [info, sup_assoc, sup_comm, sup_left_comm] at hp ⊢
  linarith only [hp]

end Entropy

end SurfaceEntropy

#print axioms SurfaceEntropy.condition_less
#print axioms SurfaceEntropy.exchange
#print axioms SurfaceEntropy.tail_area
