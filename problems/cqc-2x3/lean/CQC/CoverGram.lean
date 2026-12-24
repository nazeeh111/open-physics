import CQC.RotationGram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
The finite-dimensional comparison rule. The two families g and s
are Gram coordinates for Γ and for the remainder ⟨⋅²⟩ − Γ.
The existence of these coordinates for the quantum forms and the
particular positive matrices are inputs, as detailed in the paper.
-/
noncomputable section
namespace CQC.Cover
open Finset
open CQC.Rotation (quadratic)
variable {ι α β γ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]

def row (m v : ι → ℝ) : ℝ := ∑ i, m i * v i

def loss (m : γ → ι → ℝ) (h : γ → ℝ) (v : ι → ℝ) : ℝ :=
  ∑ j, (row (m j) v)^2 / h j

def border (m : γ → ι → ℝ) (h : γ → ℝ) (v : ι → ℝ) (b : γ → ℝ) : ℝ :=
  ∑ j, (2 * b j * row (m j) v + h j * (b j)^2)

theorem border_at_minimum (m : γ → ι → ℝ) (h : γ → ℝ)
    (hh : ∀ j, 0 < h j) (v : ι → ℝ) :
    border m h v (fun j => -row (m j) v / h j) = -loss m h v := by
  unfold border loss
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  have h0 := (hh j).ne'
  field_simp
  ring

theorem border_remainder (m : γ → ι → ℝ) (h : γ → ℝ)
    (hh : ∀ j, 0 < h j) (v : ι → ℝ) (b : γ → ℝ) :
    border m h v b + loss m h v =
        ∑ j, (h j * b j + row (m j) v)^2 / h j := by
  unfold border loss
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have h0 := (hh j).ne'
  field_simp
  ring

theorem border_iff (m : γ → ι → ℝ) (h : γ → ℝ) (hh : ∀ j, 0 < h j)
    (v : ι → ℝ) (a : ℝ) :
    (∀ b, 0 ≤ a + border m h v b) ↔ loss m h v ≤ a := by
  constructor
  · intro H
    have t := H (fun j => -row (m j) v / h j)
    rw [border_at_minimum m h hh] at t
    linarith
  · intro H b
    have hn : 0 ≤ ∑ j, (h j * b j + row (m j) v)^2 / h j :=
      sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hh j).le
    rw [← border_remainder m h hh v b] at hn
    linarith

theorem scalar_border (a u h : ℝ) (hh : 0 < h)
    (hb : ∀ t : ℝ, 0 ≤ a + 2*t*u + h*t^2) :
    u^2/h ≤ a := by
  have h0 := hh.ne'
  have he : a + 2*(-u/h)*u + h*(-u/h)^2 = a - u^2/h := by
    field_simp
    ring
  have hv := hb (-u/h)
  rw [he] at hv
  linarith

/-- The extra row K is subtracted in both Gram families. The other
rows are paid for only in the Γ family. -/
theorem comparison
    (E F N D : ι → ι → ℝ) (g : α → ι → ℝ) (s : β → ι → ℝ)
    (m : γ → ι → ℝ) (h : γ → ℝ) (K : ι → ℝ) (lam θ : ℝ)
    (hh : ∀ j, 0 < h j) (hl : 0 < lam)
    (certificate :
      0 ≤ (∑ a, (quadratic N (g a) - quadratic D (g a))) +
          (∑ b, quadratic N (s b)) + θ)
    (small : ∀ (v : ι → ℝ) (t : ℝ),
       0 ≤ quadratic E v - quadratic N v + 2*t*row K v + lam*t^2)
    (large : ∀ (v : ι → ℝ) (t : ℝ) (y : γ → ℝ),
       0 ≤ quadratic E v - quadratic N v + quadratic F v + quadratic D v +
         border m h v y + 2*t*row K v + lam*t^2) :
    0 ≤ (∑ a, (quadratic E (g a) + quadratic F (g a) -
             (row K (g a))^2 / lam - loss m h (g a))) +
         (∑ b, (quadratic E (s b) - (row K (s b))^2 / lam)) + θ := by
  apply le_trans certificate
  refine add_le_add ?_ (le_refl θ)
  apply add_le_add
  · apply sum_le_sum
    intro a _
    have hb := scalar_border
      (quadratic E (g a) - quadratic N (g a) + quadratic F (g a) +
       quadratic D (g a) + border m h (g a)
         (fun j => -row (m j) (g a) / h j)) (row K (g a)) lam hl
      (fun t => large (g a) t (fun j => -row (m j) (g a) / h j))
    rw [border_at_minimum m h hh] at hb
    linarith
  · apply sum_le_sum
    intro b _
    have hb := scalar_border (quadratic E (s b) - quadratic N (s b))
      (row K (s b)) lam hl (small (s b))
    linarith

/-- The numerical constants in the Jordan estimate, coordinatewise
in the real Hilbert space of skew-Hermitian matrices. -/
theorem jordan_squares (u v w : ℝ) :
    v^2/2 - w^2 - u^2/2 - (u+v)^2/12 ≤ 3/4*(v-w)^2 := by
  linarith [sq_nonneg (7*u+v), sq_nonneg (7*w-3*v)]

theorem jordan_sum (u v w : ι → ℝ) :
    (∑ i, (v i)^2)/2 - (∑ i, (w i)^2) - (∑ i, (u i)^2)/2 -
      (∑ i, (u i+v i)^2)/12 ≤ 3/4*(∑ i, (v i-w i)^2) := by
  simp only [div_eq_mul_inv, sum_mul, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  simpa only [div_eq_mul_inv] using jordan_squares (u i) (v i) (w i)

/-- A two-dimensional matrix of moments and the inverse used in the
Schur complement. -/
theorem moment_inverse (s : ℝ) (hs : s^2 = 1) :
    (1/3:ℝ)*(45/11) + (s*4/45)*(-s*45/11) = 1 ∧
    (1/3:ℝ)*(-s*45/11) + (s*4/45)*(675/44) = 0 ∧
    (s*4/45)*(45/11) + (4/45)*(-s*45/11) = 0 ∧
    (s*4/45)*(-s*45/11) + (4/45)*(675/44:ℝ) = 1 := by
  constructor
  · linarith
  constructor
  · ring
  constructor
  · ring
  · linarith

theorem moment_positive (s a b : ℝ) (hs : s^2 = 1) :
    a^2/3 + 2*s*4/45*a*b + 4/45*b^2 =
      11/45*a^2 + 4/45*(b+s*a)^2 := by
  have h := congrArg (fun t => t * a^2) hs
  dsimp only at h
  linarith

theorem moment_sign (s a b : ℝ) (hs : s^2 = 1) :
    0 ≤ a^2/3 + 2*s*4/45*a*b + 4/45*b^2 := by
  rw [moment_positive s a b hs]
  positivity

end CQC.Cover
