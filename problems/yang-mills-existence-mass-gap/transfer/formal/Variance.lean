import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A comparison for conditional variances. The projections may live on
infinite-dimensional real Hilbert spaces. Apply separately to the real
and imaginary parts of complex observables. -/

noncomputable section
open scoped InnerProductSpace
namespace YangMills.Variance
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An orthogonal projection. The identities are the tower law and symmetry. -/
structure Obs (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  act : E →ₗ[ℝ] E
  fixes (x : E) : act (act x) = act x
  symm (x y : E) : ⟪act x, y⟫_ℝ = ⟪x, act y⟫_ℝ

namespace Obs
variable (P Q : Obs E)
def err (x : E) := ‖x - P.act x‖ ^ 2
def below : Prop := ∀ x, Q.act (P.act x) = P.act x

theorem orth {y : E} (hy : P.act y = y) (x : E) : ⟪y, x - P.act x⟫_ℝ = 0 := by
  rw [inner_sub_right, ← P.symm, hy, sub_self]

theorem best {y : E} (hy : P.act y = y) (x : E) : P.err x ≤ ‖x - y‖ ^ 2 := by
  have h : P.act (P.act x - y) = P.act x - y := by rw [map_sub, P.fixes, hy]
  have eq : x - y = (P.act x - y) + (x - P.act x) := by abel
  rw [eq, norm_add_sq_real, P.orth h]
  unfold err
  linarith [sq_nonneg ‖P.act x - y‖]

theorem mono (h : P.below Q) (x : E) : Q.err x ≤ P.err x :=
  Q.best (h x) x

theorem pyth (x : E) : P.err x + ‖P.act x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := norm_add_sq_real (P.act x) (x - P.act x)
  rw [P.orth (P.fixes x), add_sub_cancel] at h
  unfold err
  linarith

theorem upper (C W : Obs E) (hWP : W.below P) (hWC : W.below C) (x : E) :
    C.err x ≤ W.err (P.act x) + P.err x := by
  apply (C.best (hWC (P.act x)) x).trans
  have h : P.act (P.act x - W.act (P.act x)) = P.act x - W.act (P.act x) := by
    rw [map_sub, P.fixes, hWP]
  rw [show x - W.act (P.act x) =
      (P.act x - W.act (P.act x)) + (x - P.act x) by abel,
      norm_add_sq_real, P.orth h]
  unfold err
  linarith

end Obs

/-- One block. A conditions on exterior labels, B on the finer links outside
the enlarged block, R on both, and U also knows all retained labels. -/
structure Block (P : Obs E) (ε : ℝ) where
  A : Obs E
  B : Obs E
  R : Obs E
  U : Obs E
  AP : A.below P
  AR : A.below R
  BR : B.below R
  RU : R.below U
  leak (y : E) (py : P.act y = y) (ay : A.act y = 0) : ‖R.act y‖ ≤ ε * ‖y‖

private theorem complete_square {u v ε t k : ℝ} (ht : 0 < t)
    (hb : ε^2 ≤ (1 - ε^2 - k) * t) :
    k * u^2 - t * v^2 ≤ u^2 - (ε * u)^2 - 2 * (ε * u * v) := by
  apply le_of_mul_le_mul_left _ ht
  nlinarith only [sq_nonneg (t * v - ε * u), mul_le_mul_of_nonneg_right hb (sq_nonneg u)]

theorem block_bound {P : Obs E} {ε t k : ℝ} (S : Block P ε) (ht : 0 < t)
    (hb : ε^2 ≤ (1 - ε^2 - k) * t) (x : E) :
    k * S.A.err (P.act x) + S.U.err (x - P.act x) - t * P.err x ≤ S.B.err x := by
  let y := P.act x - S.A.act (P.act x)
  let v := x - P.act x
  have py : P.act y = y := by
    dsimp [y]
    rw [map_sub, P.fixes, S.AP]
  have ay : S.A.act y = 0 := by
    dsimp [y]
    rw [map_sub, S.A.fixes, sub_self]
  have ort : ⟪y, v⟫_ℝ = 0 := P.orth py x
  have hp : ‖S.R.act y‖ ≤ ε * ‖y‖ := S.leak y py ay
  have hi : ⟪S.R.act y, v⟫_ℝ ≤ ε * ‖y‖ * ‖v‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hp (norm_nonneg _)))
  have hw : ⟪y - S.R.act y, v - S.R.act v⟫_ℝ = -⟪S.R.act y, v⟫_ℝ := by
    rw [inner_sub_left, S.R.orth (S.R.fixes y), inner_sub_right, ort, ← S.R.symm]
    ring
  have hx : x - S.R.act x = (y - S.R.act y) + (v - S.R.act v) := by
    dsimp [y, v]
    rw [map_sub, map_sub, S.AR]
    abel
  have hr := S.R.pyth y
  have hu := S.R.mono S.U S.RU v
  have hs := pow_le_pow_left₀ (norm_nonneg _) hp 2
  have hc := complete_square (u := ‖y‖) (v := ‖v‖) ht hb
  apply le_trans _ (S.B.mono S.R S.BR x)
  change k * ‖y‖ ^ 2 + S.U.err v - t * ‖v‖ ^ 2 ≤ ‖x - S.R.act x‖ ^ 2
  rw [hx, norm_add_sq_real, hw]
  unfold Obs.err at *
  linarith only [hi,hr,hu,hs,hc]

/-- Two-scale comparison. The fine law does not have to be a product.
The two variance assumptions concern only retained variables and the
orthogonal complement within fully labelled cells, respectively. -/
theorem comparison {J : Type*} [Fintype J] {P : Obs E} {ε t k lam δ lam₀ : ℝ}
    (C W : Obs E) (S : J → Block P ε)
    (hWP : W.below P) (hWC : W.below C)
    (coarse : ∀ y, P.act y = y → lam₀ * W.err y ≤ ∑ j, (S j).A.err y)
    (within : ∀ v, P.act v = 0 → δ * ‖v‖ ^ 2 ≤ ∑ j, (S j).U.err v)
    (ht : 0 < t) (hk : 0 ≤ k) (hl : 0 ≤ lam) (hb : ε^2 ≤ (1 - ε^2 - k) * t)
    (hlift : lam ≤ k * lam₀) (hloss : lam + Fintype.card J * t ≤ δ) (x : E) :
    lam * C.err x ≤ ∑ j, (S j).B.err x := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => block_bound (S j) ht hb x)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h
  have hp := mul_le_mul_of_nonneg_left (coarse (P.act x) (P.fixes x)) hk
  have hu := within (x-P.act x) (by rw [map_sub, P.fixes, sub_self])
  have hh := mul_le_mul_of_nonneg_left (P.upper C W hWP hWC x) hl
  have h1 := mul_le_mul_of_nonneg_right hlift (show 0 ≤ W.err (P.act x) from sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right hloss (show 0 ≤ P.err x from sq_nonneg _)
  change δ * P.err x ≤ _ at hu
  linarith only [h,hp,hu,hh,h1,h2]

/-- Charge an exceptional boundary to a separate commuting update rather
than multiplying an unconditional probability by a possibly huge maximum. -/
theorem rare_event {p : ℝ} (Q B : Obs E)
    (small : ∀ v, B.act v = v → ‖Q.act v‖ ^ 2 ≤ p * ‖v‖ ^ 2)
    (hp : 0 ≤ p) (x : E) :
    ‖Q.act x‖ ^ 2 ≤ 2 * p * ‖x‖ ^ 2 + 2 * B.err x := by
  have w := small (B.act x) (B.fixes x)
  have hpy := B.pyth x
  have bd : ‖B.act x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith only [hpy, show 0 ≤ B.err x from sq_nonneg _]
  have u := Q.pyth (x - B.act x)
  have v : ‖Q.act (x - B.act x)‖ ^ 2 ≤ B.err x := by
    unfold Obs.err at *
    linarith only [u, sq_nonneg ‖x - B.act x - Q.act (x - B.act x)‖]
  have e : Q.act x = Q.act (B.act x) + Q.act (x - B.act x) := by
    rw [map_sub]
    abel
  have d := norm_sub_sq_real (Q.act (B.act x)) (Q.act (x - B.act x))
  rw [e, norm_add_sq_real]
  linarith only [w,v,d, sq_nonneg ‖Q.act (B.act x) - Q.act (x - B.act x)‖,
    mul_le_mul_of_nonneg_left bd hp]

/-- The final absorption step in the weighted patch argument. -/
theorem patch_absorb {c r e b d ρ δ lam κ p a : ℝ}
    (upper : c + r ≤ ρ*d + δ*e) (lower : lam*(κ*e-b) ≤ c)
    (bad : b ≤ p*e+a*r) (pay : lam*a ≤ 1) (hr : 0 ≤ r) (hl : 0 ≤ lam) :
    (lam*(κ-p)-δ)*e ≤ ρ*d := by
  linarith only [upper,lower,mul_le_mul_of_nonneg_left bad hl,
    mul_le_mul_of_nonneg_right pay hr]

end YangMills.Variance
