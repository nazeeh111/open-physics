import PQSP.Peel
import PQSP.Threads

/-! From a polynomial nonnegative on the whole real line to bounded
complex factors. The final file supplies the fundamental theorem of algebra. -/
noncomputable section
namespace PQSP
open Finset Polynomial Complex

def HasRoots := ∀ f : ℂ[X], 0 < f.degree → ∃ z : ℂ, f.IsRoot z

theorem objects (roots : HasRoots) (d : ℕ) (P : ℝ[X]) (hd : P.natDegree = 2*d)
    (hp : ∀ x, 0 ≤ P.eval x) :
    ∃ b : ℝ, 0 ≤ b ∧ ∃ z : Fin d → ℂ, ∀ x : ℝ, P.eval x = (b*values z univ x)^2 := by
  induction d generalizing P with
  | zero =>
    obtain ⟨r,rfl⟩ := natDegree_eq_zero.mp (show P.natDegree = 0 by simpa using hd)
    have hr : 0 ≤ r := by simpa using hp 0
    refine ⟨Real.sqrt r,Real.sqrt_nonneg _,fun _ => 0,?_⟩
    intro x
    simp [values,Real.sq_sqrt hr]
  | succ d ih =>
    have hn : P ≠ 0 := by
      intro he
      rw [he, natDegree_zero] at hd
      omega
    have hdeg : 0 < (P.map ofRealHom).degree := by
      rw [degree_map,degree_eq_natDegree hn,hd]
      exact WithBot.coe_pos.mpr (show 0 < 2 * (d+1) by omega)
    obtain ⟨z,hz⟩ := roots _ hdeg
    obtain ⟨Q,hq⟩ := quad_divides hn hp hz
    have hQ : Q.natDegree = 2*d := by
      have ne := mul_ne_zero_iff.mp (hq ▸ hn : quad z * Q ≠ 0)
      rw [hq, natDegree_mul ne.1 ne.2, quad_degree] at hd
      omega
    obtain ⟨b,hb,w,hw⟩ := ih Q hQ (quotient_nonneg hp hq)
    let u : Fin (d+1) → ℂ := Fin.cons z w
    refine ⟨b,hb,u,?_⟩
    intro x
    rw [hq,eval_mul,quad_eval,hw]
    unfold values
    rw [Fin.prod_univ_succ]
    simp only [u,Fin.cons_zero,Fin.cons_succ]
    ring

/-- Whole-line positivity and interval boundedness are the only analytic
hypotheses. A different evaluation point is allowed on every thread. -/
theorem polynomial_cost (roots : HasRoots) (d k M : ℕ)
    (cap : d ≤ (k+1)*M) (P : ℝ[X]) (hd : P.natDegree = 2*d)
    (hp : ∀ x, 0 ≤ P.eval x) (h1 : ∀ x : ℝ, |x| ≤ 1 → P.eval x ≤ 1) :
    ∃ F : Fin (k+1) → ℂ[X], (∀ j, (F j).natDegree ≤ M) ∧
      (∀ x : ℝ, P.eval x = ∏ j, ‖(F j).eval (x:ℂ)‖^2) ∧
      ∀ x : Fin (k+1) → ℝ, (∀ j, |x j| ≤ 1) →
        ∏ j, ‖(F j).eval (x j:ℂ)‖ ≤ envelope (max 1 d)^k := by
  obtain ⟨b,hb,z,hz⟩ := objects roots d P hd hp
  have h : Fintype.card (Fin d) ≤ max 1 d := by simp
  obtain ⟨F,hF,he,hu⟩ := distribute (M := M) (by omega : 0 < max 1 d) k z h
    (by simpa using cap) b hb
  refine ⟨F,hF,?_,?_⟩
  · intro x
    rw [hz, ← he, prod_pow]
  · intro x hx
    obtain ⟨y,hy,hy'⟩ := hu x hx
    have h' := h1 y hy
    rw [hz] at h'
    have pos : 0 ≤ envelope (max 1 d) :=
      le_trans zero_le_one (envelope_large (by omega))
    exact hy'.trans (mul_le_of_le_one_right (pow_nonneg pos _) (by nlinarith))

end PQSP
