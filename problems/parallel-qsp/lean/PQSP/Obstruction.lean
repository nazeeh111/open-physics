import PQSP.Multiplicity
import PQSP.Family

/-! A lower bound applying to every complex factorization. -/
noncomputable section
namespace PQSP
open Polynomial Finset

variable {ι : Type*} [Fintype ι]

lemma pure_mass {M : ℕ} (d m : ι → ℕ) (hm : ∀ i, m i ≤ d i) (hd : ∀ i, d i ≤ M) :
    (∑ i, d i) ≤ (∑ i, if m i = d i then d i else 0)
      + M * ((∑ i, d i) - ∑ i, m i) := by
  rw [← sum_tsub_distrib univ (fun i _ => hm i),mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h : m i = d i
  · simp [h]
  · rw [if_neg h,zero_add]
    exact (hd i).trans (Nat.le_mul_of_pos_right _ (by have := hm i; omega))

/-- The two-root construction forces a large value at some endpoint of
each factor. The points need not coincide across factors. -/
theorem defect_lower {r b M : ℕ} {w : ℝ} (hw : 1 ≤ w) (F : ι → ℂ[X])
    (hcap : ∀ i, (F i).natDegree ≤ M)
    (hF : ∀ x : ℝ, (family r b w).eval x = ∏ i, ‖(F i).eval (x:ℂ)‖^2) :
    ∃ x : ι → ℝ, (∀ i, |x i| = 1) ∧ w^(r+b-M*b) ≤ ∏ i, ‖(F i).eval (x i:ℂ)‖ := by
  have hP : family r b w ≠ 0 := by
    intro hp
    have h := family_normalized hw r b
    rw [hp, eval_zero] at h
    exact zero_ne_one h
  obtain ⟨hn,hd,hm⟩ := allocation F _ (basepoint w) hP hF
  let d (i : ι) := (F i).natDegree
  let m (i : ι) := rootMultiplicity (basepoint w:ℂ) (F i)
  let u (i : ι) := if m i = d i then d i else 0
  let x (i : ι) : ℝ := if m i = d i then 1 else -1
  have hsum : r+b = ∑ i, d i := by
    unfold d
    rw [family_degree hw] at hd
    omega
  have hmu : r ≤ ∑ i, m i := by
    have h := family_order hw r b
    rw [hm] at h
    unfold m
    omega
  have hl : r+b - M*b ≤ ∑ i, u i := by
    have ha := pure_mass d m (fun i => order_degree (hn i) _) hcap
    rw [← hsum] at ha
    have hb := Nat.mul_le_mul_left M (by omega : r+b - ∑ i, m i ≤ b)
    unfold u
    omega
  have hval (i : ι) : ‖(F i).eval (x i:ℂ)‖ = w^(u i)*‖(F i).eval (-1)‖ := by
    by_cases hi : m i = d i
    · simpa only [x,u,if_pos hi,Complex.ofReal_one] using
        saturated (hn i) _ w hw (base_relation hw) hi
    · simp [x,u,hi]
  have hp : ∏ i, ‖(F i).eval (-1)‖ = 1 := by
    have h := hF (-1)
    rw [family_normalized hw,Complex.ofReal_neg,Complex.ofReal_one,prod_pow] at h
    have nn : 0 ≤ ∏ i, ‖(F i).eval (-1)‖ := by positivity
    nlinarith
  refine ⟨x,fun i => by unfold x; split <;> simp,?_⟩
  simp_rw [hval]
  rw [prod_mul_distrib,hp,mul_one,prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ hw hl

theorem two_thread_lower (r : ℕ) (hr : 0 < r) :
    ∃ P : ℝ[X], P.natDegree = 2*(r+1) ∧ (∀ x, 0 ≤ P.eval x) ∧
      (∀ x, |x| ≤ 1 → P.eval x ≤ 1) ∧ P.eval (-1) = 1 ∧
      ∀ F : Fin 2 → ℂ[X], (∀ i, (F i).natDegree ≤ (r+2)/2) →
        (∀ x : ℝ, P.eval x = ∏ i, ‖(F i).eval (x:ℂ)‖^2) →
        ∃ x : Fin 2 → ℝ, (∀ i, |x i| = 1) ∧
          (r:ℝ)+1 ≤ (∏ i, ‖(F i).eval (x i:ℂ)‖)^2 := by
  obtain ⟨w,hw,hpow⟩ := parameter r 1 hr
  refine ⟨family r 1 w, family_degree hw _ _, family_nonneg hw _ _,
    family_bound hw hpow.le, family_normalized hw _ _,?_⟩
  intro F hc hF
  obtain ⟨x,hx,h⟩ := defect_lower hw F hc hF
  refine ⟨x,hx,?_⟩
  have he : (r:ℝ)+1 = w^r := by
    rw [hpow, ← Nat.choose_symm (Nat.le_add_right r 1), show r+1-r = 1 by omega,
      Nat.choose_one_right,Nat.cast_add,Nat.cast_one]
  rw [he]
  have hn : 0 ≤ w := by linarith
  calc
    _ ≤ w^((r+1 - (r+2)/2*1)*2) := pow_le_pow_right₀ hw (by omega)
    _ = (w^(r+1 - (r+2)/2*1))^2 := pow_mul _ _ _
    _ ≤ _ := by gcongr

end PQSP
