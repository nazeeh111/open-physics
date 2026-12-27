import PQSP
import Tradeoffs.Relative
import PQSP.UniformLower

/-!
Specializations of the companion project's exact factorization theorems.
The lower power is b(k-b)/k with b = floor(k/2). The form below avoids
division of exponents and avoids choosing maximizers.
-/
noncomputable section
open Polynomial Finset
namespace Tradeoffs

theorem balanced_supported (k q : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q) :
    ∃ P : ℝ[X], P.natDegree = 2*(k*q) ∧ (∀ x, 0 ≤ P.eval x) ∧
      (∀ x, |x| ≤ 1 → P.eval x ≤ 1) ∧ P.eval (-1) = 1 ∧ IntervalSplit P ∧
      ∀ F : Fin k → ℂ[X], (∀ i, (F i).natDegree ≤ q) →
        (∀ x : ℝ, P.eval x = ∏ i, ‖(F i).eval (x:ℂ)‖^2) →
        ∃ x : Fin k → ℝ, (∀ i, |x i| = 1) ∧
        (2*(q:ℝ))^(k/2*(k-k/2)) ≤ (∏ i, ‖(F i).eval (x i:ℂ)‖)^k := by
  let b := k/2
  let D := k*q
  let r := D-b
  have hkD : k ≤ D := Nat.le_mul_of_pos_right _ hq
  have hb : 2*b ≤ k := by unfold b; omega
  have hr : 0 < r := by unfold r; omega
  have he : r+b = D := by unfold r; omega
  obtain ⟨w, hw, hp⟩ := PQSP.parameter r b hr
  have ha : |PQSP.basepoint w| ≤ 1 := by
    unfold PQSP.basepoint
    rw [abs_div, abs_of_pos (by linarith : 0 < 1+w),
        div_le_iff₀ (by linarith : 0 < 1+w)]
    exact abs_le.mpr (by constructor <;> linarith)
  have hbase : IntervalSplit (PQSP.base w) :=
    (interval_linear _ ha).scalar (by linarith : -(1+w)/2 ≠ 0)
  have hedge : IntervalSplit PQSP.edge :=
    (interval_linear 1 (by norm_num)).scalar (by norm_num : -(1:ℝ)/2 ≠ 0)
  refine ⟨PQSP.family r b w, by rw [PQSP.family_degree hw, he],
    PQSP.family_nonneg hw _ _, PQSP.family_bound hw hp.le, PQSP.family_normalized hw _ _,
    ((hbase.pow r).mul (hedge.pow b)).pow 2, ?_⟩
  intro F hc hF
  obtain ⟨x,hx,h⟩ := PQSP.defect_lower hw F hc hF
  rw [he] at h
  refine ⟨x,hx,?_⟩
  have h1 : 1 ≤ 2*(q:ℝ) := by exact_mod_cast (show 1 ≤ 2*q by omega)
  have h2 : (b:ℝ)*(2*(q:ℝ)) ≤ D := by
    have h0 := Nat.mul_le_mul_right q hb
    rw [Nat.mul_comm 2 b, Nat.mul_assoc] at h0
    exact_mod_cast h0
  have h3 : (D.choose b:ℝ) = w^r := by
    rw [hp, he, ← Nat.choose_symm (show b ≤ D by omega)]
  have h4 : D*(k-b) = (D-q*b)*k := by
    unfold D
    rw [Nat.mul_comm q b, ← Nat.sub_mul]
    ac_rfl
  have hw' : 0 ≤ w := by linarith
  change (2*(q:ℝ))^(b*(k-b)) ≤ _
  calc
    _ = ((2*(q:ℝ))^b)^(k-b) := pow_mul _ _ _
    _ ≤ ((D.choose b:ℝ))^(k-b) := pow_le_pow_left₀ (by positivity) (PQSP.power_choose b D h1 h2) _
    _ = w^(r*(k-b)) := by rw [h3,pow_mul]
    _ ≤ w^(D*(k-b)) := pow_le_pow_right₀ hw (Nat.mul_le_mul_right _ (by omega))
    _ = (w^(D-q*b))^k := by rw [h4,pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h _

theorem balanced_lower (k q : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q) :
    ∃ P : ℝ[X], P.natDegree = 2*(k*q) ∧ (∀ x, 0 ≤ P.eval x) ∧
      (∀ x, |x| ≤ 1 → P.eval x ≤ 1) ∧ P.eval (-1) = 1 ∧
      ∀ F : Fin k → ℂ[X], (∀ i, (F i).natDegree ≤ q) →
        (∀ x : ℝ, P.eval x = ∏ i, ‖(F i).eval (x:ℂ)‖^2) →
        ∃ x : Fin k → ℝ, (∀ i, |x i| = 1) ∧
        (2*(q:ℝ))^(k/2*(k-k/2)) ≤ (∏ i, ‖(F i).eval (x i:ℂ)‖)^k := by
  obtain ⟨p,hd,hn,h1,hp,_,h⟩ := balanced_supported k q hk hq
  exact ⟨p,hd,hn,h1,hp,h⟩

/-- Even arbitrary complex amplitudes with pointwise relative error
must pay the exact witness power at saturation up to scalar rescaling. -/
theorem balanced_relative (k q : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q) :
    ∃ P : ℝ[X], P.natDegree = 2*(k*q) ∧ (∀ x, 0 ≤ P.eval x) ∧
      (∀ x, |x| ≤ 1 → P.eval x ≤ 1) ∧ P.eval (-1) = 1 ∧
      ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ F : Fin k → ℂ[X], (∀ i, (F i).natDegree ≤ q) →
        (∀ x : ℝ, |x| ≤ 1 →
          |(∏ i, ‖(F i).eval (x:ℂ)‖^2) - P.eval x| ≤ ε * P.eval x) →
        ∃ x : Fin k → ℝ, (∀ i, |x i| = 1) ∧
        Real.sqrt (1-ε)^k * (2*(q:ℝ))^(k/2*(k-k/2)) ≤
          (∏ i, ‖(F i).eval (x i:ℂ)‖)^k := by
  obtain ⟨P,hd,hn,h1,hp,split,lower⟩ := balanced_supported k q hk hq
  refine ⟨P,hd,hn,h1,hp,?_⟩
  intro ε _ he F deg h
  refine relative_transfer (by omega) split hd (by positivity) lower F deg he ?_
  intro x hx
  rw [abs_of_nonneg (hn x)]
  exact h x hx

theorem balanced_upper (k q : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q)
    (P : ℝ[X]) (hdeg : P.natDegree = 2*(k*q))
    (hp : ∀ x, 0 ≤ P.eval x) (h1 : ∀ x : ℝ, |x| ≤ 1 → P.eval x ≤ 1) :
    ∃ F : Fin k → ℂ[X], (∀ j, (F j).natDegree ≤ q) ∧
      (∀ x : ℝ, P.eval x = ∏ j, ‖(F j).eval (x:ℂ)‖^2) ∧
      ∀ x : Fin k → ℝ, (∀ j, |x j| ≤ 1) →
        ∏ j, ‖(F j).eval (x j:ℂ)‖ ≤
          (Real.exp 2 * (40*(q:ℝ))^122472)^(k-1) := by
  have h : k ≤ k*q := Nat.le_mul_of_pos_right _ hq
  have he : (k*q+k-1)/k = q := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm q k]; omega
    · rw [Nat.add_mul, Nat.mul_comm q k, one_mul]; omega
  have hu := PQSP.uniform_upper (k*q) k (by omega) (by omega) P hdeg hp h1
  rw [he, min_eq_left h] at hu
  exact hu
end Tradeoffs

#print axioms Tradeoffs.balanced_supported
#print axioms Tradeoffs.balanced_relative
#print axioms Tradeoffs.balanced_lower
#print axioms Tradeoffs.balanced_upper

namespace Tradeoffs

private lemma exponent_bound (k : ℕ) (hk : 2 ≤ k) :
    2*k*k ≤ k/2 * (k-k/2) * 9 := by
  let b := k/2
  have hb : 1 ≤ b := by unfold b; omega
  have div : k = 2*b ∨ k = 2*b+1 := by unfold b; omega
  change _ ≤ b * (k-b) * 9
  rcases div with h | h
  · rw [h, show 2*b-b = b by omega]
    nlinarith
  · rw [h, show 2*b+1-b = b+1 by omega]
    nlinarith

/-- Uniform lower bound with no fractional exponents. -/
theorem uniform_obstruction (k q : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q) :
    ∃ P : ℝ[X], P.natDegree = 2*(k*q) ∧ (∀ x, 0 ≤ P.eval x) ∧
      (∀ x, |x| ≤ 1 → P.eval x ≤ 1) ∧ P.eval (-1) = 1 ∧
      ∀ F : Fin k → ℂ[X], (∀ i, (F i).natDegree ≤ q) →
        (∀ x : ℝ, P.eval x = ∏ i, ‖(F i).eval (x:ℂ)‖^2) →
        ∃ x : Fin k → ℝ, (∀ i, |x i| = 1) ∧
        (2*(q:ℝ))^(2*k) ≤ (∏ i, ‖(F i).eval (x i:ℂ)‖)^9 := by
  obtain ⟨P,hd,hp,h1,hn,h⟩ := balanced_lower k q hk hq
  refine ⟨P,hd,hp,h1,hn,?_⟩
  intro F hc hF
  obtain ⟨x,hx,hcost⟩ := h F hc hF
  refine ⟨x,hx,?_⟩
  have hq' : 1 ≤ 2*(q:ℝ) := by exact_mod_cast (show 1 ≤ 2*q by omega)
  let y := ∏ i, ‖(F i).eval (x i:ℂ)‖
  have hy : 0 ≤ y := by unfold y; positivity
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : k ≠ 0)).mp
  calc
    _ = (2*(q:ℝ))^(2*k*k) := (pow_mul _ _ _).symm
    _ ≤ (2*(q:ℝ))^(k/2*(k-k/2)*9) := pow_le_pow_right₀ hq' (exponent_bound k hk)
    _ = ((2*(q:ℝ))^(k/2*(k-k/2)))^9 := pow_mul _ _ _
    _ ≤ (y^k)^9 := pow_le_pow_left₀ (by positivity) hcost _
    _ = (y^9)^k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k]

private lemma absorb (q : ℕ) (hq : 1 ≤ q) :
    Real.exp 2 * (40*(q:ℝ))^122472 ≤ (2*(q:ℝ))^734836 := by
  have hp : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have he : Real.exp 1 ≤ 3 := by
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x:=1) (by norm_num))).2
    linarith
  have ha : Real.exp 2 ≤ (2*(q:ℝ))^4 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    have h : Real.exp 1 * Real.exp 1 ≤ 3*3 := mul_self_le_mul_self (Real.exp_pos _).le he
    calc
      _ ≤ 3*3 := h
      _ ≤ ((1+1:ℝ)*1)^4 := by norm_num
      _ ≤ _ := by gcongr
  have hb : 40*(q:ℝ) ≤ (2*(q:ℝ))^6 := by
    rw [mul_pow]
    have h : (q:ℝ) ≤ (q:ℝ)^6 := by simpa only [pow_one] using
      (pow_le_pow_right₀ hp (by decide : 1 ≤ (6:ℕ)))
    linarith
  calc
    _ ≤ (2*(q:ℝ))^4 * ((2*(q:ℝ))^6)^122472 :=
      mul_le_mul ha (pow_le_pow_left₀ (by positivity) hb _) (by positivity) (by positivity)
    _ = (2*(q:ℝ))^(4+6*122472) := by rw [pow_add, pow_mul]
    _ = _ := rfl

/-- Uniform upper bound in the same base as the obstruction. -/
theorem uniform_construction (k q : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q)
    (P : ℝ[X]) (hdeg : P.natDegree = 2*(k*q))
    (hp : ∀ x, 0 ≤ P.eval x) (h1 : ∀ x : ℝ, |x| ≤ 1 → P.eval x ≤ 1) :
    ∃ F : Fin k → ℂ[X], (∀ j, (F j).natDegree ≤ q) ∧
      (∀ x : ℝ, P.eval x = ∏ j, ‖(F j).eval (x:ℂ)‖^2) ∧
      ∀ x : Fin k → ℝ, (∀ j, |x j| ≤ 1) →
        ∏ j, ‖(F j).eval (x j:ℂ)‖ ≤ (2*(q:ℝ))^(734836*k) := by
  obtain ⟨F,hd,hF,h⟩ := balanced_upper k q hk hq P hdeg hp h1
  refine ⟨F,hd,hF,?_⟩
  intro x hx
  have hq' : 1 ≤ 2*(q:ℝ) := by exact_mod_cast (show 1 ≤ 2*q by omega)
  calc
    _ ≤ _ := h x hx
    _ ≤ ((2*(q:ℝ))^734836)^(k-1) := pow_le_pow_left₀ (by positivity) (absorb q hq) _
    _ = (2*(q:ℝ))^(734836*(k-1)) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hq' (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

end Tradeoffs
#print axioms Tradeoffs.uniform_obstruction
#print axioms Tradeoffs.uniform_construction
