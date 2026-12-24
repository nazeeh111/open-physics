import PQSP.Obstruction

/-! A uniform lower bound for all thread counts, stated without logarithms. -/
noncomputable section
namespace PQSP
open Polynomial Finset

lemma power_choose (b n : ℕ) {x : ℝ} (hx : 1 ≤ x) (h : b*x ≤ (n:ℝ)) :
    x^b ≤ (n.choose b:ℝ) := by
  have hx' : 0 ≤ x := by linarith
  induction b generalizing n with
  | zero => simp
  | succ b ih =>
    cases n with
    | zero => push_cast at h; nlinarith
    | succ n =>
      push_cast at h
      have hl := ih n (by linarith)
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < b+1 by positivity)
      calc
        _ = ((b:ℝ)+1)*x*x^b := by rw [pow_succ]; ring
        _ ≤ ((n:ℝ)+1)*(n.choose b:ℝ) :=
          mul_le_mul h hl (by positivity) (by positivity)
        _ = _ := by exact_mod_cast Nat.succ_mul_choose_eq n b

def capacity (D k : ℕ) := (D+k-1)/k
def effective (D k : ℕ) := min k D

lemma cap_covers {D k : ℕ} (hk : 0 < k) : D ≤ k*capacity D k := by
  have h := Nat.mod_add_div (D+k-1) k
  have h1 := Nat.mod_lt (D+k-1) hk
  unfold capacity
  omega

lemma cap_ceiling {D k : ℕ} (hd : 0 < D) :
    effective D k * capacity D k ≤ D+effective D k-1 := by
  by_cases he : k ≤ D
  · rw [effective,min_eq_left he,capacity]
    exact Nat.mul_div_le _ _
  · have h : capacity D k = 1 :=
      (Nat.div_eq_of_lt_le (by omega : 1*k ≤ D+k-1)
        (by omega : D+k-1 < (1+1)*k))
    rw [effective,min_eq_right (by omega),h,mul_one]
    omega

lemma defects {n K M : ℕ} (hk : 2 ≤ K) (hd : K ≤ n)
    (hc : K*M ≤ n+K-1) : n ≤ 4*(n-M*((K+7)/8)) := by
  by_cases h : 4 ≤ K
  · have he : 4*((K+7)/8) ≤ K := by omega
    have ha := Nat.mul_le_mul_right M he
    rw [mul_assoc, Nat.mul_comm ((K+7)/8) M] at ha
    omega
  · have he := (Nat.mul_le_mul_right M hk).trans hc
    have e : (K+7)/8 = 1 := by omega
    rw [e,mul_one]
    have aux : 2*M ≤ n+1 := by
      rcases (show K = 2 ∨ K = 3 by omega) with rfl|rfl <;> omega
    omega

theorem uniform_lower (D k : ℕ) (hd : 2 ≤ D) (hk : 2 ≤ k) :
    ∃ P : ℝ[X], P.natDegree = 2*D ∧ (∀ x, 0 ≤ P.eval x) ∧
      (∀ x, |x| ≤ 1 → P.eval x ≤ 1) ∧ P.eval (-1) = 1 ∧
      ∀ F : Fin k → ℂ[X], (∀ i, (F i).natDegree ≤ capacity D k) →
        (∀ x : ℝ, P.eval x = ∏ i, ‖(F i).eval (x:ℂ)‖^2) →
        ∃ x : Fin k → ℝ, (∀ i, |x i| = 1) ∧
          (1+D/(effective D k:ℝ))^(effective D k) ≤ (∏ i, ‖(F i).eval (x i:ℂ)‖)^32 := by
  let K := effective D k
  let b := (K+7)/8
  let r := D-b
  let M := capacity D k
  have hK : 2 ≤ K := by unfold K effective; omega
  have hD : K ≤ D := min_le_right k D
  have hb : 2*b ≤ K := by unfold b; omega
  have hr : 0 < r := by unfold r; omega
  have he : r+b = D := by unfold r; omega
  have hh : D ≤ 4*(D-M*b) := defects hK hD (cap_ceiling (by omega))
  obtain ⟨w,hw,hpow⟩ := parameter r b hr
  refine ⟨family r b w, by rw [family_degree hw, he], family_nonneg hw _ _,
    family_bound hw hpow.le, family_normalized hw _ _,?_⟩
  intro F hcap hF
  obtain ⟨x,hx,h⟩ := defect_lower hw F hcap hF
  rw [he] at h
  refine ⟨x,hx,?_⟩
  let t := 1+D/(K:ℝ)
  have hpos : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have ht : 1 ≤ t := by unfold t; exact le_add_of_nonneg_right (by positivity)
  have hbt : (b:ℝ)*t ≤ D := by
    have h1 : (2:ℝ)*b ≤ K := by exact_mod_cast hb
    have h2 : (K:ℝ) ≤ D := by exact_mod_cast hD
    unfold t
    rw [mul_add,mul_one,← mul_div_assoc,← le_sub_iff_add_le',div_le_iff₀ hpos]
    nlinarith
  have hw' : 0 ≤ w := by linarith
  have e : (D.choose b:ℝ) = w^r := by
    rw [hpow,he,← Nat.choose_symm (show b ≤ D by omega)]
  change t^K ≤ _
  calc
    _ ≤ t^(b*8) := pow_le_pow_right₀ ht (by unfold b; omega)
    _ = (t^b)^8 := pow_mul _ _ _
    _ ≤ ((D.choose b:ℝ))^8 := pow_le_pow_left₀ (by have := le_trans zero_le_one ht; positivity)
      (power_choose b D ht hbt) _
    _ = w^(r*8) := by rw [e,pow_mul]
    _ ≤ w^((D-M*b)*32) := pow_le_pow_right₀ hw (by omega)
    _ = (w^(D-M*b))^32 := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h _

end PQSP
