import PQSP.Balanced
import PQSP.UniformLower

/-! The balanced bound for a real polynomial, with extra threads padded by constants. -/
noncomputable section
namespace PQSP
open Polynomial Finset

def Realizes (P : ℝ[X]) (k M : ℕ) (B : ℝ) : Prop :=
  ∃ F : Fin k → ℂ[X], (∀ j, (F j).natDegree ≤ M) ∧
    (∀ x : ℝ, P.eval x = ∏ j, ‖(F j).eval (x:ℂ)‖^2) ∧
    ∀ x : Fin k → ℝ, (∀ j, |x j| ≤ 1) → ∏ j, ‖(F j).eval (x j:ℂ)‖ ≤ B

lemma padding {P : ℝ[X]} {a k M : ℕ} {B : ℝ} (hak : a ≤ k)
    (hp : Realizes P a M B) : Realizes P k M B := by
  obtain ⟨F,hF,h1,h2⟩ := hp
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hak
  let G : Fin b → ℂ[X] := fun _ => 1
  refine ⟨Fin.append F G,?_,?_,?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hF j
    · simp [G]
  · intro x
    rw [Fin.prod_univ_add]
    simp [G, h1]
  · intro x hx
    rw [Fin.prod_univ_add]
    simpa [G] using h2 (fun i => x (Fin.castAdd b i)) (fun _ => hx _)

theorem balanced_bound (roots : HasRoots) (D k : ℕ) (hd : 0 < D) (hk : 0 < k)
    (P : ℝ[X]) (hdeg : P.natDegree = 2*D)
    (hp : ∀ x, 0 ≤ P.eval x) (h1 : ∀ x : ℝ, |x| ≤ 1 → P.eval x ≤ 1) :
    Realizes P k (capacity D k) (treePrice (capacity D k) (effective D k)) := by
  obtain ⟨b,hb,z,hz⟩ := objects roots D P hdeg hp
  let M := capacity D k
  let K := effective D k
  have hK : 0 < K := by unfold K effective; omega
  have hcap : D ≤ k*M := cap_covers hk
  have hM : 0 < M := Nat.pos_of_mul_pos_left (hd.trans_le hcap)
  have hc : Fintype.card (Fin D) ≤ K*M := by
    rw [Fintype.card_fin]
    by_cases he : k ≤ D
    · simpa [K,effective,min_eq_left he] using hcap
    · unfold K effective
      rw [min_eq_right (by omega)]
      exact Nat.le_mul_of_pos_right _ hM
  obtain ⟨F,hF,he,hu⟩ := balanced_tree hM hK z b hb hc
  apply padding (show K ≤ k from min_le_left _ _)
  refine ⟨F,hF,?_,?_⟩
  · intro x
    rw [hz,← he,prod_pow]
  · intro x hx
    obtain ⟨y,hy,h⟩ := hu x hx
    have h' := h1 y hy
    rw [hz] at h'
    have hK' : 1 ≤ (K:ℝ) := by exact_mod_cast hK
    have hu' := one_le_pow₀ (n := exponent) hK'
    have hn : 0 ≤ ∏ j, ‖(F j).eval (x j:ℂ)‖ := prod_nonneg fun _ _ => norm_nonneg _
    exact (le_mul_of_one_le_left hn hu').trans
      (h.trans (mul_le_of_le_one_right (price_nn M K) (by nlinarith)))

theorem explicit_pair (roots : HasRoots) (D : ℕ) (P : ℝ[X]) (hd : P.natDegree = 2*D)
    (hp : ∀ x, 0 ≤ P.eval x) (h1 : ∀ x : ℝ, |x| ≤ 1 → P.eval x ≤ 1) :
    ∃ F G : ℂ[X], F.natDegree ≤ (D+1)/2 ∧ G.natDegree ≤ (D+1)/2 ∧
      (∀ x : ℝ, P.eval x = ‖F.eval (x:ℂ)‖^2 * ‖G.eval (x:ℂ)‖^2) ∧
      ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
        ‖F.eval (x:ℂ)‖ * ‖G.eval (y:ℂ)‖ ≤ envelope (max 1 D) := by
  obtain ⟨F,hF,he,hu⟩ := polynomial_cost roots D 1 ((D+1)/2) (by omega) P hd hp h1
  refine ⟨F 0,F 1,hF 0,hF 1,fun x => ?_,?_⟩
  · simpa [Fin.prod_univ_two] using he x
  · intro x y hx hy
    let f : Fin 2 → ℝ := Fin.cons x (fun _ => y)
    have h : ∀ i, |f i| ≤ 1 := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [f] using hx
      · simpa [f] using hy
    simpa [Fin.prod_univ_two,f] using hu f h

end PQSP
