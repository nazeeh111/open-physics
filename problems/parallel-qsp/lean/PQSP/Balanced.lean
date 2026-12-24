import PQSP.Budget

/-! Binary recursion with the requested number of factors, including non-powers of two. -/
noncomputable section
namespace PQSP
open Polynomial Finset

variable {ι : Type*} [Fintype ι]

def packed (M k : ℕ) (z : ι → ℂ) (b : ℝ) : Prop :=
  ∃ P : Fin k → ℂ[X], (∀ j, (P j).natDegree ≤ M) ∧
    (∀ x : ℝ, ∏ j, ‖(P j).eval (x:ℂ)‖ = b * values z univ x) ∧
    ∀ x : Fin k → ℝ, (∀ j, |x j| ≤ 1) → ∃ y : ℝ, |y| ≤ 1 ∧
      (k:ℝ)^exponent * (∏ j, ‖(P j).eval (x j : ℂ)‖) ≤ treePrice M k * (b * values z univ y)

def restrictRoots (z : ι → ℂ) (s : Finset ι) (i : s) : ℂ := z i

omit [Fintype ι] in
lemma vals_restrict (z : ι → ℂ) (s : Finset ι) (x : ℝ) :
    values (restrictRoots z s) univ x = values z s x :=
  prod_attach s (fun i => ‖(x:ℂ)-z i‖)

variable [DecidableEq ι]

lemma join_packed {M a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ b) (h' : b ≤ a+1)
    {z : ι → ℂ} {s : Finset ι} {c y : ℝ} (hc : 0 ≤ c) (hy : |y| ≤ 1)
    (hp : ∀ x t : ℝ, |x| ≤ 1 → |t| ≤ 1 →
      values z s x * values z sᶜ t ≤ envelope ((a+b)*M) * values z univ y)
    (hl : packed M a (restrictRoots z s) c)
    (hr : packed M b (restrictRoots z sᶜ) 1) :
    packed M (a+b) z c := by
  obtain ⟨P,hP,pv,pu⟩ := hl
  obtain ⟨Q,hQ,qv,qu⟩ := hr
  refine ⟨Fin.append P Q,?_,?_,?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hP j
    · simpa using hQ j
  · intro x
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right,pv,qv,one_mul,vals_restrict]
    rw [mul_assoc]
    exact congrArg (c * ·) (prod_mul_prod_compl s (fun i => ‖(x:ℂ)-z i‖))
  · intro x hx
    obtain ⟨u,hu,h1⟩ := pu (fun i => x (Fin.castAdd b i)) (fun _ => hx _)
    obtain ⟨v,hv,h2⟩ := qu (fun i => x (Fin.natAdd a i)) (fun _ => hx _)
    rw [vals_restrict] at h1
    rw [vals_restrict,one_mul] at h2
    have h3 : c*values z s u * values z sᶜ v ≤
        envelope ((a+b)*M)*(c*values z univ y) := by
      convert mul_le_mul_of_nonneg_left (hp u v hu hv) hc using 1 <;> ac_rfl
    refine ⟨y,hy,?_⟩
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    exact combine_budget ha hb h h'
      (prod_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg hc (prod_nonneg fun _ _ => norm_nonneg _))
      (mul_nonneg hc (prod_nonneg fun _ _ => norm_nonneg _)) h1 h2 h3

theorem balanced_tree {M k : ℕ} (hM : 0 < M) (hk : 0 < k) (z : ι → ℂ) (c : ℝ)
    (hc : 0 ≤ c) (hcap : Fintype.card ι ≤ k*M) : packed M k z c := by
  induction k using Nat.strong_induction_on generalizing ι c with
  | h k ih =>
    by_cases e : k = 1
    · subst k
      refine ⟨fun _ => piece z univ c, fun _ => (piece_degree _ _ _).trans ?_,?_,?_⟩
      · simpa using hcap
      · intro x; simp [piece_value _ _ hc]
      · intro x hx
        refine ⟨x 0,hx 0,?_⟩
        simp [treePrice,piece_value _ _ hc]
    let a := k/2
    let b := k-a
    have ha : 0 < a := by unfold a; omega
    have hb : 0 < b := by unfold b a; omega
    have hab : a+b = k := by unfold b a; omega
    have he : a ≤ b := by unfold b a; omega
    have he' : b ≤ a+1 := by unfold b a; omega
    rw [← hab] at hcap ⊢
    let m := min (a*M) (Fintype.card ι)
    obtain ⟨s,hs,y,hy,hp⟩ := split_with_empty z hcap (by positivity) m (min_le_right _ _)
    have cl : Fintype.card ↥s ≤ a*M := by
      rw [Fintype.card_coe,hs]
      exact min_le_left _ _
    have cr : Fintype.card ↥(sᶜ) ≤ b*M := by
      rw [Fintype.card_coe,card_compl,hs]
      rw [Nat.add_mul] at hcap
      unfold m; omega
    exact join_packed ha hb he he' hc hy hp
      (ih a (by omega) ha (restrictRoots z s) c hc cl)
      (ih b (by omega) hb (restrictRoots z sᶜ) 1 zero_le_one cr)

end PQSP
