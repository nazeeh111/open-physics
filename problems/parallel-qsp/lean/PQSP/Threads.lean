import PQSP.Partition
import Mathlib.Topology.Algebra.Polynomial

/-! Construct actual complex-polynomial factors. A point for each factor may
be chosen independently. This gives the product of the continuous maxima. -/
noncomputable section
open Finset Polynomial
namespace PQSP

variable {ι : Type*}

def piece (z : ι → ℂ) (s : Finset ι) (b : ℝ) : ℂ[X] :=
  C (b:ℂ) * ∏ i ∈ s, (X-C (z i))

theorem piece_degree (z : ι → ℂ) (s : Finset ι) (b : ℝ) :
    (piece z s b).natDegree ≤ s.card := by
  refine (natDegree_mul_le.trans (Nat.add_le_add le_rfl (natDegree_prod_le s _))).trans ?_
  simp

theorem piece_value (z : ι → ℂ) (s : Finset ι) {b : ℝ} (h : 0 ≤ b) (x : ℝ) :
    ‖(piece z s b).eval (x:ℂ)‖ = b * values z s x := by
  simp only [piece, eval_mul, eval_C, eval_prod, eval_sub, eval_X, norm_mul, norm_prod,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h, values]

theorem peak [Fintype ι] (z : ι → ℂ) :
    ∃ t : ℝ, |t| ≤ 1 ∧ ∀ x : ℝ, |x| ≤ 1 → values z univ x ≤ values z univ t := by
  have h : Continuous (values z univ) := by
    have e : values z univ = fun x : ℝ => ‖(piece z univ 1).eval (x:ℂ)‖ := by
      funext x; rw [piece_value _ _ (by norm_num),one_mul]
    rw [e]
    exact ((piece z univ 1).continuous.comp Complex.continuous_ofReal).norm
  obtain ⟨x,hx,he⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : -(1:ℝ) ≤ 1)) h.continuousOn
  exact ⟨x,abs_le.mpr hx,fun _ hh => he (abs_le.mp hh)⟩

theorem envelope_mono {a b : ℕ} (hab : a ≤ b) : envelope a ≤ envelope b := by
  unfold envelope
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) (by norm_num)) _) (Real.exp_pos _).le

theorem envelope_large {a : ℕ} (ha : 0 < a) : 1 ≤ envelope a := by
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have he : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  exact one_le_mul_of_one_le_of_one_le he (one_le_pow₀ (by linarith : (1:ℝ) ≤ 8*a))

theorem split_with_empty [Fintype ι] [DecidableEq ι] {N : ℕ} (z : ι → ℂ)
    (h : Fintype.card ι ≤ N) (hn : 0 < N) (m : ℕ) (hm : m ≤ Fintype.card ι) :
    ∃ s : Finset ι, s.card = m ∧ ∃ y : ℝ, |y| ≤ 1 ∧ ∀ x t : ℝ, |x| ≤ 1 → |t| ≤ 1 →
      values z s x * values z sᶜ t ≤ envelope N * values z univ y := by
  by_cases e : Fintype.card ι = 0
  · haveI := Fintype.card_eq_zero_iff.mp e
    refine ⟨∅,by simp; omega,0,by simp,?_⟩
    intro x t _ _
    simpa [values] using envelope_large hn
  obtain ⟨y,hy,hmax⟩ := peak z
  have hpos : 0 ≤ values z univ y := prod_nonneg fun _ _ => norm_nonneg _
  obtain ⟨s,hc,hh⟩ := partition z m hm (by omega) _ hpos hmax
  exact ⟨s,hc,y,hy,fun x t hx ht =>
    (hh x t hx ht).trans (mul_le_mul_of_nonneg_right (envelope_mono h) hpos)⟩

/-- k+1 factors, with a common capacity. The induction allows empty bins. -/
theorem distribute {N M : ℕ} (hN : 0 < N) (k : ℕ) [Fintype ι] [DecidableEq ι]
    (z : ι → ℂ) (h : Fintype.card ι ≤ N) (hc : Fintype.card ι ≤ (k+1)*M)
    (b : ℝ) (hb : 0 ≤ b) :
    ∃ P : Fin (k+1) → ℂ[X], (∀ j, (P j).natDegree ≤ M) ∧
      (∀ x : ℝ, ∏ j, ‖(P j).eval (x:ℂ)‖ = b * values z univ x) ∧
      ∀ x : Fin (k+1) → ℝ, (∀ j, |x j| ≤ 1) → ∃ y : ℝ, |y| ≤ 1 ∧
        ∏ j, ‖(P j).eval (x j : ℂ)‖ ≤ envelope N ^ k * (b * values z univ y) := by
  induction k generalizing ι b with
  | zero =>
    have hm : (univ : Finset ι).card ≤ M := by simpa using hc
    refine ⟨fun _ => piece z univ b,fun _ => (piece_degree _ _ _).trans hm,?_,?_⟩
    · intro x; simp [piece_value _ _ hb]
    · intro x hx
      refine ⟨x 0,hx 0,?_⟩
      simp [piece_value _ _ hb]
  | succ k ih =>
    let m := min M (Fintype.card ι)
    obtain ⟨s,hs,y,hy,he⟩ := split_with_empty z h hN m (min_le_right _ _)
    have card : Fintype.card ↥(sᶜ) = Fintype.card ι - m := by
      rw [Fintype.card_coe,card_compl,hs]
    have rem : Fintype.card ↥(sᶜ) ≤ (k+1)*M := by
      rw [Nat.succ_mul] at hc
      rw [card]; unfold m; omega
    let w := fun i : ↥(sᶜ) => z i
    obtain ⟨P,hd,hp,hu⟩ := ih w (by rw [card]; omega) rem 1 (by norm_num)
    have tail (a : ℝ) : 1 * values w univ a = values z sᶜ a := by
      rw [one_mul]
      exact prod_attach sᶜ (fun i => ‖(a:ℂ) - z i‖)
    let F : Fin (k+1+1) → ℂ[X] := Fin.cons (piece z s b) P
    refine ⟨F,?_,?_,?_⟩
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · have hm : s.card ≤ M := hs.trans_le (min_le_left _ _)
        simpa [F] using (piece_degree z s b).trans hm
      · simpa [F] using hd i
    · intro x
      rw [Fin.prod_univ_succ]
      simp only [F,Fin.cons_zero,Fin.cons_succ,piece_value _ _ hb,hp,tail]
      rw [mul_assoc]
      exact congrArg (b * ·) (prod_mul_prod_compl s (fun i => ‖(x:ℂ)-z i‖))
    · intro x hx
      obtain ⟨a,ha,hh⟩ := hu (fun j => x j.succ) (fun j => hx _)
      rw [tail] at hh
      refine ⟨y,hy,?_⟩
      rw [Fin.prod_univ_succ]
      simp only [F,Fin.cons_zero,Fin.cons_succ,piece_value _ _ hb]
      have h0 : 0 ≤ values z s (x 0) := prod_nonneg fun _ _ => norm_nonneg _
      have hen : 0 ≤ envelope N := le_trans zero_le_one (envelope_large hN)
      refine (mul_le_mul_of_nonneg_left hh (mul_nonneg hb h0)).trans ?_
      have hu' := mul_le_mul_of_nonneg_left (he (x 0) a (hx 0) ha)
        (mul_nonneg hb (pow_nonneg hen k))
      rw [pow_succ]
      convert hu' using 1 <;> ring

end PQSP
