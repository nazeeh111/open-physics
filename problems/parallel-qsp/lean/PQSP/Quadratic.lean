import PQSP.PeakBound
import PQSP.Pad
import PQSP.Bridge

/-! The equal-size split, the one-root padding argument, and the link to polynomials. -/
noncomputable section
namespace PQSP.Exchange
open Finset Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem even_split (z : ι → ℂ) {m : ℕ} (hm : 0 < m) (hn : Fintype.card ι = m+m) :
    ∃ A : Finset ι, A.card=m ∧ Good z A (98*((m+m:ℕ):ℝ)^2) := by
  refine generic_to_all ?_ z
  intro w hw hv
  obtain ⟨A,ha,hA⟩ := exists_exchange hw m (by omega)
  have hc : A.card = Aᶜ.card := by rw [card_compl,ha,hn]; omega
  obtain ⟨t,ht,hmax⟩ := peak w
  have hb : 0 ≤ values w univ t := prod_nonneg fun _ _ => norm_nonneg _
  refine ⟨A,ha,?_⟩
  intro x y
  exact ⟨⟨t,abs_le.mp ht⟩, pair_bound hn (by omega) hw hv hc hA hb hmax
    (abs_le.mpr x.property) (abs_le.mpr y.property)⟩

theorem quadratic_split (z : ι → ℂ) (m : ℕ) (hm : 0 < m)
    (hn : Fintype.card ι = m+m ∨ Fintype.card ι + 1 = m+m) :
    ∃ A : Finset ι, A.card ≤ m ∧ Aᶜ.card ≤ m ∧ Good z A (400*(m:ℝ)^2) := by
  rcases hn with hn|hn
  · obtain ⟨A,hA,h⟩ := even_split z hm hn
    refine ⟨A,hA.le,by rw [card_compl,hn,hA]; omega,?_⟩
    intro x y
    obtain ⟨t,ht⟩ := h x y
    have he : 98*((m+m:ℕ):ℝ)^2 ≤ 400*(m:ℝ)^2 := by push_cast; nlinarith
    exact ⟨t,ht.trans (mul_le_mul_of_nonneg_right he (prod_nonneg fun _ _ => norm_nonneg _))⟩
  · obtain ⟨A,hA,h⟩ := even_split (pad z) hm (by rw [Fintype.card_option,hn])
    refine ⟨dropPad A, (drop_card A).trans hA.le,?_,drop_bound z A m h⟩
    rw [← drop_compl]
    exact (drop_card Aᶜ).trans (by rw [card_compl,Fintype.card_option,hn,hA]; omega)

theorem bounded_pair (roots : HasRoots) (D : ℕ) (hD : 0 < D) (P : ℝ[X])
    (hd : P.natDegree = 2*D) (hp : ∀ x, 0 ≤ P.eval x)
    (h1 : ∀ x : ℝ, |x| ≤ 1 → P.eval x ≤ 1) :
    ∃ F G : ℂ[X], F.natDegree ≤ (D+1)/2 ∧ G.natDegree ≤ (D+1)/2 ∧
      (∀ x : ℝ, P.eval x = ‖F.eval (x:ℂ)‖^2 * ‖G.eval (x:ℂ)‖^2) ∧
      ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
        ‖F.eval (x:ℂ)‖ * ‖G.eval (y:ℂ)‖ ≤ 400*(((D+1)/2:ℕ):ℝ)^2 := by
  obtain ⟨b,hb,z,hz⟩ := objects roots D P hd hp
  let m := (D+1)/2
  obtain ⟨A,hA,hB,h⟩ := quadratic_split z m (by unfold m; omega)
    (by rw [Fintype.card_fin]; unfold m; omega)
  refine ⟨piece z A b, piece z Aᶜ 1, (piece_degree _ _ _).trans hA,
    (piece_degree _ _ _).trans hB,?_,?_⟩
  · intro x
    rw [hz,piece_value _ _ hb,piece_value _ _ zero_le_one,one_mul,← mul_pow,mul_assoc]
    exact congrArg (fun r => (b*r)^2) (prod_mul_prod_compl A (fun i => ‖(x:ℂ)-z i‖)).symm
  · intro x y hx hy
    obtain ⟨t,ht⟩ := h ⟨x,abs_le.mp hx⟩ ⟨y,abs_le.mp hy⟩
    have h2 := h1 t (abs_le.mpr t.property)
    rw [hz] at h2
    have h3 : b*values z univ t ≤ 1 := by nlinarith
    rw [piece_value _ _ hb,piece_value _ _ zero_le_one,one_mul,mul_assoc]
    refine (mul_le_mul_of_nonneg_left ht hb).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) h3

end PQSP.Exchange
