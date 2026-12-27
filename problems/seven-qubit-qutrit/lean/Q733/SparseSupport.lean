import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Measurements on an edge of the binary cube and a bound on a
single fibre of three joint parity checks. -/
namespace Q733.SparseSupport
noncomputable section
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

theorem rotate (a b : ℂ) (s : ℝ) (hs : 0 < s)
    (mass : Complex.normSq a + Complex.normSq b = s) :
    ∃ u v : ℂ, Complex.normSq u + Complex.normSq v = 1 ∧
      Complex.normSq (u*a + v*b) = s := by
  let r : ℂ := ↑(Real.sqrt s)
  have hr : Complex.normSq r = s := by
    dsimp only [r]
    rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt hs.le]
  refine ⟨conj a / r, conj b / r, ?_, ?_⟩
  · rw [Complex.normSq_div, Complex.normSq_div, Complex.normSq_conj,
        Complex.normSq_conj, hr, ← add_div, mass, div_self hs.ne']
  · have e : conj a / r * a + conj b / r * b = (s : ℂ) / r := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, mul_comm (conj a),
          mul_comm (conj b), Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, mass]
    rw [e, Complex.normSq_div, hr, Complex.normSq_ofReal, mul_div_cancel_right₀ _ hs.ne']

theorem strict_edge (a b : ℂ)
    (bound : ∀ u v : ℂ, Complex.normSq u + Complex.normSq v = 1 →
      Complex.normSq (u*a + v*b) < 1/8) :
    Complex.normSq a + Complex.normSq b < 1/8 := by
  by_contra! h
  obtain ⟨u,v,p,q⟩ := rotate a b _ (by
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/8) h) rfl
  exact not_lt.mpr h (q ▸ bound u v p)

theorem triple_masses (a b c d e f g h : ℝ)
    (ab : a+b=1/4) (ac : a+c=1/4) (ae : a+e=1/4)
    (cd : c+d=1/4) (ef : e+f=1/4) (eg : e+g=1/4) (gh : g+h=1/4) :
    a=d ∧ a=f ∧ a=g ∧ b=c ∧ b=e ∧ b=h := by
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem singleton_parities (x y : ℝ) (p : x+y=1/4) (u : x<1/8) (v : y<1/8) :
    False := by linarith

theorem diagonal_edge {ι : Type*} [Fintype ι] (p : ι → ℝ) (x y : ι)
    (norm : ∑ i, p i = 1) (row : 8*(p x+p y) = ∑ i, p i)
    (bound : p x+p y < 1/8) : False := by linarith

theorem parity_fibre {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    (f : G →+ H) (onto : Function.Surjective f) (S : Finset G)
    (b : H) (one : ∀ x ∈ S, f x = b) :
    S.card * Fintype.card H ≤ Fintype.card G := by
  choose g hg using onto
  let L : (↥S × H) → G := fun z => z.1.val + g z.2
  have inj : Function.Injective L := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    change x.val + g i = y.val + g j at he
    have q := congrArg f he
    rw [map_add, map_add, hg, hg, one _ x.property, one _ y.property] at q
    have t := add_left_cancel q
    subst j
    have s := add_right_cancel he
    exact Prod.ext (Subtype.ext s) rfl
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective L inj

theorem at_most_sixteen {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    (n : Fintype.card G = 128) (k : Fintype.card H = 8)
    (f : G →+ H) (onto : Function.Surjective f) (S : Finset G)
    (b : H) (one : ∀ x ∈ S, f x = b) : S.card ≤ 16 := by
  have h := parity_fibre f onto S b one
  rw [n, k] at h
  omega

end
end Q733.SparseSupport
