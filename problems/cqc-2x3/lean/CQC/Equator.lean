import CQC.Record
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! A conditional qubit can be dephased so as to make X uniform
without disturbing either orthogonal Bloch component. The two
columns below also handle a vanishing off-diagonal element. -/
noncomputable section
namespace CQC.Entropy.Equator

open Finset
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A B : Type*} [Fintype A] [Fintype B]

theorem phase (z : ℂ) : ∃ p : ℂ, conj p * p = 1 ∧ z = p * (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1,by simp,by simp [hz]⟩
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  refine ⟨z / (‖z‖ : ℂ), ?_, (div_mul_cancel₀ _ hn).symm⟩
  rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, Complex.conj_mul']
  rw [← pow_two,div_self (pow_ne_zero 2 hn)]

def col (X : Basis2 E) (r p : ℂ) (i : Fin 2) : E :=
  r • (X 0 + (if i = 0 then p else -p) • X 1)

theorem cols (X : Basis2 E) {r p : ℂ} (hr : conj r * r = 1/2)
    (hp : conj p * p = 1) :
    Orthonormal ℂ (col X r p) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [col, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp X.orthonormal]
  · linear_combination (2 : ℂ) * hr + (conj r * r) * hp
  · linear_combination -(conj r * r) * hp
  · linear_combination -(conj r * r) * hp
  · linear_combination (2 : ℂ) * hr + (conj r * r) * hp

def basis (X : Basis2 E) {r p : ℂ} (hr : conj r * r = 1/2) (hp : conj p * p = 1) :
    Basis2 E :=
  OrthonormalBasis.mk (cols X hr hp)
    ((cols X hr hp).linearIndependent.span_eq_top_of_card_eq_finrank
      (Module.finrank_eq_card_basis X.toBasis).symm).ge

theorem equiv_col (X : Basis2 E) {r p : ℂ} (hr : conj r * r = 1/2)
    (hp : conj p * p = 1) : ⇑(basis X hr hp) = col X r p :=
  OrthonormalBasis.coe_mk _ _

theorem norm_eq (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = conj z * z := by
  rw [Complex.conj_mul']
  push_cast
  rfl

theorem uniform (X : Basis2 E) {r p : ℂ} (hr : conj r * r = 1/2)
    (hp : conj p * p = 1) (i j : Fin 2) : ‖⟪X i,basis X hr hp j⟫_ℂ‖^2 = 1/2 := by
  apply Complex.ofReal_injective
  rw [norm_eq, equiv_col]
  fin_cases i <;> fin_cases j <;>
    norm_num [col,inner_smul_right,inner_add_right,orthonormal_iff_ite.mp X.orthonormal]
      <;> first | exact hr | linear_combination (conj p * p) * hr + (1/2 : ℂ) * hp

def entry (f : A → E) (l : A → ℝ) (a b : E) : ℂ :=
  ∑ k, (l k : ℂ) * (⟪a,f k⟫_ℂ * ⟪f k,b⟫_ℂ)

theorem entry_diag (D : OrthonormalBasis B ℂ E) (f : A → E) (l : A → ℝ) (i : B) :
    entry f l (D i) (D i) = (born D f l i : ℂ) := by
  simp only [entry,born, Complex.ofReal_sum, Complex.ofReal_mul, norm_eq, inner_conj_symm,
    mul_comm ⟪f _,D i⟫_ℂ]

theorem entry_star (f : A → E) (l : A → ℝ) (a b : E) :
    entry f l a b = conj (entry f l b a) := by
  simp only [entry,map_sum,map_mul,Complex.conj_ofReal,inner_conj_symm]
  exact sum_congr rfl fun i _ => by ring

theorem expand (X : Basis2 E) (f : A → E) (l : A → ℝ) (a : E) :
    let c := ⟪X 0,a⟫_ℂ
    let d := ⟪X 1,a⟫_ℂ
    entry f l a a = conj c*c*entry f l (X 0) (X 0) +
      conj d*d*entry f l (X 1) (X 1) + conj d*c*entry f l (X 1) (X 0) +
      conj c*d*entry f l (X 0) (X 1) := by
  dsimp only
  simp only [entry,mul_sum,← sum_add_distrib,inner_conj_symm]
  refine sum_congr rfl fun i _ => ?_
  rw [← X.sum_inner_mul_inner a (f i),← X.sum_inner_mul_inner (f i) a,
    Fin.sum_univ_two,Fin.sum_univ_two]
  ring

theorem diagonal (X : Basis2 E) (f : A → E) (l : A → ℝ)
    {r p : ℂ} (hr : conj r * r = 1/2) (hp : conj p * p = 1)
    {t : ℝ} (he : entry f l (X 1) (X 0) = p * t) (i : Fin 2) :
    (born (basis X hr hp) f l i : ℂ) =
      ((born X f l 0 : ℂ) + born X f l 1)/2 + (if i = 0 then (t:ℂ) else -t) := by
  rw [← entry_diag,expand X]
  rw [entry_star f l (X 0) (X 1), he,entry_diag,entry_diag,equiv_col]
  fin_cases i <;>
    norm_num [col,inner_smul_right,inner_add_right,orthonormal_iff_ite.mp X.orthonormal]
  · linear_combination
      ((born X f l 0 : ℂ) + conj p*p*(born X f l 1 + 2*(t:ℂ))) * hr +
        ((born X f l 1 : ℂ)/2 + t) * hp
  · linear_combination
      ((born X f l 0 : ℂ) + conj p*p*(born X f l 1 - 2*(t:ℂ))) * hr +
        ((born X f l 1 : ℂ)/2 - t) * hp

theorem dephase (X : Basis2 E) (f : A → E) (l : A → ℝ) :
    ∃ V : Basis2 E, (∀ i j, ‖⟪X i,V j⟫_ℂ‖^2 = 1/2) ∧
    ∀ a : E, entry V (born V f l) a a = entry f l a a -
      ((born X f l 0 : ℂ)-born X f l 1)/2 *
        (conj ⟪X 0,a⟫_ℂ * ⟪X 0,a⟫_ℂ - conj ⟪X 1,a⟫_ℂ * ⟪X 1,a⟫_ℂ) := by
  obtain ⟨p,hp,he⟩ := phase (entry f l (X 1) (X 0))
  let r := ((Real.sqrt (1/2) : ℝ) : ℂ)
  have hr : conj r * r = 1/2 := by
    unfold r
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  refine ⟨basis X hr hp,uniform X hr hp,?_⟩
  intro a
  have h := diagonal X f l hr hp he
  let V := basis X hr hp
  have hd (i : Fin 2) : entry V (born V f l) (X i) (X i) =
      ((born X f l 0 : ℂ) + born X f l 1) / 2 := by
    rw [entry_diag]
    rw [born, Fin.sum_univ_two]
    simp only [V,uniform X hr hp]
    push_cast
    rw [h,h]
    norm_num
    ring
  have ho : entry V (born V f l) (X 1) (X 0) = entry f l (X 1) (X 0) := by
    conv_rhs => rw [he]
    unfold V
    rw [entry, Fin.sum_univ_two,h,h]
    simp only [equiv_col]
    norm_num [col, inner_smul_right, inner_smul_left, inner_add_right,inner_add_left,
      orthonormal_iff_ite.mp X.orthonormal]
    linear_combination (2*p*↑‖entry f l (X 1) (X 0)‖) * hr
  rw [expand X V,expand X f]
  rw [hd,hd,entry_star V _ (X 0) (X 1),ho,← entry_star f,entry_diag,entry_diag]
  ring

end CQC.Entropy.Equator
