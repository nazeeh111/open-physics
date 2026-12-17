import CQC.RecoveryMeasured
import Mathlib.Tactic.LinearCombination

/-! Equality at a rank-one measurement implies commutation with the
measured likelihood ratio, also at zero weights. -/

noncomputable section
namespace CQC.Entropy.Recovery
open Finset
open scoped InnerProductSpace ComplexConjugate Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]

theorem root_square (Q : OrthonormalBasis I ℂ E) (U : OrthonormalBasis A ℂ E)
    {l : A → ℝ} (hl : ∀ a, 0 ≤ l a) (i j : I) :
    ∑ k, root Q U l i k * root Q U l k j = entry U l (Q i) (Q j) := by
  let v := fun i => mask U (fun a => Real.sqrt (l a)) (Q i)
  have he : ∀ i k, root Q U l i k = ⟪v i,Q k⟫_ℂ := by
    intro r k
    unfold v
    rw [mask_symm, root_mask]
  calc
    _ = ∑ k, ⟪v i,Q k⟫_ℂ * ⟪Q k,v j⟫_ℂ := by
      refine sum_congr rfl fun k _ => ?_
      rw [he i k, ← root_mask]
    _ = ⟪v i,v j⟫_ℂ := Q.sum_inner_mul_inner _ _
    _ = entry U l (Q i) (Q j) := by
      rw [← U.sum_inner_mul_inner]
      refine sum_congr rfl fun a _ => ?_
      unfold v
      rw [← inner_conj_symm, mask_inner, mask_inner, map_mul, Complex.conj_ofReal,
        inner_conj_symm]
      have h : ((Real.sqrt (l a):ℝ):ℂ)^2 = (l a:ℂ) := by
        exact_mod_cast Real.sq_sqrt (hl a)
      rw [show (l a:ℂ) = _ from h.symm]
      ring

theorem roots_equal (Q : OrthonormalBasis I ℂ E) (U : OrthonormalBasis A ℂ E)
    (V : OrthonormalBasis B ℂ E)
    {l : A → ℝ} {m : B → ℝ} (hl : ∀ a, 0 ≤ l a) (hm : ∀ b, 0 ≤ m b)
    (hs : Supported U V l m)
    (h : quantumD U V l m ≤ classicalD (born Q U l) (born Q V m)) :
    let r := fun i => ratio (born Q U l i) (born Q V m i)
    ∀ i j, root Q U l i j = (r i:ℂ)*root Q V m i j ∧
      root Q U l i j = (r j:ℂ)*root Q V m i j := by
  intro r
  let f := fun i j => ‖root Q U l i j - (r j : ℂ)*root Q V m i j‖^2
  have hp : ∀ i j, 0 ≤ f i j := fun _ _ => sq_nonneg _
  have hi (i : I) : 0 ≤ ∑ j, f i j := sum_nonneg fun j _ => hp i j
  have he : (∑ i, ∑ j, f i j) = 0 := by
    have h1 : gain * (∑ i, ∑ j, f i j) ≤ 0 :=
      le_trans (measured_gain Q U V hl hm hs) (sub_nonpos.mpr h)
    exact le_antisymm (nonpos_of_mul_nonpos_right h1 gain_pos) (sum_nonneg fun i _ => hi i)
  have hx (i j : I) : root Q U l i j = (r j:ℂ)*root Q V m i j := by
    have h2 := (sum_eq_zero_iff_of_nonneg (fun i _ => hi i)).mp he i (mem_univ _)
    have h3 := (sum_eq_zero_iff_of_nonneg (fun j _ => hp i j)).mp h2 j (mem_univ _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h3))
  intro i j
  refine ⟨?_,hx i j⟩
  have heq := congrArg (fun z : ℂ => conj z) (hx j i)
  simpa only [root_conj,map_mul,Complex.conj_ofReal] using heq

theorem measurement_equality (Q : OrthonormalBasis I ℂ E) (U : OrthonormalBasis A ℂ E)
    (V : OrthonormalBasis B ℂ E)
    {l : A → ℝ} {m : B → ℝ} (hl : ∀ a, 0 ≤ l a) (hm : ∀ b, 0 ≤ m b)
    (hs : Supported U V l m)
    (h : quantumD U V l m ≤ classicalD (born Q U l) (born Q V m)) :
    let e := fun i => (born Q U l i) / (born Q V m i)
    ∀ i j, entry U l (Q i) (Q j) = (e i:ℂ)*entry V m (Q i) (Q j) ∧
      entry U l (Q i) (Q j) = (e j:ℂ)*entry V m (Q i) (Q j) := by
  intro e i j
  let r := fun i => ratio (born Q U l i) (born Q V m i)
  have he (k : I) : (e k:ℂ) = (r k:ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt (div_nonneg (born_nonneg Q U hl k)
      (born_nonneg Q V hm k))).symm
  have hw := roots_equal Q U V hl hm hs h
  have cross (a b : I) : (r a:ℂ)*root Q V m a b = (r b:ℂ)*root Q V m a b :=
    (hw a b).1.symm.trans (hw a b).2
  rw [← root_square Q U hl, ← root_square Q V hm, he i, he j, mul_sum, mul_sum]
  constructor
  · refine sum_congr rfl fun k _ => ?_
    rw [(hw i k).1,(hw k j).1]
    change (r i:ℂ)*_ * ((r k:ℂ)*_) = _
    linear_combination (-(r i:ℂ)*root Q V m k j) * cross i k
  · refine sum_congr rfl fun k _ => ?_
    rw [(hw i k).2,(hw k j).2]
    change (r k:ℂ)*_ * ((r j:ℂ)*_) = _
    linear_combination ((r j:ℂ)*root Q V m i k) * cross k j

end CQC.Entropy.Recovery
