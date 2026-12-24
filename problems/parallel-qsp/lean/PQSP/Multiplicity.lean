import PQSP.Bridge

/-! Multiplicity bookkeeping under arbitrary complex factorizations. -/
noncomputable section
namespace PQSP
open Finset Polynomial Complex
open scoped ComplexConjugate

def doubled (f : ℂ[X]) := f * f.map (starRingEnd ℂ)

lemma doubled_eval (f : ℂ[X]) (x : ℝ) :
    (doubled f).eval (x:ℂ) = ofRealHom (‖f.eval (x:ℂ)‖^2) := by
  have eq : (f.map (starRingEnd ℂ)).eval (x:ℂ) = conj (f.eval (x:ℂ)) := by
    have e := eval₂_hom (p := f) (starRingEnd ℂ) (x:ℂ)
    rw [conj_ofReal] at e
    rw [eval_map, e]
  rw [doubled, eval_mul, eq, mul_conj, Complex.sq_norm]
  rfl

lemma doubled_ne {f : ℂ[X]} (h : f ≠ 0) : doubled f ≠ 0 :=
  mul_ne_zero h ((Polynomial.map_ne_zero_iff (starRingEnd ℂ).injective).mpr h)

lemma doubled_degree {f : ℂ[X]} (h : f ≠ 0) :
    (doubled f).natDegree = 2 * f.natDegree := by
  rw [doubled, natDegree_mul h ((Polynomial.map_ne_zero_iff (starRingEnd ℂ).injective).mpr h),
      natDegree_map,two_mul]

lemma doubled_mult {f : ℂ[X]} (h : f ≠ 0) (a : ℝ) :
    rootMultiplicity (a:ℂ) (doubled f) = 2 * rootMultiplicity (a:ℂ) f := by
  have e := eq_rootMultiplicity_map (p := f) (starRingEnd ℂ).injective (a:ℂ)
  rw [conj_ofReal] at e
  rw [doubled,rootMultiplicity_mul (doubled_ne h), ← e, two_mul]

lemma order_degree {f : ℂ[X]} (h : f ≠ 0) (a : ℝ) :
    rootMultiplicity (a:ℂ) f ≤ f.natDegree := by
  simpa [natDegree_pow] using natDegree_le_of_dvd (pow_rootMultiplicity_dvd f (a:ℂ)) h

lemma saturated {f : ℂ[X]} (hf : f ≠ 0) (a w : ℝ) (hw : 1 ≤ w)
    (ha : 1-(a:ℂ) = -(w:ℂ)*(-1-(a:ℂ)))
    (he : rootMultiplicity (a:ℂ) f = f.natDegree) :
    ‖f.eval 1‖ = w^f.natDegree * ‖f.eval (-1)‖ := by
  have hv := pow_rootMultiplicity_dvd f (a:ℂ)
  rw [he] at hv
  obtain ⟨q,hq⟩ := hv
  have hn : (X-C (a:ℂ))^f.natDegree * q ≠ 0 := by rw [← hq]; exact hf
  have hd : ((X-C (a:ℂ))^f.natDegree * q).natDegree = f.natDegree :=
    congrArg natDegree hq.symm
  rw [natDegree_mul (mul_ne_zero_iff.mp hn).1 (mul_ne_zero_iff.mp hn).2, natDegree_pow,
    natDegree_X_sub_C] at hd
  have e := eq_C_of_natDegree_eq_zero (p := q) (by omega)
  rw [e] at hq
  generalize ed : f.natDegree = d at hq ⊢
  rw [hq,eval_mul,eval_mul,eval_pow,eval_pow,eval_sub,eval_sub,eval_X,eval_X,
    eval_C,eval_C,eval_C,eval_C,ha]
  simp only [norm_mul,norm_pow,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (le_trans zero_le_one hw),mul_pow]
  ring

variable {ι : Type*}

theorem mult_prod (a : ℂ) (F : ι → ℂ[X]) (h : ∀ i, F i ≠ 0) (s : Finset ι) :
    rootMultiplicity a (∏ i ∈ s, F i) = ∑ i ∈ s, rootMultiplicity a (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,rootMultiplicity_mul (mul_ne_zero (h i)
      (prod_ne_zero_iff.mpr (fun x _ => h x))),ih]

theorem allocation [Fintype ι] (F : ι → ℂ[X]) (P : ℝ[X]) (a : ℝ)
    (hp : P ≠ 0) (h : ∀ x : ℝ, P.eval x = ∏ j, ‖(F j).eval (x:ℂ)‖^2) :
    (∀ i, F i ≠ 0) ∧ P.natDegree = 2*(∑ i, (F i).natDegree) ∧
      rootMultiplicity a P = 2*(∑ i, rootMultiplicity (a:ℂ) (F i)) := by
  have he : P.map ofRealHom = ∏ i, doubled (F i) := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective ofRealHom.injective).mono ?_
    rintro x ⟨t,rfl⟩
    change (P.map ofRealHom).eval (ofRealHom t) = eval (t:ℂ) (∏ i, doubled (F i))
    rw [eval_map, eval₂_hom, h, map_prod, eval_prod]
    exact prod_congr rfl fun i _ => (doubled_eval _ _).symm
  have hn : ∀ i, doubled (F i) ≠ 0 := by
    have hh := (Polynomial.map_ne_zero_iff ofRealHom.injective).mpr hp
    rw [he] at hh
    exact fun i => prod_ne_zero_iff.mp hh i (mem_univ _)
  have hF : ∀ i, F i ≠ 0 := fun i => (mul_ne_zero_iff.mp (hn i)).1
  refine ⟨hF,?_,?_⟩
  · rw [← natDegree_map ofRealHom, he, natDegree_prod _ _ (fun i _ => hn i), mul_sum]
    exact sum_congr rfl fun i _ => doubled_degree (hF i)
  · rw [eq_rootMultiplicity_map ofRealHom.injective, he,
        mult_prod _ (fun i => doubled (F i)) hn, mul_sum]
    exact sum_congr rfl fun i _ => doubled_mult (hF i) a

end PQSP
