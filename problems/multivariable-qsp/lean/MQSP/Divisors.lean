import MQSP.Word
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
A finite cover of the solutions of q * cc q = f, modulo unit complex scalars.
We allow every submultiset of the absolute factorization, then test the
identity. This version does not need the faster orbit pruning in the paper.
-/

noncomputable section

namespace MQSP
open MvPolynomial ComplexConjugate UniqueFactorizationMonoid
open scoped Classical

variable {m : ℕ}

local instance polyNormal : NormalizationMonoid (Poly m) :=
  UniqueFactorizationMonoid.normalizationMonoid

theorem constant_unit (v : (Poly m)ˣ) : ∃ a : ℂ, a ≠ 0 ∧ (v : Poly m) = C a := by
  have h := MonomialOrder.degree_mul (m := MonomialOrder.lex) v.ne_zero (v⁻¹).ne_zero
  rw [Units.mul_inv, MonomialOrder.degree_one] at h
  have hv : MonomialOrder.lex.degree (v : Poly m) = 0 := by
    ext j
    have hj := DFunLike.congr_fun h j
    simp only [Finsupp.zero_apply, Finsupp.add_apply] at hj
    exact (Nat.add_eq_zero.mp hj.symm).1
  have he := MonomialOrder.eq_C_of_degree_eq_zero hv
  refine ⟨_, ?_, he⟩
  exact fun hz => v.ne_zero (he.trans (by rw [hz, map_zero]))

@[simp] theorem cc_cc (p : Poly m) : cc (cc p) = p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a => simp [cc, map_monomial]
  | add _ _ hp hq => rw [map_add, map_add, hp, hq]

theorem cc_product_zero (q : Poly m) : q * cc q = 0 ↔ q = 0 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hq | hq
    · exact hq
    · rw [← cc_cc q, hq, map_zero]
  · intro h
    rw [h, zero_mul]

theorem normalize_phase {a : ℂ} (ha : a ≠ 0) :
    ∃ z, unitPhase z ∧ z*a = (‖a‖ : ℂ) := by
  have h : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr ha)
  have hh : a * conj a = (‖a‖ : ℂ) * (‖a‖ : ℂ) := by
    rw [Complex.mul_conj, ← Complex.norm_mul_self_eq_normSq, Complex.ofReal_mul]
  refine ⟨conj a / (‖a‖ : ℂ), ?_, ?_⟩
  · unfold unitPhase
    have hc : conj (conj a) = a := star_star a
    rw [map_div₀, hc, Complex.conj_ofReal, div_mul_div_comm, mul_comm (conj a),
      hh, div_self (mul_ne_zero h h)]
  · rw [div_mul_eq_mul_div, mul_comm (conj a), hh, mul_div_cancel_right₀ _ h]

/-- Recover the absolute value of the unknown scalar from one coefficient. -/
def sampled (f g : Poly m) (k : Count m) : Poly m :=
  C (Real.sqrt (coeff k f / coeff k (g * cc g)).re : ℂ) * g

theorem sampled_eq {f g : Poly m} {k : Count m} (hk : k ∈ f.support)
    (a : ℂ) (h : C a * g * cc (C a * g) = f) :
    sampled f g k = C (‖a‖ : ℂ) * g := by
  have hprod : f = C (a * conj a) * (g * cc g) := by
    rw [← h, map_mul, cc_C, map_mul]
    ring
  have he : coeff k f = a * conj a * coeff k (g * cc g) := by
    rw [hprod, coeff_C_mul]
  have hn : coeff k (g * cc g) ≠ 0 := by
    intro e
    apply (mem_support_iff.mp hk)
    rw [he, e, mul_zero]
  unfold sampled
  rw [he, mul_div_cancel_right₀ _ hn, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg a)]

/-- Submultisets respect repeated factors. Zero has a separate one-element list. -/
def factorsToTest (f : Poly m) : Finset (Poly m) :=
  if f = 0 then {0} else
    ((normalizedFactors f).powerset.toFinset.biUnion fun s =>
      f.support.image (sampled f s.prod)).filter fun g => g * cc g = f

theorem factorsToTest_sound {f q : Poly m} (h : q ∈ factorsToTest f) :
    q * cc q = f := by
  unfold factorsToTest at h
  split at h
  · subst f
    rw [Finset.mem_singleton.mp h, zero_mul]
  · exact (Finset.mem_filter.mp h).2

theorem phase_preserves (q : Poly m) {z : ℂ} (hz : unitPhase z) :
    C z * q * cc (C z * q) = q * cc q := by
  rw [map_mul, cc_C, mul_mul_mul_comm, ← map_mul, show z * conj z = 1 from hz,
    map_one, one_mul]

/-- Completeness, with the rotated representative explicitly quantified. -/
theorem factorsToTest_cover {f q : Poly m} (h : q * cc q = f) :
    ∃ z, unitPhase z ∧ C z * q ∈ factorsToTest f := by
  by_cases hf : f = 0
  · rw [hf] at h ⊢
    have hq := (cc_product_zero q).mp h
    exact ⟨1, by simp [unitPhase], by simp [hq, factorsToTest]⟩
  have hq : q ≠ 0 := by
    intro e
    rw [e, zero_mul] at h
    exact hf h.symm
  have hd : q ∣ f := ⟨cc q, h.symm⟩
  have hs := (dvd_iff_normalizedFactors_le_normalizedFactors hq hf).mp hd
  obtain ⟨v, hv⟩ := prod_normalizedFactors hq
  obtain ⟨a, ha, hv'⟩ := constant_unit v
  have hform : q = C a * (normalizedFactors q).prod := by
    rw [← hv', mul_comm]
    exact hv.symm
  obtain ⟨z, hz, hza⟩ := normalize_phase ha
  refine ⟨z, hz, ?_⟩
  rw [factorsToTest, if_neg hf, Finset.mem_filter]
  refine ⟨?_, (phase_preserves _ hz).trans h⟩
  refine Finset.mem_biUnion.mpr ⟨normalizedFactors q,
    Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr hs), ?_⟩
  obtain ⟨k, hk⟩ := support_nonempty.mpr hf
  refine Finset.mem_image.mpr ⟨k, hk, ?_⟩
  have hnorm : C a * (normalizedFactors q).prod * cc (C a * (normalizedFactors q).prod) = f := by
    rw [← hform, h]
  rw [sampled_eq hk a hnorm, ← hza, map_mul, mul_assoc, ← hform]

end MQSP
