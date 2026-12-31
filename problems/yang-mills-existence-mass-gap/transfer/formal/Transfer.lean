import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The raw three-time criterion

An operator theorem for complex Hilbert space. All claims about an actual
Yang–Mills theory require a separate construction, identification of its
generator and proof of the dynamical inequality. No mass estimate for a
specific gauge group is asserted here.
-/

open scoped InnerProductSpace ComplexOrder ComplexConjugate
open ContinuousLinearMap
namespace YangMills.Transfer
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {T B : E →L[ℂ] E} {r : ℝ}
local notation "R⟪" x ", " y "⟫" => Complex.re (@inner ℂ _ _ x y)

/-- Hints at Euclidean half-time: the two copies of B are the same, and the two
extra steps of T are counted separately. No projection onto a vacuum is used. -/
def raw {n : ℕ} (B T : E →L[ℂ] E) (f : Fin n → E) (k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ⟪B (f i), (T ^ k) (B (f j))⟫_ℂ

def testMatrix {n : ℕ} (B T : E →L[ℂ] E) (r : ℝ) (f : Fin n → E) :
    Matrix (Fin n) (Fin n) ℂ :=
  (r : ℂ) • raw B T f 0 + raw B T f 2 - (1 + (r : ℂ)) • raw B T f 1

def Tests (D : Set E) (B T : E →L[ℂ] E) (r : ℝ) : Prop :=
  ∀ (n : ℕ) (f : Fin n → E), (∀ i, f i ∈ D) → (testMatrix B T r f).PosSemidef

/-- The entire fixed space is removed. Simplicity is a separate question. -/
def fixed (T : E →L[ℂ] E) : Submodule ℂ E :=
  LinearMap.ker (1 - T : E →L[ℂ] E).toLinearMap

def Contracts (T : E →L[ℂ] E) (r : ℝ) : Prop :=
  ∀ x ∈ (fixed T)ᗮ, ‖T x‖ ≤ r * ‖x‖

def Positive (T : E →L[ℂ] E) : Prop :=
  ∀ x, 0 ≤ R⟪x, T x⟫

def DifferenceBound (Q : E →L[ℂ] E) (δ : ℝ) : Prop :=
  ∀ x, δ * R⟪x, Q x⟫ ≤ ‖Q x‖ ^ 2

def LowerForm (Q : E →L[ℂ] E) (δ : ℝ) : Prop :=
  ∀ x ∈ (LinearMap.ker Q.toLinearMap)ᗮ, δ * ‖x‖ ^ 2 ≤ R⟪x, Q x⟫

omit [CompleteSpace E] in
lemma mem_fixed {x : E} : x ∈ fixed T ↔ T x = x := by
  simp only [fixed, LinearMap.mem_ker, coe_coe, sub_apply, one_apply, sub_eq_zero]
  exact eq_comm


private lemma symm {Q : E →L[ℂ] E} (hQ : IsSelfAdjoint Q) (x y : E) :
    ⟪Q x, y⟫_ℂ = ⟪x, Q y⟫_ℂ := isSelfAdjoint_iff_isSymmetric.mp hQ x y

omit [CompleteSpace E] in
private lemma reSelf (x : E) : R⟪x, x⟫ = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

omit [CompleteSpace E] in
private lemma reSwap (x y : E) : R⟪x, y⟫ = R⟪y, x⟫ := inner_re_symm (𝕜 := ℂ) x y

private lemma reScale (d : ℝ) (z : ℂ) : ((d : ℂ) * z).re = d * z.re := by
  simp [Complex.mul_re]

omit [CompleteSpace E] in
private lemma reBound (x y : E) : R⟪x, y⟫ ≤ ‖x‖ * ‖y‖ :=
  (Complex.re_le_norm _).trans <| norm_inner_le_norm _ _

private lemma orthRange {Q : E →L[ℂ] E} (hQ : IsSelfAdjoint Q) :
    (LinearMap.range Q.toLinearMap)ᗮ = LinearMap.ker Q.toLinearMap := by
  ext x
  rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
  change _ ↔ Q x = 0
  constructor
  · intro ho
    have h : ⟪Q (Q x), x⟫_ℂ = 0 := ho _ ⟨Q x, rfl⟩
    rw [symm hQ, inner_self_eq_zero] at h
    exact h
  · rintro hx _ ⟨y, rfl⟩
    change ⟪Q y, x⟫_ℂ = 0
    rw [symm hQ, hx, inner_zero_right]

private lemma dense_of_injective (hB : IsSelfAdjoint B) (hi : Function.Injective B) :
    DenseRange B := by
  have he : (LinearMap.range B.toLinearMap).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, orthRange hB]
    exact LinearMap.ker_eq_bot.mpr hi
  intro x
  change x ∈ (LinearMap.range B.toLinearMap).topologicalClosure
  rw [he]
  exact Submodule.mem_top

private lemma lowerOnRange {Q : E →L[ℂ] E} {δ : ℝ} (hQ : IsSelfAdjoint Q)
    (hpos : Positive Q) (hδ : 0 ≤ δ) (h : DifferenceBound Q δ) (y : E) :
    δ * ‖Q y‖ ^ 2 ≤ R⟪Q y, Q (Q y)⟫ := by
  have hp := hpos (Q y - (δ : ℂ) • y)
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, Complex.sub_re, reScale, reSelf,
    ← symm hQ y (Q y)] at hp
  linarith only [hp, mul_le_mul_of_nonneg_left (h y) hδ]

/-- Upgrading a quadratic estimate for first differences uses the closure of
the entire range. The range need not be closed a priori. -/
theorem lower_of_difference {Q : E →L[ℂ] E} {δ : ℝ} (hQ : IsSelfAdjoint Q)
    (hpos : Positive Q) (hδ : 0 ≤ δ) (h : DifferenceBound Q δ) : LowerForm Q δ := by
  intro x hx
  rw [← orthRange hQ, Submodule.orthogonal_orthogonal_eq_closure] at hx
  let S : Set E := {y | δ * ‖y‖ ^ 2 ≤ R⟪y, Q y⟫}
  have hcl : IsClosed S := isClosed_le
    (continuous_const.mul (continuous_norm.pow 2))
    (Complex.continuous_re.comp (continuous_id.inner Q.continuous))
  have hi : (LinearMap.range Q.toLinearMap : Set E) ⊆ S := by
    rintro _ ⟨y, rfl⟩
    exact lowerOnRange hQ hpos hδ h y
  exact closure_minimal hi hcl hx

theorem difference_of_lower {Q : E →L[ℂ] E} {δ : ℝ} (hQ : IsSelfAdjoint Q)
    (hδ : 0 < δ) (h : LowerForm Q δ) : DifferenceBound Q δ := by
  intro x
  let K := LinearMap.ker Q.toLinearMap
  haveI : CompleteSpace K := IsClosed.completeSpace_coe (ContinuousLinearMap.isClosed_ker Q)
  obtain ⟨v, hv, u, hu, rfl⟩ := K.exists_add_mem_mem_orthogonal x
  have hv' : Q v = 0 := hv
  rw [map_add, hv', zero_add, inner_add_left, ← symm hQ v, hv', inner_zero_left, zero_add]
  have hnorm : δ * ‖u‖ ≤ ‖Q u‖ := by
    by_cases hu0 : u = 0
    · simp [hu0]
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hu0)
    rw [mul_left_comm, ← sq]
    exact (h u hu).trans (reBound _ _)
  calc
    _ ≤ δ * (‖u‖ * ‖Q u‖) := mul_le_mul_of_nonneg_left (reBound _ _) hδ.le
    _ ≤ _ := by rw [← mul_assoc, sq]; exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)


theorem contracts_of_lower (hT : IsSelfAdjoint T) (hpos : Positive T)
    (hr : 0 < r) (h : LowerForm (1 - T) (1 - r)) : Contracts T r := by
  have hu (x : E) (hx : x ∈ (fixed T)ᗮ) : R⟪x, T x⟫ ≤ r * R⟪x, x⟫ := by
    have ha := h x hx
    rw [sub_apply, one_apply, inner_sub_right, Complex.sub_re, reSelf] at ha
    rw [reSelf]
    linarith
  intro x hx
  have htx : T x ∈ (fixed T)ᗮ := by
    intro v hv
    rw [← symm hT, mem_fixed.mp hv]
    exact hx v hv
  have hs := ((fixed T)ᗮ).smul_mem (r : ℂ) hx
  have hp := hu _ ((fixed T)ᗮ |>.add_mem hs htx)
  have hn := hu _ ((fixed T)ᗮ |>.sub_mem hs htx)
  have hm := hpos ((r : ℂ) • x - T x)
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.sub_re, Complex.add_re, reScale, ← symm hT x (T x), reSelf, reSwap (T x) x] at hp hn hm
  apply le_of_sq_le_sq _ (mul_nonneg hr.le (norm_nonneg _))
  apply le_of_mul_le_mul_left _ hr
  linarith only [hp, hn, hm]

omit [CompleteSpace E] in
theorem lower_of_contracts (h : Contracts T r) : LowerForm (1 - T) (1 - r) := by
  intro x hx
  have hb := (reBound x (T x)).trans
    (mul_le_mul_of_nonneg_left (h x hx) (norm_nonneg _))
  rw [sub_apply, one_apply, inner_sub_right, Complex.sub_re, reSelf]
  linarith

theorem difference_iff_contracts (hT : IsSelfAdjoint T)
    (hpos : Positive T) (hcon : ∀ x, ‖T x‖ ≤ ‖x‖) (hr : 0 < r) (hr' : r < 1) :
    DifferenceBound (1 - T) (1 - r) ↔ Contracts T r := by
  have hs : IsSelfAdjoint (1 - T) := (IsSelfAdjoint.one _).sub hT
  have hQ : Positive (1 - T) := by
    intro x
    rw [sub_apply, one_apply, inner_sub_right, Complex.sub_re, reSelf, sub_nonneg, sq]
    exact (reBound _ _).trans (mul_le_mul_of_nonneg_left (hcon x) (norm_nonneg _))
  exact ⟨fun h => contracts_of_lower hT hpos hr
             (lower_of_difference hs hQ (sub_nonneg.mpr hr'.le) h),
         fun h => difference_of_lower hs (sub_pos.mpr hr') (lower_of_contracts h)⟩


/-- The unsmoothed quadratic polynomial in the bounded transfer operator. -/
def gapPolynomial (T : E →L[ℂ] E) (r : ℝ) : E →L[ℂ] E :=
  (r : ℂ) • (1 : E →L[ℂ] E) + T ^ 2 - (1 + (r : ℂ)) • T

omit [CompleteSpace E] in
theorem testMatrix_apply {n : ℕ} (f : Fin n → E) (i j : Fin n) :
    testMatrix B T r f i j = ⟪B (f i), gapPolynomial T r (B (f j))⟫_ℂ := by
  simp only [testMatrix, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    raw, pow_zero, pow_one, one_apply, gapPolynomial, sub_apply, add_apply, smul_apply,
    inner_sub_right, inner_add_right, inner_smul_right]

theorem gapPolynomial_selfAdjoint (hT : IsSelfAdjoint T) (r : ℝ) :
    IsSelfAdjoint (gapPolynomial T r) := by
  have hr : IsSelfAdjoint (r : ℂ) := Complex.conj_ofReal r
  exact ((hr.smul (IsSelfAdjoint.one _)).add (hT.pow 2)).sub
    (((IsSelfAdjoint.one ℂ).add hr).smul hT)

theorem re_gapPolynomial (hT : IsSelfAdjoint T) (x : E) (r : ℝ) :
    R⟪x, gapPolynomial T r x⟫ = ‖(1 - T : E →L[ℂ] E) x‖ ^ 2 -
      (1 - r) * R⟪x, (1 - T : E →L[ℂ] E) x⟫ := by
  simp only [gapPolynomial, sub_apply, add_apply, smul_apply, one_apply, sq, mul_apply,
    inner_sub_right, inner_add_right, inner_smul_right, ← symm hT x (T x),
    add_mul, one_mul, Complex.sub_re, Complex.add_re, reScale, reSelf]
  have he : ‖x - T x‖ ^ 2 = ‖x‖ ^ 2 - 2 * R⟪x, T x⟫ + ‖T x‖ ^ 2 :=
    norm_sub_sq (𝕜 := ℂ) _ _
  linarith only [he]

omit [CompleteSpace E] in
theorem testMatrix_quadratic {n : ℕ} (f : Fin n → E) (c : Fin n → ℂ) :
    star c ⬝ᵥ (testMatrix B T r f).mulVec c =
      ⟪∑ i, c i • B (f i), gapPolynomial T r (∑ i, c i • B (f i))⟫_ℂ := by
  rw [sum_inner]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, testMatrix_apply,
    map_sum, map_smul, sum_inner, inner_smul_left, inner_sum, inner_smul_right]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem tests_of_difference (hT : IsSelfAdjoint T) (h : DifferenceBound (1 - T) (1 - r))
    (D : Set E) (B : E →L[ℂ] E) : Tests D B T r := by
  intro n f _
  have hs := gapPolynomial_selfAdjoint hT r
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [testMatrix_apply, testMatrix_apply, Complex.star_def, inner_conj_symm, symm hs]
  · intro c
    rw [testMatrix_quadratic, Complex.nonneg_iff, re_gapPolynomial hT]
    refine ⟨sub_nonneg.mpr (h _), ?_⟩
    symm
    rw [← Complex.conj_eq_iff_im, inner_conj_symm, symm hs]

theorem difference_of_tests {D : Set E} (hD : Dense D) (hB : IsSelfAdjoint B)
    (hi : Function.Injective B) (hT : IsSelfAdjoint T) (h : Tests D B T r) :
    DifferenceBound (1 - T) (1 - r) := by
  have hd : DenseRange (fun x : D => (x : E)) := by
    intro x
    simpa only [Subtype.range_coe] using hD x
  have hd' := (dense_of_injective hB hi).comp hd B.continuous
  intro x
  rw [← sub_nonneg, ← re_gapPolynomial hT]
  refine hd'.induction_on (p := fun x => 0 ≤ R⟪x, gapPolynomial T r x⟫) x ?_ ?_
  · exact isClosed_le continuous_const
      (Complex.continuous_re.comp (continuous_id.inner (gapPolynomial T r).continuous))
  · intro y
    have hm := (h 1 (fun _ => y.val) (fun _ => y.property)).re_dotProduct_nonneg (fun _ => 1)
    rw [testMatrix_quadratic] at hm
    simpa only [Fin.sum_univ_one, one_smul, Function.comp_apply] using hm

/-- Raw finite matrix positivity is equivalent to a norm bound on the
orthogonal complement of *all* fixed vectors. The span need only be dense.
The smoothing need not have a bounded inverse. -/
theorem tests_iff_contracts {D : Set E} (hD : Dense D) (hB : IsSelfAdjoint B)
    (hi : Function.Injective B) (hT : IsSelfAdjoint T) (hpos : Positive T)
    (hcon : ∀ x, ‖T x‖ ≤ ‖x‖) (hr : 0 < r) (hr' : r < 1) :
    Tests D B T r ↔ Contracts T r :=
  Iff.trans ⟨difference_of_tests hD hB hi hT, fun h => tests_of_difference hT h D B⟩
    (difference_iff_contracts hT hpos hcon hr hr')


/-- A lower bound for a bounded self-adjoint map gives an actual inverse,
including in infinite dimension. -/
private theorem unit_of_lower_norm {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : 0 < c) (h : ∀ x, c * ‖x‖ ≤ ‖A x‖) : IsUnit A := by
  let k : NNReal := ⟨c, hc.le⟩
  have ha : AntilipschitzWith k⁻¹ A := by
    refine A.antilipschitz_of_bound fun x => ?_
    rw [NNReal.coe_inv, inv_mul_eq_div, le_div_iff₀ (show 0 < (k : ℝ) from hc), mul_comm]
    exact h x
  rw [isUnit_iff_bijective, bijective_iff_dense_range_and_antilipschitz]
  refine ⟨?_, ⟨_, ha⟩⟩
  change (LinearMap.range A.toLinearMap).topologicalClosure = ⊤
  rw [Submodule.topologicalClosure_eq_top_iff, orthRange hA]
  exact LinearMap.ker_eq_bot.mpr ha.injective

omit [CompleteSpace E] in
/-- The same quadratic estimate bounds the whole resolvent interval by
completing the square around the midpoint. -/
theorem resolvent_estimate (h : DifferenceBound (1 - T) (1 - r)) (a : ℝ) (x : E) :
    ((1 - r) / 2 - |(1 + r) / 2 - a|) * ‖x‖ ≤ ‖(a : ℂ) • x - T x‖ := by
  let m := (1 + r) / 2
  have hx := h x
  have en : ‖x - T x‖ ^ 2 = ‖x‖ ^ 2 - 2 * R⟪x, T x⟫ + ‖T x‖ ^ 2 :=
    norm_sub_sq (𝕜 := ℂ) _ _
  rw [sub_apply, one_apply, inner_sub_right, Complex.sub_re, reSelf, en] at hx
  have hb : (1 - r) / 2 * ‖x‖ ≤ ‖(m : ℂ) • x - T x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have he : ‖(m : ℂ) • x - T x‖ ^ 2 =
        ‖(m : ℂ) • x‖ ^ 2 - 2 * R⟪(m : ℂ) • x, T x⟫ + ‖T x‖ ^ 2 :=
      norm_sub_sq (𝕜 := ℂ) _ _
    rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      inner_smul_left, Complex.conj_ofReal, reScale]
    simp only [mul_pow, sq_abs]
    dsimp [m]
    linarith only [hx]
  have ht := norm_add_le (((m - a : ℝ) : ℂ) • x) ((a : ℂ) • x - T x)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_sub,
    sub_smul, ← add_sub_assoc, sub_add_cancel] at ht
  change ((1 - r) / 2 - |m - a|) * ‖x‖ ≤ _
  linarith only [ht, hb]

theorem not_mem_spectrum_of_difference (hT : IsSelfAdjoint T)
    (h : DifferenceBound (1 - T) (1 - r)) {a : ℝ} (ha : r < a) (ha' : a < 1) :
    (a : ℂ) ∉ spectrum ℂ T := by
  have hsa : IsSelfAdjoint (a : ℂ) := Complex.conj_ofReal a
  have hc : 0 < (1 - r) / 2 - |(1 + r) / 2 - a| := by
    rw [sub_pos, abs_lt]
    constructor <;> linarith
  rw [spectrum.not_mem_iff]
  refine unit_of_lower_norm ((hsa.algebraMap _).sub hT) hc fun x => ?_
  rw [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply]
  exact resolvent_estimate h a x


/-- A positive, invertible bounded operator has a uniform positive lower form
bound. Evaluating positivity at A⁻¹x − (‖A⁻¹‖ + 1)x avoids any spectral assumptions. -/
private theorem coercive {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hp : Positive A)
    (hi : IsUnit A) : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ^ 2 ≤ R⟪x, A x⟫ := by
  let V : E →L[ℂ] E := ↑hi.unit⁻¹
  let k : ℝ := ‖V‖ + 1
  have hk : 0 < k := by unfold k; exact add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hv : A * V = 1 := hi.mul_val_inv
  refine ⟨k⁻¹, inv_pos.mpr hk, fun x => ?_⟩
  have hvx : A (V x) = x := by rw [← mul_apply, hv, one_apply]
  have hs := hp (V x - (k : ℂ) • x)
  simp only [map_sub, map_smul, hvx, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, Complex.sub_re, reScale, ← symm hA (V x) x, reSelf] at hs
  have hle : R⟪V x, x⟫ ≤ k * ‖x‖ ^ 2 := by
    refine (reBound _ _).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((V.le_opNorm x).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))) (norm_nonneg _)
  rw [inv_mul_eq_div, div_le_iff₀ hk]
  apply le_of_mul_le_mul_left _ hk
  linarith only [hs, hle]

private theorem lower_endpoint {A : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    {c : ℝ} (hc : ∀ x, c * ‖x‖ ^ 2 ≤ R⟪x, A x⟫) (hn : ¬ Positive A) :
    ∃ b : ℝ, c ≤ b ∧ b < 0 ∧ ¬ IsUnit (A - (b : ℂ) • (1 : E →L[ℂ] E)) := by
  let S : Set ℝ := {u : ℝ | ∀ x : E, u * ‖x‖ ^ 2 ≤ R⟪x, A x⟫}
  have hne : S.Nonempty := ⟨c, hc⟩
  have hneg : ∀ z ∈ S, z < 0 := by
    intro z hz
    by_contra! hp
    exact hn (fun x => (mul_nonneg hp (sq_nonneg ‖x‖)).trans (hz x))
  have hbd : BddAbove S := ⟨0, fun z hz => (hneg z hz).le⟩
  let b := sSup S
  have hb : b ∈ S := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have hx' := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [← le_div_iff₀ hx']
    exact csSup_le hne fun z hz => (le_div_iff₀ hx').mpr (hz x)
  refine ⟨b, le_csSup hbd (show c ∈ S from hc), hneg b hb, ?_⟩
  intro hi
  have hf : IsSelfAdjoint (b : ℂ) := Complex.conj_ofReal b
  have hshift (x : E) :
      R⟪x, (A - (b : ℂ) • (1 : E →L[ℂ] E)) x⟫ = R⟪x, A x⟫ - b * ‖x‖ ^ 2 := by
    rw [sub_apply, smul_apply, one_apply, inner_sub_right, inner_smul_right, Complex.sub_re,
      reScale, reSelf]
  have hp : Positive (A - (b : ℂ) • (1 : E →L[ℂ] E)) := by
    intro x
    rw [hshift, sub_nonneg]
    exact hb x
  obtain ⟨d, hd, hdy⟩ := coercive (hA.sub (hf.smul (IsSelfAdjoint.one _))) hp hi
  have hmem : b + d ∈ S := by
    intro x
    have hdx := hdy x
    rw [hshift] at hdx
    linarith
  have hge : b + d ≤ b := le_csSup hbd hmem
  exact (not_le_of_gt (lt_add_of_pos_right _ hd)) hge


/-- No transfer spectral point in the open interval. Endpoint 1 is allowed
with arbitrary multiplicity. The conclusion concerns all spectrum. -/
def Excludes (T : E →L[ℂ] E) (r : ℝ) : Prop :=
  ∀ a : ℝ, r < a → a < 1 → (a : ℂ) ∉ spectrum ℂ T

private theorem lower_for_gapPolynomial (hT : IsSelfAdjoint T) (r : ℝ) (x : E) :
    -((1 - r) / 2) ^ 2 * ‖x‖ ^ 2 ≤ R⟪x, gapPolynomial T r x⟫ := by
  let m := (1 + r) / 2
  have h₀ := sq_nonneg ‖(m : ℂ) • x - T x‖
  have he : ‖(m : ℂ) • x - T x‖ ^ 2 =
      ‖(m : ℂ) • x‖ ^ 2 - 2 * R⟪(m : ℂ) • x, T x⟫ + ‖T x‖ ^ 2 :=
    norm_sub_sq (𝕜 := ℂ) _ _
  rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, inner_smul_left, Complex.conj_ofReal, reScale] at h₀
  dsimp [m] at h₀
  have en : ‖x - T x‖ ^ 2 = ‖x‖ ^ 2 - 2 * R⟪x, T x⟫ + ‖T x‖ ^ 2 :=
    norm_sub_sq (𝕜 := ℂ) _ _
  rw [re_gapPolynomial hT, sub_apply, one_apply, en, inner_sub_right, Complex.sub_re, reSelf]
  linarith only [h₀]

omit [CompleteSpace E] in
private theorem factor {u v b : ℝ} (huv : u + v = 1 + r) (hp : u * v = r - b) :
    gapPolynomial T r - (b : ℂ) • (1 : E →L[ℂ] E) =
    (algebraMap ℂ (E →L[ℂ] E) (u : ℂ) - T) * (algebraMap ℂ (E →L[ℂ] E) (v : ℂ) - T) := by
  have hsum : (u : ℂ) + (v : ℂ) = 1 + (r : ℂ) := by
    rw [← Complex.ofReal_add, huv, Complex.ofReal_add, Complex.ofReal_one]
  have hprod : (u : ℂ) * (v : ℂ) = (r : ℂ) - (b : ℂ) := by
    rw [← Complex.ofReal_mul, hp, Complex.ofReal_sub]
  rw [gapPolynomial, sq, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    mul_sub, sub_mul, sub_mul, smul_mul_assoc, one_mul, smul_smul, hprod,
    mul_smul_comm, mul_one, smul_mul_assoc, one_mul, ← hsum, add_smul, sub_smul]
  abel

/-- The reverse implication follows from an elementary lower endpoint
argument. It does not require an eigenvector at that endpoint. -/
theorem difference_of_excludes (hT : IsSelfAdjoint T) (hr : r < 1)
    (hex : Excludes T r) : DifferenceBound (1 - T) (1 - r) := by
  suffices hp : Positive (gapPolynomial T r) by
    intro x
    have hx := hp x
    rwa [re_gapPolynomial hT, sub_nonneg] at hx
  by_contra hn
  obtain ⟨b, hb, hb', hnu⟩ := lower_endpoint (gapPolynomial_selfAdjoint hT r)
    (lower_for_gapPolynomial hT r) hn
  let c := (1 - r) / 2
  let m := (1 + r) / 2
  let d := Real.sqrt (c ^ 2 + b)
  have hc : 0 < c := by unfold c; linarith
  have hd : d < c := (Real.sqrt_lt' hc).mpr (by linarith only [hb'])
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = c ^ 2 + b := Real.sq_sqrt (by unfold c; linarith only [hb])
  have hu := hex (m + d) (by unfold c at hd; unfold m; linarith)
    (by unfold c at hd; unfold m; linarith)
  have hv := hex (m - d) (by unfold c at hd; unfold m; linarith)
    (by unfold c at hd; unfold m; linarith)
  apply hnu
  rw [factor (u := m + d) (v := m - d) (by unfold m; ring)
    (by unfold c at hd2; unfold m; linarith only [hd2])]
  exact (spectrum.not_mem_iff.mp hu).mul (spectrum.not_mem_iff.mp hv)

/-- Full spectral equivalence for raw finite correlation matrices. The
bounded smoothing can be injective with arbitrarily small singular values.
Only self-adjointness of T is needed for this version. -/
theorem tests_iff_excludes {D : Set E} (hD : Dense D) (hB : IsSelfAdjoint B)
    (hi : Function.Injective B) (hT : IsSelfAdjoint T) (hr : r < 1) :
    Tests D B T r ↔ Excludes T r := by
  refine ⟨fun h _ ha ha' => not_mem_spectrum_of_difference hT
    (difference_of_tests hD hB hi hT h) ha ha', ?_⟩
  exact fun h => tests_of_difference hT (difference_of_excludes hT hr h) _ _


open Filter Topology

/-- A self-adjoint, strongly continuous contraction semigroup on positive time.
Values at negative times are unused. -/
structure Heat (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  S : ℝ → E →L[ℂ] E
  zero : S 0 = 1
  add : ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → S (t + u) = S t * S u
  self : ∀ t : ℝ, 0 ≤ t → IsSelfAdjoint (S t)
  contract : ∀ t : ℝ, 0 ≤ t → ∀ x, ‖S t x‖ ≤ ‖x‖
  cont : ∀ x, ContinuousOn (fun t => S t x) (Set.Ici 0)

variable (W : Heat E) {s h : ℝ}

theorem Heat.inj {t : ℝ} (ht : 0 ≤ t) : Function.Injective (W.S t) := by
  suffices hz : ∀ x : E, W.S t x = 0 → x = 0 by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hz
    rw [map_sub, hxy, sub_self]
  intro x hx
  let u : ℕ → ℝ := fun n => t / 2 ^ n
  have hu (n : ℕ) : 0 ≤ u n := div_nonneg ht (pow_nonneg (by norm_num) n)
  have hn (n : ℕ) : W.S (u n) x = 0 := by
    induction n with
    | zero => simpa [u] using hx
    | succ n ih =>
      have he : u n = u (n+1) + u (n+1) := by
        simp only [u, pow_succ]
        ring
      rw [he, W.add _ _ (hu _) (hu _), mul_apply] at ih
      rw [← inner_self_eq_zero (𝕜 := ℂ), symm (W.self _ (hu _)), ih, inner_zero_right]
  have hlim : Tendsto u atTop (𝓝[Set.Ici 0] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hu⟩
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have ht0 := (W.cont x 0 (Set.left_mem_Ici)).tendsto.comp hlim
  have heu : (fun a => W.S a x) ∘ u = fun _ => (0 : E) := funext hn
  rw [heu, W.zero, one_apply] at ht0
  exact tendsto_nhds_unique ht0 tendsto_const_nhds

theorem Heat.pos {t : ℝ} (ht : 0 ≤ t) : Positive (W.S t) := by
  intro x
  have ht' : 0 ≤ t / 2 := div_nonneg ht zero_le_two
  have he : W.S t = W.S (t / 2) * W.S (t / 2) := by
    rw [← W.add _ _ ht' ht', add_halves]
  rw [he, mul_apply, ← symm (W.self _ ht'), reSelf]
  exact sq_nonneg _

/-- Raw correlation at one physical separation. The two copies need not
be centered and the vacuum is not chosen here. -/
def C {n : ℕ} (f : Fin n → E) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ⟪f i, W.S t (f j)⟫_ℂ

def ThreeTime (D : Set E) (s h r : ℝ) : Prop :=
  ∀ (n : ℕ) (f : Fin n → E), (∀ i, f i ∈ D) →
    ((r : ℂ) • C W f s + C W f (s + 2*h) -
      (1 + (r : ℂ)) • C W f (s + h)).PosSemidef

theorem Heat.raw_eq {n : ℕ} (f : Fin n → E) (hs : 0 ≤ s) (hh : 0 ≤ h) (k : ℕ) :
    raw (W.S (s / 2)) (W.S h) f k = C W f (s + k*h) := by
  have hs' := div_nonneg hs zero_le_two
  have hkh : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh
  have hpow (l : ℕ) : W.S h ^ l = W.S (l * h) := by
    induction l with
    | zero => simp [W.zero]
    | succ l ih =>
      rw [pow_succ, ih, ← W.add _ _ (mul_nonneg (Nat.cast_nonneg _) hh) hh,
        Nat.cast_succ, add_mul, one_mul]
  have he : W.S (s / 2) * (W.S h ^ k * W.S (s / 2)) = W.S (s + k*h) := by
    rw [hpow, ← W.add _ _ hkh hs', ← W.add _ _ hs' (add_nonneg hkh hs')]
    congr 1
    ring
  apply Matrix.ext
  intro i j
  change ⟪W.S (s / 2) (f i), (W.S h ^ k) (W.S (s / 2) (f j))⟫_ℂ =
    ⟪f i, W.S (s + k*h) (f j)⟫_ℂ
  rw [symm (W.self _ hs'), ← he, mul_apply, mul_apply]

theorem threeTime_iff_tests (D : Set E) (hs : 0 ≤ s) (hh : 0 ≤ h) (r : ℝ) :
    ThreeTime W D s h r ↔ Tests D (W.S (s / 2)) (W.S h) r := by
  simp only [ThreeTime, Tests, testMatrix, W.raw_eq _ hs hh, Nat.cast_zero, zero_mul,
    add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat]

theorem threeTime_iff_excludes {D : Set E} (hD : Dense D) (hs : 0 ≤ s)
    (hh : 0 ≤ h) (hr : r < 1) :
    ThreeTime W D s h r ↔ Excludes (W.S h) r :=
  (threeTime_iff_tests W D hs hh r).trans <|
    tests_iff_excludes hD (W.self _ (div_nonneg hs zero_le_two)) (W.inj (div_nonneg hs zero_le_two)) (W.self h hh) hr

theorem threeTime_iff_contracts {D : Set E} (hD : Dense D) (hs : 0 ≤ s)
    (hh : 0 ≤ h) (hr : 0 < r) (hr' : r < 1) :
    ThreeTime W D s h r ↔ Contracts (W.S h) r :=
  (threeTime_iff_tests W D hs hh r).trans <|
    tests_iff_contracts hD (W.self _ (div_nonneg hs zero_le_two)) (W.inj (div_nonneg hs zero_le_two))
      (W.self h hh) (W.pos hh) (W.contract h hh) hr hr'


/-- A closed self-adjoint Hamiltonian, allowed to be unbounded.
The graph carries the inherited product norm. The equivalence here says
exactly that the graph equals its Hilbert adjoint. -/
structure Hamiltonian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  graph : Submodule ℂ (E × E)
  operator : ∀ y : E, (0, y) ∈ graph → y = 0
  closed : IsClosed (graph : Set (E × E))
  adj : ∀ x y : E, (x, y) ∈ graph ↔ ∀ p : graph, ⟪p.val.2, x⟫_ℂ = ⟪p.val.1, y⟫_ℂ

variable (H : Hamiltonian E)

omit [CompleteSpace E] in
theorem Hamiltonian.single {x y z : E} (hy : (x, y) ∈ H.graph) (hz : (x, z) ∈ H.graph) :
    y = z := by
  exact sub_eq_zero.mp (H.operator _ (by simpa using H.graph.sub_mem hy hz))

/-- On a graph vector (x,Hx), this is Hx − a x. -/
def Hamiltonian.shift (a : ℂ) : H.graph →L[ℂ] E :=
  ((ContinuousLinearMap.snd ℂ E E) - a • (ContinuousLinearMap.fst ℂ E E)).comp H.graph.subtypeL

omit [CompleteSpace E] in
theorem Hamiltonian.shift_apply (a : ℂ) (p : H.graph) :
    H.shift a p = p.val.2 - a • p.val.1 := rfl

/-- Full spectrum, with resolvent defined by an everywhere-defined
continuous linear inverse into the graph with its graph norm. -/
def Hamiltonian.spec : Set ℂ :=
  {a | ¬ ∃ R : E →L[ℂ] H.graph,
    Function.LeftInverse R (H.shift a) ∧ Function.RightInverse R (H.shift a)}

/-- Uniform lower estimates for a shift and its conjugate
exclude continuous as well as point spectrum. -/
private theorem Hamiltonian.not_mem_of_lower_complex {a : ℂ} {c : ℝ} (hc : 0 < c)
    (h : ∀ p : H.graph, c * ‖p.val.1‖ ≤ ‖H.shift a p‖)
    (hcj : ∀ p : H.graph, c * ‖p.val.1‖ ≤ ‖H.shift (conj a) p‖) :
    a ∉ H.spec := by
  let A := H.shift a
  haveI : CompleteSpace H.graph := H.closed.completeSpace_coe
  let k := max c⁻¹ (1 + ‖a‖ * c⁻¹)
  have hk : 0 ≤ k := le_trans (inv_nonneg.mpr hc.le) (le_max_left _ _)
  have ha : AntilipschitzWith (⟨k, hk⟩ : NNReal) A := by
    refine A.antilipschitz_of_bound fun p => ?_
    have hx : ‖p.val.1‖ ≤ c⁻¹ * ‖A p‖ := by
      rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
      exact h p
    have hy : ‖p.val.2‖ ≤ (1 + ‖a‖ * c⁻¹) * ‖A p‖ := by
      have he : p.val.2 = A p + a • p.val.1 := (sub_add_cancel _ _).symm
      calc
        _ = ‖A p + a • p.val.1‖ := congrArg norm he
        _ ≤ ‖A p‖ + ‖a • p.val.1‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_smul, add_mul, one_mul, mul_assoc]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    change max ‖p.val.1‖ ‖p.val.2‖ ≤ k * ‖A p‖
    exact max_le
      (hx.trans <| mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      (hy.trans <| mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hd : (LinearMap.range A).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro x hx
    have hxg : (x, conj a • x) ∈ H.graph := by
      refine (H.adj _ _).mpr fun p => ?_
      have horth : ⟪A p, x⟫_ℂ = 0 := hx _ ⟨p, rfl⟩
      change ⟪p.val.2 - a • p.val.1, x⟫_ℂ = 0 at horth
      rw [inner_sub_left, inner_smul_left, sub_eq_zero] at horth
      rw [inner_smul_right]
      exact horth
    have hp := hcj ⟨(x, conj a • x), hxg⟩
    change c * ‖x‖ ≤ ‖conj a • x - conj a • x‖ at hp
    rw [sub_self, norm_zero] at hp
    by_contra hn
    exact (not_le_of_gt (mul_pos hc (norm_pos_iff.mpr hn))) hp
  have hb : Function.Bijective A := (bijective_iff_dense_range_and_antilipschitz A).mpr
    ⟨hd, ⟨_, ha⟩⟩
  let e := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2)
  intro bad
  exact bad ⟨e.symm.toContinuousLinearMap, e.symm_apply_apply, e.apply_symm_apply⟩

/-- A lower bound on the whole domain suffices on the real axis. -/
theorem Hamiltonian.not_mem_of_lower {a c : ℝ} (hc : 0 < c)
    (h : ∀ p : H.graph, c * ‖p.val.1‖ ≤ ‖H.shift a p‖) :
    (a : ℂ) ∉ H.spec := H.not_mem_of_lower_complex hc h (by rwa [Complex.conj_ofReal])

omit [CompleteSpace E] in
private theorem Hamiltonian.imaginary_bound (a : ℂ) (p : H.graph) :
    |a.im| * ‖p.val.1‖ ≤ ‖H.shift a p‖ := by
  by_cases hx : p.val.1 = 0
  · simp [hx]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  have him : (⟪p.val.1, p.val.2⟫_ℂ).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [inner_conj_symm]
    exact (H.adj _ _).mp p.property p
  have hs : (⟪p.val.1, p.val.1⟫_ℂ).im = 0 :=
    Complex.conj_eq_iff_im.mp (inner_conj_symm _ _)
  have h := (Complex.abs_im_le_norm ⟪p.val.1, H.shift a p⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [H.shift_apply, inner_sub_right, inner_smul_right, Complex.sub_im, him, Complex.mul_im, hs,
    mul_zero, zero_add, zero_sub, abs_neg, abs_mul, reSelf, abs_of_nonneg (sq_nonneg ‖p.val.1‖)] at h
  rw [mul_left_comm, ← sq, H.shift_apply]
  exact h

theorem Hamiltonian.real_of_mem {a : ℂ} (ha : a ∈ H.spec) : (a.re : ℂ) = a := by
  rw [← Complex.conj_eq_iff_re, Complex.conj_eq_iff_im]
  by_contra hn
  exact H.not_mem_of_lower_complex (abs_pos.mpr hn) (H.imaginary_bound a)
    (by simpa only [Complex.conj_im, abs_neg] using H.imaginary_bound (conj a)) ha




/-- Every graph vector supplies its derivative at zero from positive time.
The domain can be unbounded. No estimate with a mass parameter is assumed. -/
def Generates : Prop :=
  ∀ p : H.graph, HasDerivWithinAt (fun t => W.S t p.val.1) (-p.val.2) (Set.Ici 0) 0

theorem derivative_right (g : Generates W H) (p : H.graph) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => W.S u p.val.1) (-(W.S t p.val.2)) (Set.Ici t) t := by
  have hstep : HasDerivWithinAt (fun u : ℝ => u - t) 1 (Set.Ici t) t :=
    ((hasDerivAt_id' t).sub_const t).hasDerivWithinAt
  have hmap : Set.MapsTo (fun u : ℝ => u - t) (Set.Ici t) (Set.Ici 0) :=
    fun u h => (show 0 ≤ u - t from sub_nonneg.mpr (show t ≤ u from h))
  have hd : HasDerivWithinAt (fun u => W.S u p.val.1) (-p.val.2)
      (Set.Ici 0) (t - t) := by simpa using g p
  have hh := hd.scomp t (h := fun u : ℝ => u - t) hstep hmap
  let B := (W.S t).restrictScalars ℝ
  have hz := (B.hasFDerivAt).comp_hasDerivWithinAt t hh
  rw [one_smul, map_neg] at hz
  apply hz.congr
  · intro u hu
    change W.S u p.val.1 = W.S t (W.S (u - t) p.val.1)
    rw [← mul_apply, ← W.add _ _ ht (sub_nonneg.mpr hu), add_comm t, sub_add_cancel]
  · change W.S t p.val.1 = W.S t (W.S (t - t) p.val.1)
    rw [sub_self, W.zero, one_apply]

theorem semigroup_residual (g : Generates W H) (p : H.graph) (hh : 0 ≤ h)
    {a : ℝ} (ha : 0 ≤ a) :
    ‖((Real.exp (-h * a) : ℝ) : ℂ) • p.val.1 - W.S h p.val.1‖ ≤
      h * ‖H.shift a p‖ := by
  let w : ℝ → ℝ := fun t => Real.exp ((t - h) * a)
  let f : ℝ → E := fun t => w t • W.S t p.val.1
  let v := (a : ℂ) • p.val.1 - p.val.2
  let df : ℝ → E := fun t => w t • W.S t v
  have hcont : ContinuousOn f (Set.Icc 0 h) :=
    (show Continuous w by unfold w; fun_prop).continuousOn.smul
      ((W.cont _).mono Set.Icc_subset_Ici_self)
  have hderiv (t : ℝ) (ht : t ∈ Set.Ico 0 h) :
      HasDerivWithinAt f (df t) (Set.Ici t) t := by
    have hw : HasDerivAt w (w t * a) t := by
      simpa only [w, one_mul] using (((hasDerivAt_id' t).sub_const h).mul_const a).exp
    have hp := derivative_right W H g p ht.1
    have hu := hw.hasDerivWithinAt.smul hp
    convert hu using 1
    have he : (a : ℂ) • p.val.1 = a • p.val.1 :=
      (RCLike.real_smul_eq_coe_smul (K := ℂ) a _).symm
    unfold df v
    rw [he, map_sub, ContinuousLinearMap.map_smul_of_tower, smul_sub, mul_smul,
      smul_neg, sub_eq_add_neg, add_comm]
  have hb (t : ℝ) (ht : t ∈ Set.Ico 0 h) : ‖df t‖ ≤ ‖H.shift a p‖ := by
    have hw : w t ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2.le) ha)
    have hwp : 0 ≤ w t := (Real.exp_pos _).le
    unfold df
    rw [norm_smul, Real.norm_of_nonneg hwp]
    calc
      _ ≤ ‖W.S t v‖ := mul_le_of_le_one_left (norm_nonneg _) hw
      _ ≤ ‖v‖ := W.contract _ ht.1 _
      _ = _ := norm_sub_rev _ _
  have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment
    hcont hderiv hb h (Set.right_mem_Icc.mpr hh)
  simp only [f, w, sub_self, zero_mul, Real.exp_zero, one_smul, zero_sub,
    W.zero, one_apply, sub_zero] at hmv
  have he : (Real.exp (-h * a) : ℂ) • p.val.1 = Real.exp (-h * a) • p.val.1 :=
    (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
  rw [norm_sub_rev, he, mul_comm h]
  exact hmv

/-- The transfer inequality excludes all physical spectrum in the stated
open interval. The proof uses a graph-norm inverse, no assumed spectral mapping. -/
theorem physical_gap {D : Set E} (hD : Dense D) (hs : 0 ≤ s) (hh : 0 < h)
    (hr : 0 < r) (hr' : r < 1) (g : Generates W H) (tests : ThreeTime W D s h r) :
    0 < -Real.log r / h ∧
    ∀ a : ℝ, 0 < a → a < -Real.log r / h → (a : ℂ) ∉ H.spec := by
  refine ⟨div_pos (neg_pos.mpr (Real.log_neg hr hr')) hh, ?_⟩
  intro a ha ha'
  let z := Real.exp (-h * a)
  have hz : r < z := by
    unfold z
    rw [← Real.exp_log hr, Real.exp_lt_exp]
    linarith only [(lt_div_iff₀ hh).mp ha']
  have hz' : z < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hh) ha)
  let c := (1 - r) / 2 - |(1 + r) / 2 - z|
  have hc : 0 < c := by
    dsimp [c]
    rw [sub_pos, abs_lt]
    constructor <;> linarith
  have hh' := (threeTime_iff_tests W D hs hh.le r).mp tests
  have hdiff := difference_of_tests hD (W.self _ (div_nonneg hs zero_le_two)) (W.inj (div_nonneg hs zero_le_two))
    (W.self _ hh.le) hh'
  apply H.not_mem_of_lower (div_pos hc hh)
  intro p
  rw [div_mul_eq_mul_div, div_le_iff₀ hh, mul_comm (‖_‖) h]
  exact (resolvent_estimate hdiff z p.val.1).trans (semigroup_residual W H g p hh.le ha.le)


/-- Positivity of H as a quadratic form on its domain. -/
def Hamiltonian.Nonnegative : Prop := ∀ p : H.graph, 0 ≤ R⟪p.val.1, p.val.2⟫

theorem Hamiltonian.no_negative (hp : H.Nonnegative) {a : ℝ} (ha : a < 0) :
    (a : ℂ) ∉ H.spec := by
  refine H.not_mem_of_lower (neg_pos.mpr ha) fun p => ?_
  by_cases hx : p.val.1 = 0
  · simp [hx]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  refine le_trans ?_ (reBound _ _)
  rw [H.shift_apply, inner_sub_right, inner_smul_right, Complex.sub_re, reScale, reSelf]
  linarith only [hp p]

private theorem Hamiltonian.minusOne_inverse (hp : H.Nonnegative) :
    ∃ V : E →L[ℂ] H.graph, Function.Bijective V ∧
      (∀ x, (V x).val.2 + (V x).val.1 = x) ∧
      (∀ p : H.graph, V (p.val.2 + p.val.1) = p) := by
  have hc := H.no_negative hp (a := -1) neg_one_lt_zero
  unfold Hamiltonian.spec at hc
  simp only [Set.mem_setOf_eq, not_not] at hc
  obtain ⟨V, hL, hR⟩ := hc
  refine ⟨V, ⟨(show Function.LeftInverse (H.shift ((-1 : ℝ) : ℂ)) V from hR).injective, (show Function.RightInverse (H.shift ((-1 : ℝ) : ℂ)) V from hL).surjective⟩, ?_, ?_⟩
  · intro x
    simpa only [H.shift_apply, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul,
      sub_neg_eq_add] using hR x
  · intro p
    simpa only [H.shift_apply, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul,
      sub_neg_eq_add] using hL p


/-- Transfer a real spectral exclusion through the bounded inverse of 1+H.
No spectral mapping theorem for unbounded operators is assumed. -/
private theorem Hamiltonian.resolvent_one (hp : H.Nonnegative) {r : ℝ} (hr : 0 ≤ r)
    (hn : ∀ b : ℝ, r < b → b < 1 → (((1 - b) / b : ℝ) : ℂ) ∉ H.spec) :
    ∃ R : E →L[ℂ] E, IsSelfAdjoint R ∧ (∀ p : H.graph, R (p.val.2 + p.val.1) = p.val.1) ∧
      (∀ x, (R x, x - R x) ∈ H.graph) ∧ Excludes R r := by
  obtain ⟨V, hV, hA, hB⟩ := H.minusOne_inverse hp
  let R : E →L[ℂ] E := (ContinuousLinearMap.fst ℂ E E).comp (H.graph.subtypeL.comp V)
  have hs : IsSelfAdjoint R := by
    rw [isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪(V x).val.1, y⟫_ℂ = ⟪x, (V y).val.1⟫_ℂ
    have hg := (H.adj (V y).val.1 (V y).val.2).mp (V y).property (V x)
    calc
      _ = ⟪(V x).val.1, (V y).val.2 + (V y).val.1⟫_ℂ := by rw [hA y]
      _ = ⟪(V x).val.2 + (V x).val.1, (V y).val.1⟫_ℂ := by
        rw [inner_add_right, inner_add_left, hg]
      _ = _ := by rw [hA x]
  have hex : Excludes R r := by
    intro b hb'₀ hb'
    have hb := hr.trans_lt hb'₀
    let a : ℝ := (1 - b) / b
    have he : b * a = 1 - b := mul_div_cancel₀ _ hb.ne'
    have he' : (b : ℂ) * (a : ℂ) = 1 - (b : ℂ) := by
      rw [← Complex.ofReal_mul, he, Complex.ofReal_sub, Complex.ofReal_one]
    have hna := hn b hb'₀ hb'
    unfold Hamiltonian.spec at hna
    simp only [Set.mem_setOf_eq, not_not] at hna
    obtain ⟨U, hL, hR⟩ := hna
    have hbij : Function.Bijective (H.shift a) := ⟨hL.injective, hR.surjective⟩
    have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have hu : IsUnit (algebraMap ℂ (E →L[ℂ] E) b) :=
      (isUnit_iff_ne_zero.mpr hb0).map _
    have hmul := (isUnit_iff_bijective.mp hu).comp (hbij.comp hV)
    rw [spectrum.not_mem_iff, isUnit_iff_bijective]
    have heq : ⇑(algebraMap ℂ (E →L[ℂ] E) b - R) =
        ⇑(algebraMap ℂ (E →L[ℂ] E) b) ∘ (H.shift a ∘ V) := by
      funext x
      rw [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply,
        Function.comp_apply, Function.comp_apply, smul_apply, one_apply, H.shift_apply,
        smul_sub, smul_smul, he', sub_smul, one_smul]
      change (b : ℂ) • x - (V x).val.1 = _
      calc
        _ = (b : ℂ) • ((V x).val.2 + (V x).val.1) - (V x).val.1 := by rw [hA]
        _ = _ := by rw [smul_add]; abel
    rw [heq]
    exact hmul

  refine ⟨R, hs, fun p => congrArg (fun z : H.graph => z.val.1) (hB p), ?_, hex⟩
  intro x
  have he : x - R x = (V x).val.2 := sub_eq_iff_eq_add.mpr (hA x).symm
  rw [he]
  exact (V x).property

/-- Positive form on even one vector in the domain entails nonempty
positive spectrum at a finite energy. -/
theorem Hamiltonian.positive_spectrum (hp : H.Nonnegative)
    (hpos : ∃ p : H.graph, 0 < R⟪p.val.1, p.val.2⟫) :
    ∃ a : ℝ, 0 < a ∧ (a : ℂ) ∈ H.spec := by
  by_contra! hn

  obtain ⟨R, hs, hR, _, hex⟩ := H.resolvent_one hp (le_refl 0)
    (fun b hb hb' => hn _ (div_pos (sub_pos.mpr hb') hb))
  obtain ⟨p, hp'⟩ := hpos
  have hRp := hR p
  have h := difference_of_excludes hs zero_lt_one hex (p.val.2 + p.val.1)
  rw [sub_apply, one_apply, hRp, add_sub_cancel_right, inner_add_left, Complex.add_re, reSelf] at h
  linarith only [hp', h]

/-- Any nonconstant orbit witnesses a nontrivial theory. If every form on
the domain vanished then the Hamiltonian would vanish on the whole space. -/
theorem positive_spectrum_of_nonconstant (hp : H.Nonnegative) (g : Generates W H)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hne : W.S t x ≠ x) :
    ∃ a : ℝ, 0 < a ∧ (a : ℂ) ∈ H.spec := by
  apply H.positive_spectrum hp
  by_contra! hall
  have hq (p : H.graph) : R⟪p.val.1, p.val.2⟫ = 0 := le_antisymm (hall p) (hp p)
  obtain ⟨V, _, hA, _⟩ := H.minusOne_inverse hp
  have hzero (p : H.graph) : p.val.2 = 0 := by
    let z := V p.val.2
    have hz : z.val.2 + z.val.1 = p.val.2 := hA _
    have hs : ⟪p.val.2, z.val.1⟫_ℂ = ⟪p.val.1, z.val.2⟫_ℂ :=
      (H.adj _ _).mp z.property p
    have hcross := hq (p + z)
    change R⟪p.val.1 + z.val.1, p.val.2 + z.val.2⟫ = 0 at hcross
    rw [inner_add_left, inner_add_right, inner_add_right, ← hs, Complex.add_re,
      Complex.add_re, Complex.add_re, reSwap p.val.2 z.val.1, hq, hq] at hcross
    have hval : R⟪z.val.1, p.val.2⟫ = 0 := by linarith only [hcross]
    have hx : ‖z.val.1‖ ^ 2 = 0 := by
      have hv := congrArg (fun y => R⟪z.val.1, y⟫) hz
      change R⟪z.val.1, z.val.2 + z.val.1⟫ = R⟪z.val.1, p.val.2⟫ at hv
      rwa [inner_add_right, Complex.add_re, reSelf, hq, zero_add, hval] at hv
    have hx' := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    have hzy := H.operator z.val.2 (by rw [← hx']; exact z.property)
    rw [hzy, hx', add_zero] at hz
    exact hz.symm
  have hx : (x, (0 : E)) ∈ H.graph := by
    apply (H.adj _ _).mpr
    intro p
    rw [hzero, inner_zero_left, inner_zero_right]
  have hr := semigroup_residual W H g ⟨(x, 0), hx⟩ ht (le_refl 0)
  simp only [H.shift_apply, mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul,
    Complex.ofReal_zero, zero_smul, sub_zero, norm_zero] at hr
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hr (norm_nonneg _)))).symm


/-- The quadratic form of the generator is nonnegative by differentiating
the contraction bound on the positive side of zero. -/
theorem nonnegative_of_generates (g : Generates W H) : H.Nonnegative := by
  intro p
  let K := Complex.reCLM.comp ((innerSL ℂ p.val.1).restrictScalars ℝ)
  have hd := K.hasFDerivAt.comp_hasDerivWithinAt 0 (g p)
  have hi := (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Set.Ioi 0 by simp)).mp
    (hd.mono Set.Ioi_subset_Ici_self)
  have hle : K (-p.val.2) ≤ 0 := by
    apply le_of_tendsto hi
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [slope_def_field, sub_zero]
    apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt (show 0 < u from hu))
    rw [sub_nonpos, Function.comp_apply, Function.comp_apply, W.zero, one_apply]
    change R⟪p.val.1, W.S u p.val.1⟫ ≤ R⟪p.val.1, p.val.1⟫
    rw [reSelf, sq]
    exact (reBound _ _).trans (mul_le_mul_of_nonneg_left
      (W.contract u (le_of_lt (show 0 < u from hu)) _) (norm_nonneg _))
  rw [map_neg, neg_nonpos] at hle
  exact hle

/-- Exactly the full zero eigenspace, with no assertion about its dimension. -/
theorem fixed_iff_zero (g : Generates W H) (hh : 0 < h) (x : E) :
    W.S h x = x ↔ (x, (0 : E)) ∈ H.graph := by
  constructor
  · intro hx
    have he (u : ℝ) (hu : u ∈ Set.Icc 0 h) : W.S u x = x := by
      have hm : 0 ≤ u / 2 := div_nonneg hu.1 zero_le_two
      have hb : 0 ≤ h - u / 2 := by linarith [hu.1, hu.2]
      have hle := W.contract _ hb (W.S (u / 2) x)
      rw [← mul_apply, ← W.add _ _ hb hm, sub_add_cancel, hx] at hle
      have hn := le_antisymm (W.contract _ hm x) hle
      have hr : R⟪x, W.S u x⟫ = ‖x‖ ^ 2 := by
        have ha : W.S u = W.S (u / 2) * W.S (u / 2) := by rw [← W.add _ _ hm hm, add_halves]
        rw [ha, mul_apply, ← symm (W.self _ hm), reSelf, hn]
      have heq : ‖x - W.S u x‖ ^ 2 = ‖x‖ ^ 2 - 2 * R⟪x, W.S u x⟫ + ‖W.S u x‖ ^ 2 :=
        norm_sub_sq (𝕜 := ℂ) _ _
      have hn' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (W.contract _ hu.1 x)
      have hz : ‖x - W.S u x‖ ^ 2 = 0 := by
        linarith only [heq, hn', hr, sq_nonneg ‖x - W.S u x‖]
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm
    apply (H.adj _ _).mpr
    intro p
    let K := (innerSL ℂ x).restrictScalars ℝ
    have hd := (K.hasFDerivAt.comp_hasDerivWithinAt 0 (g p)).mono
      (Set.Icc_subset_Ici_self (a := (0 : ℝ)) (b := h))
    have hc : HasDerivWithinAt (fun _ : ℝ => ⟪x, p.val.1⟫_ℂ)
        (K (-p.val.2)) (Set.Icc 0 h) 0 := by
      apply hd.congr
      · intro u hu
        change ⟪x, p.val.1⟫_ℂ = ⟪x, W.S u p.val.1⟫_ℂ
        rw [← symm (W.self _ hu.1), he _ hu]
      · change ⟪x, p.val.1⟫_ℂ = ⟪x, W.S 0 p.val.1⟫_ℂ
        rw [W.zero, one_apply]
    have hz := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hh _ (Set.left_mem_Icc.mpr hh.le))
      hc (hasDerivWithinAt_const _ _ _)
    rw [map_neg, neg_eq_zero] at hz
    change ⟪x, p.val.2⟫_ℂ = 0 at hz
    rw [inner_zero_right, ← inner_conj_symm, hz, map_zero]
  · intro hx
    have hr := semigroup_residual W H g ⟨(x, 0), hx⟩ hh.le (le_refl 0)
    simp only [H.shift_apply, mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul,
      Complex.ofReal_zero, zero_smul, sub_zero, norm_zero] at hr
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hr (norm_nonneg _)))).symm


/-- Which real intervals above the origin are disjoint from the physical
spectrum. The supremum is meaningful once a positive excitation is verified. -/
def Hamiltonian.gaps : Set ℝ := {d | ∀ a : ℝ, 0 < a → a < d → (a : ℂ) ∉ H.spec}

def Hamiltonian.mass : ℝ := sSup H.gaps

set_option maxHeartbeats 1000000 in
/-- A lower form inequality on the kernel complement follows by passing to
the bounded resolvent (1+H)⁻¹ and applying the polynomial argument there. -/
theorem Hamiltonian.form_of_gap (hp : H.Nonnegative) {d : ℝ} (hd : 0 < d)
    (hg : d ∈ H.gaps) (p : H.graph)
    (ho : ∀ x : E, (x, (0 : E)) ∈ H.graph → ⟪x, p.val.1⟫_ℂ = 0) :
    d * ‖p.val.1‖ ^ 2 ≤ R⟪p.val.1, p.val.2⟫ := by
  let k := 1 + d
  have hk : 1 < k := by dsimp [k]; linarith
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hk' : k⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk
  have hx (b : ℝ) (hb : k⁻¹ < b) (hb' : b < 1) : (((1 - b) / b : ℝ) : ℂ) ∉ H.spec := by
    have hb0 := (inv_pos.mpr hk0).trans hb
    apply hg _ (div_pos (sub_pos.mpr hb') hb0)
    rw [div_lt_iff₀ hb0]
    rw [inv_eq_one_div, div_lt_iff₀ hk0] at hb
    dsimp [k] at hb
    linarith
  obtain ⟨R, hs, hR, hgraph, hex⟩ :=
    H.resolvent_one hp (inv_pos.mpr hk0).le hx
  have hpos : Positive R := by
    intro x
    have hb := hp ⟨(R x, x - R x), hgraph x⟩
    change 0 ≤ R⟪R x, x - R x⟫ at hb
    rw [inner_sub_right, Complex.sub_re, reSelf, reSwap (R x) x] at hb
    exact (sq_nonneg _).trans (sub_nonneg.mp hb)
  have hQ : Positive (1 - R) := by
    intro x
    rw [sub_apply, one_apply]
    have hb := hp ⟨(R x, x - R x), hgraph x⟩
    change 0 ≤ R⟪R x, x - R x⟫ at hb
    have he := reSelf (x - R x)
    rw [inner_sub_left, Complex.sub_re] at he
    linarith only [hb, he, sq_nonneg ‖x - R x‖]
  have ho' : p.val.1 ∈ (fixed R)ᗮ := by
    intro x hx
    apply ho
    have hm := hgraph x
    rwa [mem_fixed.mp hx, sub_self] at hm
  have hu := lower_of_difference ((IsSelfAdjoint.one _).sub hs) hQ
    (sub_nonneg.mpr hk'.le) (difference_of_excludes hs hk' hex) p.val.1 ho'
  rw [sub_apply, one_apply, inner_sub_right, Complex.sub_re, reSelf] at hu
  have he : R⟪p.val.1, R p.val.1⟫ ≤ k⁻¹ * ‖p.val.1‖ ^ 2 := by linarith only [hu]
  rw [inv_mul_eq_div, le_div_iff₀ hk0, mul_comm] at he
  let z := p.val.2 + p.val.1
  have hz : R z = p.val.1 := hR p
  have hm := hpos (z - (k : ℂ) • p.val.1)
  simp only [map_sub, map_smul, hz, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, Complex.sub_re, reScale,
    ← symm hs z p.val.1, reSelf] at hm
  have hz' : R⟪z, p.val.1⟫ = R⟪p.val.1, p.val.2⟫ + ‖p.val.1‖ ^ 2 := by
    rw [reSwap]
    dsimp [z]
    rw [inner_add_right, Complex.add_re, reSelf]
  have hb : k * ‖p.val.1‖ ^ 2 ≤ R⟪z, p.val.1⟫ := by
    linarith only [hm, mul_le_mul_of_nonneg_left he hk0.le]
  rw [hz'] at hb
  dsimp [k] at hb
  linarith only [hb]

/-- The heat semigroup preserves the domain and commutes there with H.
Differentiate the same scalar matrix element on opposite sides. -/
theorem heat_maps_graph (g : Generates W H) (p : H.graph) {t : ℝ} (ht : 0 ≤ t) :
    (W.S t p.val.1, W.S t p.val.2) ∈ H.graph := by
  apply (H.adj _ _).mpr
  intro q
  let J := ((innerSL ℂ (W.S t q.val.1)).restrictScalars ℝ)
  let K := Complex.conjCLE.toContinuousLinearMap.comp
    ((innerSL ℂ (W.S t p.val.1)).restrictScalars ℝ)
  have hj := J.hasFDerivAt.comp_hasDerivWithinAt 0 (g p)
  have hk := K.hasFDerivAt.comp_hasDerivWithinAt 0 (g q)
  have he (u : ℝ) (hu : 0 ≤ u) : J (W.S u p.val.1) = K (W.S u q.val.1) := by
    change ⟪W.S t q.val.1, W.S u p.val.1⟫_ℂ =
      conj ⟪W.S t p.val.1, W.S u q.val.1⟫_ℂ
    rw [inner_conj_symm, symm (W.self t ht), symm (W.self u hu),
      ← mul_apply, ← mul_apply, ← W.add _ _ ht hu, ← W.add _ _ hu ht, add_comm t]
  have hh := hk.congr (f₁ := fun u => J (W.S u p.val.1))
    (fun u hu => he u hu) (he 0 le_rfl)
  have hz := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Ici 0 _ Set.left_mem_Ici) hh hj
  rw [map_neg, map_neg, neg_inj] at hz
  change conj ⟪W.S t p.val.1, q.val.2⟫_ℂ = ⟪W.S t q.val.1, p.val.2⟫_ℂ at hz
  rwa [inner_conj_symm, symm (W.self _ ht)] at hz


private theorem graph_decay (g : Generates W H) (p : H.graph) {d : ℝ} (hd : 0 < d)
    (hg : d ∈ H.gaps) (hh : 0 < h)
    (ho : ∀ x : E, (x, (0 : E)) ∈ H.graph → ⟪x, p.val.1⟫_ℂ = 0) :
    ‖W.S h p.val.1‖ ≤ Real.exp (-h * d) * ‖p.val.1‖ := by
  let K := Complex.reCLM.comp ((innerSL ℂ p.val.1).restrictScalars ℝ)
  let f : ℝ → ℝ := fun t => Real.exp (t*d) * K (W.S t p.val.1)
  let df : ℝ → ℝ := fun t =>
    Real.exp (t*d) * d * K (W.S t p.val.1) + Real.exp (t*d) * K (-(W.S t p.val.2))
  have hc : ContinuousOn f (Set.Icc 0 (h+h)) :=
    (show Continuous (fun t : ℝ => Real.exp (t*d)) by fun_prop).continuousOn.mul
      (K.continuous.comp_continuousOn ((W.cont _).mono Set.Icc_subset_Ici_self))
  have hdf (t : ℝ) (ht : t ∈ Set.Ico 0 (h+h)) :
      HasDerivWithinAt f (df t) (Set.Ici t) t := by
    have hwt : HasDerivAt (fun u : ℝ => Real.exp (u*d)) (Real.exp (t*d)*d) t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const d).exp
    exact hwt.hasDerivWithinAt.mul
      (K.hasFDerivAt.comp_hasDerivWithinAt t (derivative_right W H g p ht.1))
  have hb (t : ℝ) (ht : t ∈ Set.Ico 0 (h+h)) : df t ≤ 0 := by
    let u := t / 2
    have hu : 0 ≤ u := div_nonneg ht.1 zero_le_two
    let q : H.graph := ⟨(W.S u p.val.1, W.S u p.val.2), heat_maps_graph W H g p hu⟩
    have ho' (x : E) (hx : (x, (0 : E)) ∈ H.graph) : ⟪x, q.val.1⟫_ℂ = 0 := by
      change ⟪x, W.S u p.val.1⟫_ℂ = 0
      rw [← symm (W.self u hu)]
      have hfix : W.S u x = x := by
        rcases hu.eq_or_lt with hz | hu'
        · rw [← hz, W.zero, one_apply]
        · exact (fixed_iff_zero W H g hu' x).mpr hx
      rw [hfix]
      exact ho x hx
    have hb' := H.form_of_gap (nonnegative_of_generates W H g) hd hg q ho'
    change d * ‖W.S u p.val.1‖ ^ 2 ≤ R⟪W.S u p.val.1, W.S u p.val.2⟫ at hb'
    have he : W.S t = W.S u * W.S u := by rw [← W.add _ _ hu hu, show u + u = t from add_halves t]
    dsimp only [df]
    rw [map_neg]
    change Real.exp (t*d) * d * R⟪p.val.1, W.S t p.val.1⟫ +
      Real.exp (t*d) * -R⟪p.val.1, W.S t p.val.2⟫ ≤ 0
    rw [he, mul_apply, mul_apply, ← symm (W.self u hu) p.val.1,
      ← symm (W.self u hu) p.val.1, reSelf]
    linarith only [mul_le_mul_of_nonneg_left hb' (Real.exp_pos (t*d)).le]
  let B : ℝ → ℝ := fun _ => ‖p.val.1‖ ^ 2
  have h0 : f 0 ≤ B 0 := by
    simp only [f, B, W.zero, one_apply, zero_mul, Real.exp_zero, one_mul]
    exact (reSelf p.val.1).le
  have hbound := image_le_of_deriv_right_le_deriv_boundary hc hdf h0
    (show ContinuousOn B (Set.Icc 0 (h+h)) from continuousOn_const)
    (B' := fun _ => 0) (fun _ _ => hasDerivWithinAt_const _ _ _) hb
    (Set.right_mem_Icc.mpr (add_nonneg hh.le hh.le))
  change Real.exp ((h+h)*d) * R⟪p.val.1, W.S (h+h) p.val.1⟫ ≤ ‖p.val.1‖ ^ 2 at hbound
  rw [W.add _ _ hh.le hh.le, mul_apply, ← symm (W.self _ hh.le), reSelf,
    add_mul, Real.exp_add, ← sq] at hbound
  apply le_of_sq_le_sq _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  rw [mul_pow, neg_mul, Real.exp_neg, inv_pow, inv_mul_eq_div,
    le_div_iff₀ (sq_pos_of_pos (Real.exp_pos _)), mul_comm]
  exact hbound

theorem contracts_of_gap (g : Generates W H) {d : ℝ} (hd : 0 < d)
    (hg : d ∈ H.gaps) (hh : 0 < h) : Contracts (W.S h) (Real.exp (-h * d)) := by
  let Q : E →L[ℂ] E := 1 - W.S h
  have hs : IsSelfAdjoint Q := (IsSelfAdjoint.one _).sub (W.self _ hh.le)
  let A : Set E := {y | ‖W.S h y‖ ≤ Real.exp (-h * d) * ‖y‖}
  have hcl : IsClosed A :=
    isClosed_le (W.S h).continuous.norm (continuous_const.mul continuous_norm)
  have hi : (LinearMap.range Q.toLinearMap : Set E) ⊆ A := by
    rintro _ ⟨y, rfl⟩
    let F : H.graph →L[ℂ] E := (ContinuousLinearMap.fst ℂ E E).comp H.graph.subtypeL
    have hdense : DenseRange F := by
      have hh' : (LinearMap.range F).topologicalClosure = ⊤ := by
        rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
        intro x hx
        apply H.operator
        refine (H.adj 0 x).mpr fun p => ?_
        rw [inner_zero_right]
        exact (hx _ ⟨p, rfl⟩).symm
      intro x
      change x ∈ (LinearMap.range F).topologicalClosure
      rw [hh']
      exact Submodule.mem_top
    refine hdense.induction_on (p := fun z => Q z ∈ A) y (hcl.preimage Q.continuous) ?_
    intro p
    let b : H.graph := ⟨(W.S h p.val.1, W.S h p.val.2), heat_maps_graph W H g p hh.le⟩
    refine graph_decay W H g (p - b) hd hg hh ?_
    intro x hx
    change ⟪x, Q p.val.1⟫_ℂ = 0
    rw [← symm hs]
    have hQx : Q x = 0 := sub_eq_zero.mpr ((fixed_iff_zero W H g hh _).mpr hx).symm
    rw [hQx, inner_zero_left]
  intro y hy
  change y ∈ (LinearMap.ker Q.toLinearMap)ᗮ at hy
  rw [← orthRange hs, Submodule.orthogonal_orthogonal_eq_closure] at hy
  exact closure_minimal hi hcl hy

/-- Exact equivalence with the open interval excluded from the graph spectrum.
The proof of each direction works with a possibly unbounded H. -/
theorem threeTime_iff_gap {D : Set E} (hD : Dense D) (hs : 0 ≤ s) (hh : 0 < h)
    (hr : 0 < r) (hr' : r < 1) (g : Generates W H) :
    ThreeTime W D s h r ↔ -Real.log r / h ∈ H.gaps := by
  refine ⟨fun tests => (physical_gap W H hD hs hh hr hr' g tests).2, fun hg => ?_⟩
  apply (threeTime_iff_contracts W hD hs hh.le hr hr').mpr
  have hd := div_pos (neg_pos.mpr (Real.log_neg hr hr')) hh
  have hc := contracts_of_gap W H g hd hg hh
  rwa [show -h * (-Real.log r / h) = Real.log r by field_simp, Real.exp_log hr] at hc


/-- A real resolvent point excludes an entire neighborhood. -/
theorem Hamiltonian.resolvent_open {a : ℝ} (ha : (a : ℂ) ∉ H.spec) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b : ℝ, |b - a| < ε → (b : ℂ) ∉ H.spec := by
  unfold Hamiltonian.spec at ha
  simp only [Set.mem_setOf_eq, not_not] at ha
  obtain ⟨V, hL, _⟩ := ha
  let k := ‖V‖ + 1
  have hk : 0 < k := add_pos_of_nonneg_of_pos V.opNorm_nonneg zero_lt_one
  let ε := k⁻¹ / 2
  have he : 0 < ε := half_pos (inv_pos.mpr hk)
  refine ⟨ε, he, fun b hb => H.not_mem_of_lower he fun p => ?_⟩
  have hlow : k⁻¹ * ‖p.val.1‖ ≤ ‖H.shift a p‖ := by
    rw [inv_mul_eq_div, div_le_iff₀ hk, mul_comm]
    calc
      _ ≤ ‖p‖ := le_max_left _ _
      _ = ‖V (H.shift a p)‖ := congrArg norm (hL p).symm
      _ ≤ _ := (V.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hdiff : H.shift a p = H.shift b p + ((b - a : ℝ) : ℂ) • p.val.1 := by
    rw [H.shift_apply, H.shift_apply, Complex.ofReal_sub, sub_smul]
    abel
  have ht := norm_add_le (H.shift b p) (((b - a : ℝ) : ℂ) • p.val.1)
  rw [← hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs] at ht
  have hε : k⁻¹ = ε + ε := (add_halves _).symm
  rw [hε] at hlow
  linarith only [hlow, ht, mul_le_mul_of_nonneg_right hb.le (norm_nonneg p.val.1)]

/-- The physical threshold is a finite positive spectral point as soon as a
positive interval is excluded and the positive spectrum is nonempty.
It need not be an eigenvalue. -/
theorem Hamiltonian.mass_spec (hp : H.Nonnegative)
    (hne : ∃ a : ℝ, 0 < a ∧ (a : ℂ) ∈ H.spec) {d : ℝ} (_hd : 0 < d) (hg : d ∈ H.gaps) :
    d ≤ H.mass ∧ (H.mass : ℂ) ∈ H.spec ∧
    ∀ z ∈ H.spec, z = 0 ∨ (z.re : ℂ) = z ∧ H.mass ≤ z.re := by
  have hupper (a : ℝ) (ha : 0 < a) (h : (a : ℂ) ∈ H.spec) : a ∈ upperBounds H.gaps :=
    fun _ h' => le_of_not_gt (fun hl => h' a ha hl h)
  obtain ⟨a, ha, hasp⟩ := hne
  have hb : BddAbove H.gaps := ⟨a, hupper a ha hasp⟩
  have hle : d ≤ H.mass := le_csSup hb hg
  have hmin (b : ℝ) (hb' : 0 < b) (h : (b : ℂ) ∈ H.spec) : H.mass ≤ b :=
    csSup_le (show H.gaps.Nonempty from ⟨d, hg⟩) (hupper b hb' h)
  refine ⟨hle, ?_, ?_⟩
  · by_contra hn
    obtain ⟨ε, he, hε⟩ := H.resolvent_open hn
    have hgap : H.mass + ε ∈ H.gaps := by
      intro b hb' hb'' hbs
      have hl := hmin b hb' hbs
      exact hε b (by rw [abs_of_nonneg (sub_nonneg.mpr hl)]; linarith) hbs
    exact (not_le_of_gt (lt_add_of_pos_right H.mass he)) (le_csSup hb hgap)
  · intro z hz
    have he := H.real_of_mem hz
    have hreal : (z.re : ℂ) ∈ H.spec := by rwa [he]
    rcases lt_trichotomy z.re 0 with hl | heq | hg'
    · exact (H.no_negative hp hl hreal).elim
    · left
      simpa only [heq, Complex.ofReal_zero] using he.symm
    · exact Or.inr ⟨he, hmin _ hg' hreal⟩

/-- Physical implication of the three-time condition. A nonconstant orbit
supplies nontriviality at finite energy. A one-dimensional vacuum still has to
be established separately. -/
theorem physical_mass {D : Set E} (hD : Dense D) (hs : 0 ≤ s) (hh : 0 < h)
    (hr : 0 < r) (hr' : r < 1) (g : Generates W H) (tests : ThreeTime W D s h r)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hne : W.S t x ≠ x) :
    0 < -Real.log r / h ∧ -Real.log r / h ≤ H.mass ∧ (H.mass : ℂ) ∈ H.spec ∧
    ∀ z ∈ H.spec, z = 0 ∨ (z.re : ℂ) = z ∧ H.mass ≤ z.re := by
  obtain ⟨hd, hg⟩ := physical_gap W H hD hs hh hr hr' g tests
  have hp := nonnegative_of_generates W H g
  exact ⟨hd, H.mass_spec hp (positive_spectrum_of_nonconstant W H hp g ht hne) hd hg⟩


/-- A normalized simple zero eigenspace. The polynomial by itself would
annihilate every fixed vector, even if there were several independent vacua. -/
def Hamiltonian.SimpleVacuum (Ω : E) : Prop :=
  ‖Ω‖ = 1 ∧ ∀ x : E, (x, (0 : E)) ∈ H.graph ↔ ∃ c : ℂ, x = c • Ω

/-- Under the separate simple-vacuum hypothesis the norm bound is on
precisely the physical vacuum complement. -/
theorem vacuum_contraction {D : Set E} (hD : Dense D) (hs : 0 ≤ s) (hh : 0 < h)
    (hr : 0 < r) (hr' : r < 1) (g : Generates W H) (tests : ThreeTime W D s h r)
    {Ω : E} (hΩ : H.SimpleVacuum Ω) :
    (0 : ℂ) ∈ H.spec ∧ W.S h Ω = Ω ∧
      ∀ x : E, ⟪Ω, x⟫_ℂ = 0 → ‖W.S h x‖ ≤ r * ‖x‖ := by
  have hΩ' := (hΩ.2 Ω).mpr ⟨1, (one_smul _ Ω).symm⟩
  refine ⟨?_, (fixed_iff_zero W H g hh Ω).mpr hΩ', ?_⟩
  · intro hres
    obtain ⟨R, hL, _⟩ := hres
    let p : H.graph := ⟨(Ω, 0), hΩ'⟩
    have he : H.shift 0 p = 0 := by
      change (0 : E) - (0 : ℂ) • Ω = 0
      rw [zero_smul, sub_zero]
    have hz : p = 0 := hL.injective (he.trans (map_zero (H.shift 0)).symm)
    have hz' : Ω = 0 := congrArg (fun q : H.graph => q.val.1) hz
    have hm := hΩ.1
    rw [hz', norm_zero] at hm
    exact zero_ne_one hm
  · intro x hx
    apply (threeTime_iff_contracts W hD hs hh.le hr hr').mp tests x
    intro z hz
    obtain ⟨c, rfl⟩ := (hΩ.2 z).mp ((fixed_iff_zero W H g hh _).mp (mem_fixed.mp hz))
    rw [inner_smul_left, hx, mul_zero]


#print axioms tests_iff_contracts
#print axioms tests_iff_excludes
#print axioms threeTime_iff_contracts
#print axioms threeTime_iff_excludes
#print axioms Hamiltonian.not_mem_of_lower
#print axioms semigroup_residual
#print axioms physical_gap


#print axioms Hamiltonian.positive_spectrum
#print axioms positive_spectrum_of_nonconstant
#print axioms nonnegative_of_generates
#print axioms fixed_iff_zero


#print axioms Hamiltonian.form_of_gap
#print axioms heat_maps_graph
#print axioms contracts_of_gap
#print axioms threeTime_iff_gap


#print axioms Hamiltonian.real_of_mem
#print axioms Hamiltonian.mass_spec
#print axioms physical_mass


#print axioms vacuum_contraction


end
end YangMills.Transfer
