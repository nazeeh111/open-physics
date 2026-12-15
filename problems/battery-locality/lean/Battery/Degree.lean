import Battery.Flags
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The compressed numerator has degree at most twice the number of
sites in a charging term, with no bound on the number of flags. -/

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Battery.Flags

variable {J : Type*} [DecidableEq J]

private def factor (s y : ℝ) (a : ℂ) : Polynomial ℂ :=
  C (s : ℂ) * (1 + C a * X * C ((y : ℂ)⁻¹)) * C ((2 : ℂ)⁻¹)

private theorem factor_degree (s y : ℝ) (a : ℂ) :
    (factor s y a).natDegree ≤ 1 := by
  unfold factor
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, Nat.add_zero]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, Nat.zero_add]
  apply natDegree_add_le_of_degree_le (by simp)
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, Nat.add_zero]
  exact natDegree_mul_le.trans (by simp)

omit [DecidableEq J] in
private theorem factors_degree (s : J → ℝ) (y : ℝ) (a : ℂ) (M : Finset J) :
    (∏ j ∈ M, factor (s j) y a).natDegree ≤ M.card := by
  refine (natDegree_prod_le M _).trans ?_
  simpa using Finset.sum_le_sum (s := M) (fun j _ => factor_degree (s j) y a)

def numPoly (s : J → ℝ) (y : ℝ) (A M N : Finset J) : Polynomial ℂ :=
  if M \ A = N \ A then
    (∏ j ∈ M ∩ A, factor (s j) y (-Complex.I)) *
      ∏ j ∈ N ∩ A, factor (s j) y Complex.I
  else 0

theorem eval_numPoly (s : J → ℝ) (y : ℝ) (A M N : Finset J) (z : ℂ) :
    (numPoly s y A M N).eval z = numerator s y z A M N := by
  unfold numPoly numerator
  split
  · simp [factor, eval_prod, v, u, div_eq_mul_inv, sub_eq_add_neg]
  · rw [eval_zero]

theorem numPoly_degree (s : J → ℝ) (y : ℝ) (A M N : Finset J) {q : ℕ}
    (hM : (M ∩ A).card ≤ q) (hN : (N ∩ A).card ≤ q) :
    (numPoly s y A M N).natDegree ≤ 2*q := by
  unfold numPoly
  split
  · rw [two_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add
      ((factors_degree _ _ _ _).trans hM) ((factors_degree _ _ _ _).trans hN))
  · simp

section Compression
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
variable {T : Type*}

def clearedBlock (L : Finset (Finset J)) (s : J → ℝ) (d : Finset J → ℝ)
    (P : Finset J → B) (y : ℝ) (z : ℂ) (A : Finset J) (X₀ : B) : B :=
  ∑ M ∈ L, ∑ N ∈ L, ((gram s d M N : ℂ) * numerator s y z A M N) • (P M * X₀ * P N)

def compressed (L : Finset (Finset J)) (s : J → ℝ) (d : Finset J → ℝ)
    (P : Finset J → B) (D : B) (y : ℝ) (S : Finset T) (A : T → Finset J) (V : T → B)
    (z : ℂ) : B :=
  D * (∑ i ∈ S, block L s d P y z (A i) (V i)) * D

def cleared (L : Finset (Finset J)) (s : J → ℝ) (d : Finset J → ℝ)
    (P : Finset J → B) (D : B) (y : ℝ) (S : Finset T) (A : T → Finset J) (V : T → B)
    (z : ℂ) : B :=
  D * (∑ i ∈ S, clearedBlock L s d P y z (A i) (V i)) * D

theorem poly_cleared (L : Finset (Finset J)) (s : J → ℝ) (d : Finset J → ℝ)
    (P : Finset J → B) (D : B) (y : ℝ) (S : Finset T) (A : T → Finset J) (V : T → B)
    {q : ℕ} (h : ∀ i ∈ S, ∀ M ∈ L, (M ∩ A i).card ≤ q)
    (f : B →L[ℂ] ℂ) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ 2*q ∧
      ∀ z, f (cleared L s d P D y S A V z) = p.eval z := by
  let p := fun i M N => C ((gram s d M N : ℂ) * f (D * (P M * V i * P N) * D)) *
    numPoly s y (A i) M N
  refine ⟨∑ i ∈ S, ∑ M ∈ L, ∑ N ∈ L, p i M N, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    refine natDegree_sum_le_of_forall_le _ _ fun M hM => ?_
    refine natDegree_sum_le_of_forall_le _ _ fun N hN => ?_
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, Nat.zero_add]
    exact numPoly_degree _ _ _ _ _ (h i hi M hM) (h i hi N hN)
  · intro z
    simp only [cleared, clearedBlock, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc, map_sum, map_smul, smul_eq_mul, eval_finset_sum, p, eval_mul, eval_C,
      eval_numPoly]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun M _ => ?_
    refine Finset.sum_congr rfl fun N _ => ?_
    ring

end Compression
end Battery.Flags

end

/-! Real-axis diagonalization. A binary word K records the flags in the
kernel of their respective rank-one projections. The surviving charge
components are exactly those whose touched labels avoid K. -/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Battery.Flags

section One

/-- The two row vectors are (1,u) and (−conj u,1), divided by the same norm. -/
def plus (a : ℂ) (b : Prop) [Decidable b] : ℂ :=
  (if b then a else 1) / Real.sqrt (1 + ‖a‖^2)

def minus (a : ℂ) (b : Prop) [Decidable b] : ℂ :=
  (if b then 1 else -conj a) / Real.sqrt (1 + ‖a‖^2)

private lemma normalization (a : ℂ) :
    (Real.sqrt (1 + ‖a‖^2) : ℂ) * (Real.sqrt (1 + ‖a‖^2) : ℂ) = 1 + a * conj a := by
  rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity), Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  push_cast
  rfl

lemma plus_product (a : ℂ) (b c : Prop) [Decidable b] [Decidable c] :
    conj (plus a b) * plus a c =
    (if b then conj a else 1) * (if c then a else 1) / (1 + a * conj a) := by
  simp only [plus, map_div₀, apply_ite (conj : ℂ → ℂ), map_one, Complex.conj_ofReal,
    div_mul_div_comm, normalization]

lemma minus_product (a : ℂ) (b c : Prop) [Decidable b] [Decidable c] :
    conj (minus a b) * minus a c =
    (if b then 1 else -a) * (if c then 1 else -conj a) / (1 + a * conj a) := by
  simp only [minus, map_div₀, apply_ite (conj : ℂ → ℂ), map_one, Complex.conj_ofReal,
    map_neg, starRingEnd_self_apply, div_mul_div_comm, normalization]

lemma binary_identity (a : ℂ) (b c : Prop) [Decidable b] [Decidable c] :
    conj (minus a b) * minus a c + conj (plus a b) * plus a c =
      if b ↔ c then 1 else 0 := by
  have hn : (1:ℂ) + a * conj a ≠ 0 := by
    rw [← normalization]
    have hs : 0 < Real.sqrt (1 + ‖a‖^2) := by positivity
    exact mul_ne_zero (by exact_mod_cast hs.ne') (by exact_mod_cast hs.ne')
  rw [minus_product, plus_product, ← add_div]
  by_cases hb : b <;> by_cases hc : c <;> simp [hb, hc, mul_comm (conj a) a, add_comm, hn]

end One

variable {J : Type*} [DecidableEq J]

omit [DecidableEq J] in
lemma real_v (s : J → ℝ) (y x : ℝ) (j : J) :
    v s y x j = conj (u s y x j) := by
  have h : conj (2 : ℂ) = 2 := by rw [← one_add_one_eq_two, map_add, map_one]
  simp [u, v, sub_eq_add_neg, neg_div, h]

/-- Amplitude of a flag eigenbasis vector K against an occupied set M. -/
def eigen (T : Finset J) (a : J → ℂ) (K M : Finset J) : ℂ :=
  (∏ j ∈ K, minus (a j) (j ∈ M)) * ∏ j ∈ T \ K, plus (a j) (j ∈ M)

def localEntry (a : J → ℂ) (A M N : Finset J) (j : J) : ℂ :=
  if j ∈ A then conj (plus (a j) (j ∈ M)) * plus (a j) (j ∈ N)
  else if j ∈ M ↔ j ∈ N then 1 else 0

theorem eigen_sum (T : Finset J) (a : J → ℂ) (A M N : Finset J) :
    (∏ j ∈ T, localEntry a A M N j) =
      ∑ K ∈ T.powerset, if Disjoint K A then conj (eigen T a K M) * eigen T a K N else 0 := by
  let p := fun j => if j ∈ A then (0:ℂ) else
    conj (minus (a j) (j ∈ M)) * minus (a j) (j ∈ N)
  let r := fun j => conj (plus (a j) (j ∈ M)) * plus (a j) (j ∈ N)
  have ht : (∏ j ∈ T, localEntry a A M N j) = ∏ j ∈ T, (p j + r j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ A
    · simp [p, r, localEntry, hj]
    · simp only [p, r, localEntry, if_neg hj, binary_identity]
  rw [ht, Finset.prod_add]
  refine Finset.sum_congr rfl fun K _ => ?_
  split
  · rename_i hd
    have hkp : (∏ j ∈ K, p j) =
      ∏ j ∈ K, conj (minus (a j) (j ∈ M)) * minus (a j) (j ∈ N) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      exact if_neg (Finset.disjoint_left.mp hd hj)
    rw [hkp]
    simp only [r, eigen, map_mul, map_prod, prod_mul_distrib]
    ring
  · rename_i hn
    obtain ⟨j, hj, hA⟩ := Finset.not_disjoint_iff.mp hn
    have hz : p j = 0 := if_pos hA
    rw [Finset.prod_eq_zero hj hz, zero_mul]

lemma product_inside (s : J → ℝ) (y x : ℝ) (A M N : Finset J) :
    (∏ j ∈ A, localEntry (u s y x) A M N j) =
      ((∏ j ∈ M ∩ A, v s y x j) * ∏ j ∈ N ∩ A, u s y x j) / den s y x A := by
  have h : (∏ j ∈ A, localEntry (u s y x) A M N j) = ∏ j ∈ A,
      (if j ∈ M then v s y x j else 1) * (if j ∈ N then u s y x j else 1) /
      (1 + u s y x j * v s y x j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [localEntry, if_pos hj, plus_product, real_v]
  rw [h, Finset.prod_div_distrib, prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem,
      inter_comm A M, inter_comm A N]
  rfl

lemma product_outside (T : Finset J) (a : J → ℂ) (A M N : Finset J)
    (hM : M ⊆ T) (hN : N ⊆ T) :
    (∏ j ∈ T \ A, localEntry a A M N j) = if M \ A = N \ A then 1 else 0 := by
  by_cases he : M \ A = N \ A
  · rw [if_pos he]
    refine Finset.prod_eq_one fun j hj => ?_
    have h := (Finset.mem_sdiff.mp hj).2
    have hiff : j ∈ M ↔ j ∈ N := by
      simpa only [mem_sdiff, h, not_false_eq_true, and_true] using
        (show j ∈ M \ A ↔ j ∈ N \ A by rw [he])
    simp only [localEntry, if_neg h, if_pos hiff]
  · rw [if_neg he]
    have hex : ∃ j ∈ T \ A, ¬(j ∈ M ↔ j ∈ N) := by
      apply Classical.byContradiction
      intro hn
      apply he
      ext j
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨hm, ha⟩
        exact ⟨(not_not.mp (fun h => hn ⟨j, mem_sdiff.mpr ⟨hM hm, ha⟩, h⟩) :
          j ∈ M ↔ j ∈ N).mp hm, ha⟩
      · rintro ⟨hn', ha⟩
        exact ⟨(not_not.mp (fun h => hn ⟨j, mem_sdiff.mpr ⟨hN hn', ha⟩, h⟩) :
          j ∈ M ↔ j ∈ N).mpr hn', ha⟩
    obtain ⟨j, hj, hiff⟩ := hex
    exact Finset.prod_eq_zero hj (by rw [localEntry, if_neg (mem_sdiff.mp hj).2, if_neg hiff])

theorem real_entry (T : Finset J) (s : J → ℝ) (y x : ℝ) (A M N : Finset J)
    (hA : A ⊆ T) (hM : M ⊆ T) (hN : N ⊆ T) :
    entry s y x A M N =
      ∑ K ∈ T.powerset, if Disjoint K A then
        conj (eigen T (u s y x) K M) * eigen T (u s y x) K N else 0 := by
  rw [← eigen_sum, ← prod_sdiff hA, product_outside T _ _ _ _ hM hN,
    product_inside, entry, numerator]
  split <;> simp

end Battery.Flags

end

/-! Denominators of the flag projections on the closed complex disk. -/
noncomputable section
open Finset
namespace Battery.Flags

variable {J : Type*}

def denominator (s : J → ℝ) (y : ℝ) (z : ℂ) (j : J) : ℂ :=
  1 + u s y z j * v s y z j

lemma denominator_eq (s : J → ℝ) {y : ℝ} (hy : 0 < y) (z : ℂ) (j : J) :
    denominator s y z j - 1 =
      (((s j)^2 / (4*y^2) : ℝ) : ℂ) * ((y:ℂ)^2 + z^2) := by
  unfold denominator u v
  have h : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma one_flag (s : J → ℝ) {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1/2)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (j : J) :
    ‖denominator s y z j - 1‖ ≤ (s j)^2 * (5 / (16*y^2)) := by
  rw [denominator_eq s hy, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (s j)^2 / (4*y^2))]
  have hnorm : ‖(y:ℂ)^2 + z^2‖ ≤ 5/4 := by
    apply (norm_add_le _ _).trans
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
    nlinarith [norm_nonneg z]
  calc
    _ ≤ (s j)^2 / (4*y^2) * (5/4) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by ring

lemma forward_load (s : J → ℝ) {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1/2)
    {z : ℂ} (hz : ‖z‖ ≤ 1) {S : Finset J} (hs : ∑ j ∈ S, (s j)^2 ≤ y^2) :
    ∑ j ∈ S, ‖denominator s y z j - 1‖ ≤ 5/16 := by
  refine (sum_le_sum (s := S) (fun j _ => one_flag s hy hy' hz j)).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 5 / (16*y^2))).trans_eq ?_
  field_simp
  ring

lemma point_lower {a : ℂ} (ha : ‖a - 1‖ ≤ 5/16) : 11/16 ≤ ‖a‖ := by
  have h := norm_sub_norm_le (1:ℂ) a
  rw [norm_one, norm_sub_rev] at h
  linarith

lemma inverse_load (s : J → ℝ) {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1/2)
    {z : ℂ} (hz : ‖z‖ ≤ 1) {S : Finset J} (hs : ∑ j ∈ S, (s j)^2 ≤ y^2) :
    ∑ j ∈ S, ‖(denominator s y z j)⁻¹ - 1‖ ≤ 5/11 := by
  have h := forward_load s hy hy' hz hs
  calc
    _ ≤ ∑ j ∈ S, ‖denominator s y z j - 1‖ / (11/16) := by
      refine sum_le_sum fun j hj => ?_
      let a := denominator s y z j
      have hl : 11/16 ≤ ‖a‖ := point_lower
        ((Finset.single_le_sum (fun i _ => norm_nonneg (denominator s y z i - 1)) hj).trans h)
      have ha : a ≠ 0 := norm_pos_iff.mp (by linarith)
      change ‖a⁻¹ - 1‖ ≤ ‖a - 1‖ / (11/16)
      have he : a⁻¹ - 1 = (1 - a) / a := by field_simp
      rw [he, norm_div, norm_sub_rev]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hl
    _ ≤ _ := by
      rw [← Finset.sum_div]
      linarith

lemma denominator_ne_zero (s : J → ℝ) {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1/2)
    {z : ℂ} (hz : ‖z‖ ≤ 1) {S : Finset J} (hs : ∑ j ∈ S, (s j)^2 ≤ y^2)
    {j : J} (hj : j ∈ S) : denominator s y z j ≠ 0 := by
  have h := forward_load s hy hy' hz hs
  exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 11/16) (point_lower
    ((Finset.single_le_sum (fun i _ => norm_nonneg (denominator s y z i - 1)) hj).trans h)))

end Battery.Flags

end

/-! Finite Gram vectors for the interval kernel, and the contraction obtained
by summing a family of compressions. No measure-space completion is needed. -/
noncomputable section
open Finset
open scoped ComplexConjugate InnerProductSpace
namespace Battery.Flags

theorem intervals {I : Type*} (L : Finset I) (d : I → ℝ)
    (hd : ∀ x ∈ L, 0 ≤ d x) :
    ∃ n : ℕ, ∃ v : Fin n → I → ℝ, ∀ x ∈ L, ∀ y ∈ L,
      (∑ r, v r x * v r y) = min (d x) (d y) := by
  classical
  induction L using Finset.strongInductionOn generalizing d with
  | _ L ih =>
    by_cases ne : L.Nonempty
    · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image L d ne
      let e := fun i => d i - d a
      have he : ∀ x ∈ L.erase a, 0 ≤ e x := fun x hx =>
        sub_nonneg.mpr (hmin x (Finset.mem_of_mem_erase hx))
      obtain ⟨n, b, hb⟩ := ih _ (Finset.erase_ssubset ha) e he
      let c : Fin n → I → ℝ := fun r i => if i = a then 0 else b r i
      refine ⟨n+1, Fin.cons (fun _ => Real.sqrt (d a)) c, ?_⟩
      intro x hx y hy
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← sq, Real.sq_sqrt (hd a ha)]
      by_cases hxa : x = a
      · subst x
        simp [c, min_eq_left (hmin y hy)]
      by_cases hya : y = a
      · subst y
        simp [c, min_eq_right (hmin x hx)]
      simp only [c, if_neg hxa, if_neg hya]
      rw [hb x (mem_erase.mpr ⟨hxa, hx⟩) y (mem_erase.mpr ⟨hya, hy⟩)]
      unfold e
      rcases le_total (d x) (d y) with h | h
      · rw [min_eq_left (sub_le_sub_right h _), min_eq_left h]
        ring
      · rw [min_eq_right (sub_le_sub_right h _), min_eq_right h]
        ring
    · exact ⟨0, fun _ _ => 0, fun x hx => (ne ⟨x,hx⟩).elim⟩

theorem gram_vectors {J : Type*} (L : Finset (Finset J)) (s : J → ℝ)
    (d : Finset J → ℝ) (hd : ∀ x ∈ L, 0 ≤ d x) :
    ∃ n : ℕ, ∃ g : Fin n → Finset J → ℂ, ∀ M ∈ L, ∀ N ∈ L,
      (∑ r, conj (g r M) * g r N) = (gram s d M N : ℂ) := by
  obtain ⟨n, b, hb⟩ := intervals L d hd
  refine ⟨n, fun i M => ((b i M * amp s M : ℝ) : ℂ), ?_⟩
  intro M hM N hN
  rw [gram, ← hb M hM N hN, Finset.sum_mul, Finset.sum_mul, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  ring

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E
local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

private lemma sum_inner {I : Type*} (U : Finset I) (W A : I → Op) (x y : E) :
    ⟪x, (∑ i ∈ U, star (W i) * A i * W i) y⟫ =
    ∑ i ∈ U, ⟪W i x, A i (W i y)⟫ := by
  rw [ContinuousLinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪x, ContinuousLinearMap.adjoint (W i) (A i (W i y))⟫ = _
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

private lemma sum_norms {I : Type*} (U : Finset I) (W : I → Op)
    (h : ∑ i ∈ U, star (W i) * W i = 1) (x : E) :
    ∑ i ∈ U, ‖W i x‖^2 = ‖x‖^2 := by
  have h' := sum_inner U W (fun _ => 1) x x
  simp only [mul_one, h, ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K] at h'
  exact_mod_cast h'.symm

/-- The operator norm of a unital sum of compressions is bounded by
the maximum norm of its arguments, including for non-Hermitian inputs. -/
theorem compression_norm {I : Type*} (U : Finset I) (W A : I → Op)
    (h : ∑ i ∈ U, star (W i) * W i = 1)
    {K : ℝ} (hk : 0 ≤ K) (ha : ∀ i ∈ U, ‖A i‖ ≤ K) :
    ‖∑ i ∈ U, star (W i) * A i * W i‖ ≤ K := by
  let T : Op := ∑ i ∈ U, star (W i) * A i * W i
  have bound (x y : E) : ‖⟪x, T y⟫‖ ≤ K * (‖x‖ * ‖y‖) := by
    unfold T
    rw [sum_inner]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ U, K * (‖W i x‖ * ‖W i y‖) := by
        refine Finset.sum_le_sum fun i hi => ?_
        refine (norm_inner_le_norm _ _).trans ?_
        have h1 := (A i).le_of_opNorm_le (ha i hi) (W i y)
        exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg (W i x))).trans_eq (by ring)
      _ = K * (∑ i ∈ U, ‖W i x‖ * ‖W i y‖) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hk
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow, ← sum_norms U W h x, ← sum_norms U W h y]
        exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro y
  change ‖T y‖ ≤ K * ‖y‖
  by_cases hy : T y = 0
  · rw [hy, norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hy)
  have h2 := bound (T y) y
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg
    (norm_nonneg _)] at h2
  nlinarith only [h2]

end Operators
end Battery.Flags

end

/-! The flag map is a sum of compressions of retained charge components.
Every matrix identity below uses the finite sum defining the map. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Battery.Flags

variable {J : Type*} [DecidableEq J]

/-- The Kraus coefficients depend on the real argument and the flag eigenvector.
They do not depend on the operator being charged. -/
def row {n : ℕ} (T : Finset J) (a : J → ℂ) (g : Fin n → Finset J → ℂ)
    (l : Fin n × Finset J) (M : Finset J) : ℂ :=
  g l.1 M * eigen T a l.2 M

lemma weights_identity (T L : Finset J) (s : J → ℝ) (d : Finset J → ℝ)
    (y x : ℝ) {n : ℕ} (g : Fin n → Finset J → ℂ) (M N : Finset J)
    (hL : L ⊆ T) (hM : M ⊆ T) (hN : N ⊆ T)
    (hg : (∑ r, conj (g r M) * g r N) = (gram s d M N : ℂ)) :
    (gram s d M N : ℂ) * entry s y x L M N =
    ∑ l ∈ (Finset.univ : Finset (Fin n)) ×ˢ T.powerset, if Disjoint l.2 L then
      conj (row T (u s y x) g l M) * row T (u s y x) g l N else 0 := by
  rw [← hg, real_entry T s y x L M N hL hM hN, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  by_cases h : Disjoint K L
  · simp only [h, if_true, row, map_mul]
    ring
  · simp [h]

variable {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]

def kraus (L : Finset (Finset J)) (P : Finset J → B) (D : B)
    (w : Finset J → ℂ) : B := ∑ M ∈ L, w M • (P M * D)

omit [DecidableEq J] in
theorem expand_kraus (L : Finset (Finset J)) (P : Finset J → B) (D X : B)
    (hP : ∀ M ∈ L, IsSelfAdjoint (P M)) (hD : IsSelfAdjoint D) (w : Finset J → ℂ) :
    star (kraus L P D w) * X * kraus L P D w =
      ∑ M ∈ L, ∑ N ∈ L, (conj (w M) * w N) • (D * (P M * X * P N) * D) := by
  unfold kraus
  rw [star_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [star_smul, star_mul, hD.star_eq, (hP M hM).star_eq, Complex.star_def]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  rw [mul_comm (w N)]

theorem real_block (L : Finset (Finset J)) (T : Finset J)
    (s : J → ℝ) (d : Finset J → ℝ) (P : Finset J → B) (D : B)
    (y x : ℝ) {n : ℕ} (g : Fin n → Finset J → ℂ)
    (hT : ∀ M ∈ L, M ⊆ T)
    (hg : ∀ M ∈ L, ∀ N ∈ L, (∑ r, conj (g r M) * g r N) = (gram s d M N : ℂ))
    (hP : ∀ M ∈ L, IsSelfAdjoint (P M)) (hD : IsSelfAdjoint D)
    (A : Finset J) (hA : A ⊆ T) (X : B) :
    D * block L s d P y x A X * D =
      ∑ l ∈ (Finset.univ : Finset (Fin n)) ×ˢ T.powerset,
        star (kraus L P D (row T (u s y x) g l)) *
        (if Disjoint l.2 A then X else 0) * kraus L P D (row T (u s y x) g l) := by
  simp only [block, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    expand_kraus L P D _ hP hD]
  conv_rhs =>
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M hM => ?_
  conv_rhs =>
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun N hN => ?_
  rw [weights_identity T A s d y x g M N hA (hT M hM) (hT N hN) (hg M hM N hN),
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  split <;> simp

omit [StarRing B] [StarModule ℂ B] in
lemma empty_block (L : Finset (Finset J)) (s : J → ℝ) (d : Finset J → ℝ)
    (P : Finset J → B) (hp : ∀ M ∈ L, P M * P M = P M)
    (y : ℝ) (z : ℂ) : block L s d P y z ∅ 1 = resolution L s d P := by
  unfold block resolution
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [Finset.sum_eq_single_of_mem M hM]
  · simp [entry, numerator, den, gram, weight, pow_two, hp M hM, mul_assoc]
  · intro N _ hn
    simp [entry, numerator, Ne.symm hn]

/-- Unitality uses the positive representation, with no condition on any charger. -/
theorem kraus_unit (L : Finset (Finset J)) (T : Finset J)
    (s : J → ℝ) (d : Finset J → ℝ) (P : Finset J → B) (D : B)
    (y x : ℝ) {n : ℕ} (g : Fin n → Finset J → ℂ)
    (hT : ∀ M ∈ L, M ⊆ T)
    (hg : ∀ M ∈ L, ∀ N ∈ L, (∑ r, conj (g r M) * g r N) = (gram s d M N : ℂ))
    (hP : ∀ M ∈ L, IsSelfAdjoint (P M)) (hD : IsSelfAdjoint D)
    (hp : ∀ M ∈ L, P M * P M = P M)
    (hu : D * resolution L s d P * D = 1) :
    ∑ l ∈ (Finset.univ : Finset (Fin n)) ×ˢ T.powerset,
      star (kraus L P D (row T (u s y x) g l)) * kraus L P D (row T (u s y x) g l) = 1 := by
  have h := (real_block L T s d P D y x g hT hg hP hD ∅ (empty_subset _) 1).symm
  rw [empty_block L s d P hp, hu] at h
  simpa using h

section Retained
variable {ι β : Type*} [DecidableEq ι] [Fintype ι]

def touched (T : Finset J) (U : J → Finset ι) (Y : Finset ι) :=
  T.filter fun j => ¬ Disjoint Y (U j)

def keep (K : Finset J) (U : J → Finset ι) : Finset ι :=
  Finset.univ \ K.biUnion U

omit [DecidableEq J] in
lemma disjoint_iff_keep (T : Finset J) (U : J → Finset ι) (Y : Finset ι)
    {K : Finset J} (h : K ⊆ T) :
    Disjoint K (touched T U Y) ↔ Y ⊆ keep K U := by
  simp only [Finset.disjoint_left, touched, Finset.mem_filter, keep,
    Finset.subset_iff, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · intro hh i hi he
    obtain ⟨j,hj,hij⟩ := he
    exact hh hj ⟨h hj, fun h' => h' hi hij⟩
  · intro hh j hj he
    exact he.2 (fun i hi hij => hh hi ⟨j,hj,hij⟩)

def retained (S : Finset β) (Y : β → Finset ι) (V : β → B) (A : Finset ι) :=
  ∑ i ∈ S with Y i ⊆ A, V i

theorem real_sum (L : Finset (Finset J)) (T : Finset J)
    (s : J → ℝ) (d : Finset J → ℝ) (P : Finset J → B) (D : B)
    (y x : ℝ) {n : ℕ} (g : Fin n → Finset J → ℂ)
    (hT : ∀ M ∈ L, M ⊆ T)
    (hg : ∀ M ∈ L, ∀ N ∈ L, (∑ r, conj (g r M) * g r N) = (gram s d M N : ℂ))
    (hP : ∀ M ∈ L, IsSelfAdjoint (P M)) (hD : IsSelfAdjoint D)
    (U : J → Finset ι) (S : Finset β) (Y : β → Finset ι) (V : β → B) :
    (∑ i ∈ S, D * block L s d P y x (touched T U (Y i)) (V i) * D) =
      ∑ l ∈ (Finset.univ : Finset (Fin n)) ×ˢ T.powerset,
        star (kraus L P D (row T (u s y x) g l)) *
        retained S Y V (keep l.2 U) * kraus L P D (row T (u s y x) g l) := by
  simp_rw [fun i => real_block L T s d P D y x g hT hg hP hD (touched T U (Y i))
    (filter_subset _ _) (V i)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hk := Finset.mem_powerset.mp (Finset.mem_product.mp hl).2
  simp only [retained, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul,
    disjoint_iff_keep T U _ hk]

theorem real_selfAdjoint (L : Finset (Finset J)) (T : Finset J)
    (s : J → ℝ) (d : Finset J → ℝ) (P : Finset J → B) (D : B)
    (y x : ℝ) (hT : ∀ M ∈ L, M ⊆ T) (hd : ∀ M ∈ L, 0 ≤ d M)
    (hP : ∀ M ∈ L, IsSelfAdjoint (P M)) (hD : IsSelfAdjoint D)
    (U : J → Finset ι) (S : Finset β) (Y : β → Finset ι) (V : β → B)
    (hv : ∀ i ∈ S, IsSelfAdjoint (V i)) :
    IsSelfAdjoint (∑ i ∈ S, D * block L s d P y x (touched T U (Y i)) (V i) * D) := by
  obtain ⟨n,g,hg⟩ := gram_vectors L s d hd
  rw [real_sum L T s d P D y x g hT hg hP hD U S Y V]
  unfold IsSelfAdjoint
  rw [star_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hh : IsSelfAdjoint (retained S Y V (keep l.2 U)) := by
    unfold retained IsSelfAdjoint
    rw [star_sum]
    exact Finset.sum_congr rfl fun i hi => (hv i (Finset.mem_filter.mp hi).1).star_eq
  rw [star_mul, star_mul, star_star, hh.star_eq, mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem real_contraction (L : Finset (Finset J)) (T : Finset J)
    (s : J → ℝ) (d : Finset J → ℝ) (P : Finset J → (E →L[ℂ] E)) (D : E →L[ℂ] E)
    (y x : ℝ) (hT : ∀ M ∈ L, M ⊆ T) (hd : ∀ M ∈ L, 0 ≤ d M)
    (hP : ∀ M ∈ L, IsSelfAdjoint (P M)) (hD : IsSelfAdjoint D)
    (hp : ∀ M ∈ L, P M * P M = P M)
    (hu : D * resolution L s d P * D = 1)
    (U : J → Finset ι) (S : Finset β) (Y : β → Finset ι) (V : β → E →L[ℂ] E)
    {K : ℝ} (hk : 0 ≤ K) (hv : ∀ A, ‖retained S Y V A‖ ≤ K) :
    ‖∑ i ∈ S, D * block L s d P y x (touched T U (Y i)) (V i) * D‖ ≤ K := by
  obtain ⟨n,g,hg⟩ := gram_vectors L s d hd
  rw [real_sum L T s d P D y x g hT hg hP hD U S Y V]
  exact compression_norm _ _ _ (kraus_unit L T s d P D y x g hT hg hP hD hp hu)
    hk (fun _ _ => hv _)

end Retained
end Battery.Flags

end
