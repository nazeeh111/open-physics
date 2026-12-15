import Battery.PositiveExpansion
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Battery.PositiveConnected
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A geometric majorant at t = 1/(128k)

The length index n is shifted by one.  Only nonempty words enter the activities.
-/

noncomputable section
open Finset
open scoped Classical
namespace Battery.Positive

/-- Taylor coefficient at length m for the normalized interaction. -/
def coeff (k : ℝ) (m : ℕ) : ℝ := (1 / (128 * k)) ^ m / m.factorial

/-- A majorant for the total weighted load through a site at length n+1. -/
def geom (k : ℝ) (n : ℕ) : ℝ := ((9 : ℝ) / 128) ^ (n + 1) / k

theorem coeff_nonneg {k : ℝ} (hk : 0 < k) (m : ℕ) : 0 ≤ coeff k m := by
  unfold coeff
  positivity

theorem geom_hasSum (k : ℝ) : HasSum (geom k) (((9 : ℝ) / 119) / k) := by
  have h := ((hasSum_geometric_of_lt_one (r := (9 : ℝ) / 128)
    (by norm_num) (by norm_num)).mul_right (9 / 128)).div_const k
  convert h using 1
  congr 1
  norm_num

theorem geom_sum_le {k : ℝ} (hk : 0 < k) : ((9 : ℝ) / 119) / k ≤ 1 / (8 * k) := by
  rw [div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right (by norm_num) hk.le

theorem taylor_geometric {k : ℝ} (hk : 0 < k) (n : ℕ) :
    coeff k (n + 1) * ((↑(n + 1 : ℕ) : ℝ) ^ (n + 1) * k ^ n) *
      Real.exp (↑(n + 1 : ℕ) : ℝ) ≤ geom k n := by
  have he : Real.exp 1 ≤ 3 := by
    have h := Real.exp_bound' (x := 1) (n := 1) (by norm_num) le_rfl (by norm_num)
    norm_num at h
    exact h
  have hpow : Real.exp (↑(n + 1 : ℕ) : ℝ) = Real.exp 1 ^ (n + 1) := by
    simpa only [mul_one] using Real.exp_nat_mul 1 (n + 1)
  calc
    _ = ((↑(n + 1 : ℕ) : ℝ) ^ (n + 1) / (n + 1).factorial) *
        Real.exp (↑(n + 1 : ℕ) : ℝ) / ((128 : ℝ) ^ (n + 1) * k) := by
      unfold coeff
      rw [div_pow, one_pow, mul_pow, pow_succ k n]
      have hf : (0 : ℝ) < (n + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      field_simp
      ring
    _ ≤ Real.exp (↑(n + 1 : ℕ) : ℝ) * Real.exp (↑(n + 1 : ℕ) : ℝ) /
        ((128 : ℝ) ^ (n + 1) * k) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) _)
          (Real.exp_pos _).le) (by positivity)
    _ = (Real.exp 1 * Real.exp 1 / 128) ^ (n + 1) / k := by
      rw [hpow, div_pow, mul_pow, div_div]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hk.le
      apply pow_le_pow_left₀ (by positivity)
      apply div_le_div_of_nonneg_right _ (by norm_num)
      nlinarith [Real.exp_pos 1]

variable {ι J : Type*} [Fintype J] [DecidableEq ι]
  {U : J → Finset ι} {a : J → ℝ} {k : ℝ}

/-- Weighted scalar cost of a word for the absolute convergence argument. -/
def cost (U : J → Finset ι) (a : J → ℝ) (k : ℝ) (n : ℕ) (w : Fin (n + 1) → J) : ℝ :=
  coeff k (n + 1) * (∏ x, a (w x)) * weight k (wordSupport U w)

theorem LocalLoad.cost_nonneg (h : LocalLoad U a k) (n : ℕ) (w : Fin (n + 1) → J) :
    0 ≤ cost U a k n w :=
  mul_nonneg (mul_nonneg (coeff_nonneg h.kpos _) (prod_nonneg fun x _ => h.nonneg (w x)))
    (weight_pos _ _).le

/-- The weighted load at a fixed length, before grouping by union. -/
theorem LocalLoad.level_bound (h : LocalLoad U a k) (i : ι) (n : ℕ) :
    (∑ w : Fin (n + 1) → J with Connected U w ∧ i ∈ wordSupport U w, cost U a k n w) ≤
      geom k n := by
  have ht := h.connected_bound i (Fin (n + 1))
  rw [Fintype.card_fin, Nat.add_sub_cancel] at ht
  refine le_trans ?_ (taylor_geometric h.kpos n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (coeff_nonneg h.kpos _)) (Real.exp_pos _).le)
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun w _ => ?_
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (coeff_nonneg h.kpos _) (prod_nonneg fun x _ => h.nonneg (w x)))
  rw [weight, Real.exp_le_exp, div_le_iff₀ h.kpos]
  simpa only [Fintype.card_fin] using h.wordSupport_card w

/-- Regroup by support and discard any supports outside the finite family S. -/
theorem LocalLoad.level_by_support (h : LocalLoad U a k) (S : Finset (Finset ι))
    (i : ι) (n : ℕ) :
    (∑ W ∈ S with i ∈ W, ∑ w : Fin (n + 1) → J with Connected U w ∧ wordSupport U w = W,
      cost U a k n w) ≤ geom k n := by
  let D := S.filter fun W => i ∈ W
  let F := (univ : Finset (Fin (n + 1) → J)).filter fun w =>
    Connected U w ∧ wordSupport U w ∈ D
  have hmaps : ∀ w ∈ F, wordSupport U w ∈ D := fun w hw => (mem_filter.mp hw).2.2
  refine le_trans ?_ (h.level_bound i n)
  calc
    _ = ∑ w ∈ F, cost U a k n w := by
      rw [← sum_fiberwise_of_maps_to hmaps (cost U a k n)]
      refine sum_congr rfl fun W hW => ?_
      refine sum_congr ?_ (fun _ _ => rfl)
      ext w
      simp only [F, mem_filter, mem_univ, true_and]
      exact ⟨fun hw => ⟨⟨hw.1, hw.2.symm ▸ hW⟩, hw.2⟩, fun hw => ⟨hw.1.1, hw.2⟩⟩
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => h.cost_nonneg n w)
      intro w hw
      obtain ⟨-, hwc, hwd⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_univ _, hwc, (mem_filter.mp hwd).2⟩

end Battery.Positive

end

/-!
# Norm convergence and smallness of the actual connected activities

For each nonempty support W, sum the ordered operator products of all connected
words with union W.  The order is the position order, including repeated labels.
-/

noncomputable section
open Finset
open scoped Classical
namespace Battery.Positive

variable {ι J R : Type*} [NormedRing R]

/-- Ordered product in a word. -/
def wordProduct (H : J → R) {m : ℕ} (w : Fin m → J) : R :=
  (List.ofFn fun x => H (w x)).prod

theorem norm_wordProduct_le (H : J → R) {n : ℕ} (w : Fin (n + 1) → J) :
    ‖wordProduct H w‖ ≤ ∏ x, ‖H (w x)‖ := by
  have hn : (List.ofFn fun x => H (w x)) ≠ [] := by
    intro he
    have := congrArg List.length he
    simp at this
  simpa only [wordProduct, List.map_ofFn, List.prod_ofFn, Function.comp_def] using
    List.norm_prod_le' hn

variable [NormedAlgebra ℝ R] [Fintype J] [DecidableEq ι]

/-- Contribution at length n+1 to the activity of W. -/
def level (U : J → Finset ι) (H : J → R) (k : ℝ) (W : Finset ι) (n : ℕ) : R :=
  ∑ w : Fin (n + 1) → J with Connected U w ∧ wordSupport U w = W,
    coeff k (n + 1) • wordProduct H w

/-- The full connected activity of a site set. -/
def activity (U : J → Finset ι) (H : J → R) (k : ℝ) (W : Finset ι) : R :=
  ∑' n : ℕ, level U H k W n

variable {U : J → Finset ι} {H : J → R} {k : ℝ}

theorem LocalLoad.norm_level_cost (h : LocalLoad U (fun j => ‖H j‖) k)
    (W : Finset ι) (n : ℕ) :
    ‖level U H k W n‖ * weight k W ≤
      ∑ w : Fin (n + 1) → J with Connected U w ∧ wordSupport U w = W,
        cost U (fun j => ‖H j‖) k n w := by
  unfold level
  refine le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (weight_pos _ _).le) ?_
  rw [sum_mul]
  refine sum_le_sum fun w hw => ?_
  have hwW := (mem_filter.mp hw).2.2
  rw [norm_smul, Real.norm_of_nonneg (coeff_nonneg h.kpos _), cost, hwW]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_wordProduct_le H w) (coeff_nonneg h.kpos _))
    (weight_pos _ _).le

theorem LocalLoad.norm_level_site (h : LocalLoad U (fun j => ‖H j‖) k)
    (S : Finset (Finset ι)) (i : ι) (n : ℕ) :
    (∑ W ∈ S with i ∈ W, ‖level U H k W n‖ * weight k W) ≤ geom k n :=
  le_trans (sum_le_sum fun W _ => h.norm_level_cost W n) (h.level_by_support S i n)

theorem LocalLoad.summable_norm (h : LocalLoad U (fun j => ‖H j‖) k)
    {W : Finset ι} (hW : W.Nonempty) : Summable (fun n => ‖level U H k W n‖) := by
  obtain ⟨i, hi⟩ := hW
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ (geom_hasSum k).summable
  intro n
  refine le_trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_weight h.kpos.le W)) ?_
  have hsingle := h.norm_level_site {W} i n
  simp only [sum_filter, sum_singleton, if_pos hi] at hsingle
  exact hsingle

theorem LocalLoad.hasSum_activity [CompleteSpace R]
    (h : LocalLoad U (fun j => ‖H j‖) k) {W : Finset ι} (hW : W.Nonempty) :
    HasSum (level U H k W) (activity U H k W) :=
  (h.summable_norm hW).of_norm.hasSum

/-- The site estimate for norms of the actual (infinite) operator sums. -/
theorem LocalLoad.activity_small (h : LocalLoad U (fun j => ‖H j‖) k)
    (S : Finset (Finset ι)) (hne : ∀ W ∈ S, W.Nonempty) :
    Small S id (fun W => ‖activity U H k W‖) k := by
  refine ⟨h.locality, hne, fun _ _ => norm_nonneg _, fun i => ?_⟩
  let D := S.filter fun W => i ∈ W
  have hs : HasSum (fun n => ∑ W ∈ D, ‖level U H k W n‖ * weight k W)
      (∑ W ∈ D, (∑' n, ‖level U H k W n‖) * weight k W) := by
    exact hasSum_sum fun W hW =>
      (h.summable_norm (hne W (mem_filter.mp hW).1)).hasSum.mul_right _
  refine le_trans ?_ (geom_sum_le h.kpos)
  refine le_trans ?_ (hasSum_le (h.norm_level_site S i) hs (geom_hasSum k))
  refine sum_le_sum fun W hW => ?_
  exact mul_le_mul_of_nonneg_right
    (norm_tsum_le_tsum_norm (h.summable_norm (hne W (mem_filter.mp hW).1))) (weight_pos _ _).le

end Battery.Positive

end

/-!
# Ordered-word identities

Reversing a word takes the adjoint of its product.  Disjoint supports give
commutation at every level, and hence for the sums.  The Taylor series may
also be grouped by the set of distinct interaction labels used.
-/

noncomputable section
open Finset
open scoped Classical
namespace Battery.Positive

variable {ι J R : Type*} [NormedRing R] {H : J → R}

theorem wordProduct_succ {n : ℕ} (w : Fin (n + 1) → J) :
    wordProduct H w = H (w 0) * wordProduct H (fun x : Fin n => w x.succ) := by
  simp only [wordProduct, List.ofFn_succ, List.prod_cons]

theorem star_wordProduct [StarRing R] (hh : ∀ j, IsSelfAdjoint (H j))
    {n : ℕ} (w : Fin n → J) :
    star (wordProduct H w) = wordProduct H (w ∘ Fin.rev) := by
  induction n with
  | zero => simp [wordProduct]
  | succ n ih =>
    rw [wordProduct_succ, star_mul, (hh _).star_eq, ih]
    unfold wordProduct
    conv_rhs => rw [List.ofFn_succ', List.prod_concat]
    simp only [Function.comp_apply, Fin.rev_last, Fin.rev_castSucc]

theorem commute_wordProduct {Y : R} {n : ℕ} {w : Fin n → J}
    (hc : ∀ x, Commute Y (H (w x))) : Commute Y (wordProduct H w) := by
  induction n with
  | zero => simp [wordProduct]
  | succ n ih =>
    rw [wordProduct_succ]
    exact (hc 0).mul_right (ih (w := fun x : Fin n => w x.succ) fun x => hc _)

variable [Fintype J] [DecidableEq ι] {U : J → Finset ι} [NormedAlgebra ℝ R]

theorem LocalCommute.activity (hc : LocalCommute univ U H) (S : Finset (Finset ι))
    (k : ℝ) : LocalCommute S id (Positive.activity U H k) := by
  intro V _ W _ hd
  unfold Positive.activity
  refine Commute.tsum_left _ fun n => Commute.tsum_right _ fun m => ?_
  unfold level
  refine Commute.sum_left _ _ _ fun w hw => Commute.sum_right _ _ _ fun z hz => ?_
  apply Commute.smul_left
  apply Commute.smul_right
  apply Commute.symm
  refine commute_wordProduct fun x => Commute.symm (commute_wordProduct fun y => ?_)
  have hv : U (w x) ⊆ V := by
    rw [← (mem_filter.mp hw).2.2]
    exact fun i hi => mem_biUnion.mpr ⟨x, mem_univ _, hi⟩
  have hw' : U (z y) ⊆ W := by
    rw [← (mem_filter.mp hz).2.2]
    exact fun i hi => mem_biUnion.mpr ⟨y, mem_univ _, hi⟩
  exact hc _ (mem_univ _) _ (mem_univ _) (hd.mono hv hw')

variable [DecidableEq J]

omit [NormedAlgebra ℝ R] [DecidableEq J] in
/-- Ordered expansion of a power, with no assumption of commutativity. -/
theorem sum_wordProduct (H : J → R) (n : ℕ) :
    (∑ w : Fin n → J, wordProduct H w) = (∑ j, H j) ^ n := by
  induction n with
  | zero => simp [wordProduct]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => J)).sum_comp (wordProduct H),
      Fintype.sum_prod_type, pow_succ', ← ih, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    simp only [Fin.consEquiv_apply, wordProduct_succ, Fin.cons_zero, Fin.cons_succ]

omit [Fintype J] [NormedAlgebra ℝ R] in
private theorem masked_wordProduct (H : J → R) (S : Finset J) {n : ℕ} (w : Fin n → J) :
    wordProduct (fun j => if j ∈ S then H j else 0) w =
      if univ.image w ⊆ S then wordProduct H w else 0 := by
  by_cases hs : univ.image w ⊆ S
  · have hfun : (fun x => if w x ∈ S then H (w x) else 0) = fun x => H (w x) := by
      exact funext fun x => if_pos (hs (mem_image_of_mem _ (mem_univ x)))
    rw [if_pos hs]
    exact congrArg (fun f : Fin n → R => (List.ofFn f).prod) hfun
  · obtain ⟨j, hj, hjS⟩ := Finset.not_subset.mp hs
    obtain ⟨x, _, rfl⟩ := mem_image.mp hj
    rw [if_neg hs]
    apply List.prod_eq_zero
    rw [List.mem_ofFn']
    exact ⟨x, if_neg hjS⟩

/-- Taylor term using precisely the distinct labels in D, including D empty at n=0. -/
def exactTerm (H : J → R) (k : ℝ) (D : Finset J) (n : ℕ) : R :=
  ∑ w : Fin n → J with univ.image w = D, coeff k n • wordProduct H w

def exactValue (H : J → R) (k : ℝ) (D : Finset J) : R := ∑' n, exactTerm H k D n

theorem exactTerm_sum (H : J → R) (k : ℝ) (S : Finset J) (n : ℕ) :
    (∑ D ∈ S.powerset, exactTerm H k D n) = coeff k n • (∑ j ∈ S, H j) ^ n := by
  let F := (univ : Finset (Fin n → J)).filter fun w => univ.image w ⊆ S
  have hmap : ∀ w ∈ F, univ.image w ∈ S.powerset :=
    fun w hw => mem_powerset.mpr (mem_filter.mp hw).2
  calc
    _ = ∑ w ∈ F, coeff k n • wordProduct H w := by
      rw [← sum_fiberwise_of_maps_to (g := fun w : Fin n → J => univ.image w) hmap (fun w => coeff k n • wordProduct H w)]
      refine sum_congr rfl fun D hD => ?_
      unfold exactTerm
      refine sum_congr ?_ (fun _ _ => rfl)
      ext w
      simp only [F, mem_filter, mem_univ, true_and]
      exact ⟨fun he => ⟨he.symm ▸ mem_powerset.mp hD, he⟩, fun h => h.2⟩
    _ = coeff k n • ∑ w : Fin n → J, wordProduct (fun j => if j ∈ S then H j else 0) w := by
      unfold F
      rw [sum_filter, Finset.smul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [masked_wordProduct]
      split <;> simp
    _ = _ := by rw [sum_wordProduct, ← sum_filter, filter_mem_eq_inter, univ_inter]

variable [CompleteSpace R]

theorem exactTerm_hasSum (H : J → R) (k : ℝ) (S : Finset J) :
    HasSum (fun n => ∑ D ∈ S.powerset, exactTerm H k D n)
      (NormedSpace.exp ℝ ((1 / (128 * k)) • ∑ j ∈ S, H j)) := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((1 / (128 * k)) • ∑ j ∈ S, H j)
  convert hs using 1
  funext n
  rw [exactTerm_sum, smul_pow, smul_smul, coeff, div_eq_mul_inv (_ ^ n), mul_comm (_ ^ n)]

/-- Summability by finite subset subtraction, without permuting an infinite word sum. -/
theorem exactTerm_summable (H : J → R) (k : ℝ) (D : Finset J) :
    Summable (exactTerm H k D) := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    have hs : Summable (fun n => ∑ E ∈ D.powerset.erase D, exactTerm H k E n) := by
      refine summable_sum fun E he => ?_
      obtain ⟨hne, hm⟩ := mem_erase.mp he
      have hd := mem_powerset.mp hm
      exact ih E ⟨hd, fun h => hne (Subset.antisymm hd h)⟩
    refine ((exactTerm_hasSum H k D).summable.sub hs).congr fun n => ?_
    dsimp only
    rw [← add_sum_erase _ (fun E => exactTerm H k E n) (mem_powerset.mpr (Subset.refl D)),
      add_sub_cancel_right]

end Battery.Positive
