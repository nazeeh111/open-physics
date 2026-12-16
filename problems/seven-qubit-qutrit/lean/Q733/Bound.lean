import Q733.Weights
import Q733.Physical

/-! Physical dimension bounds from the isometry and the Pauli tests.
There is no hypothesis about the error Gram rank, purity, or symmetry. -/

namespace Q733.Binary
noncomputable section
open Finset Matrix
open scoped Matrix
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

variable {k : ℕ} {V : Frame k}
attribute [local irreducible] doubles symbols

lemma symbol_not_zero : (0:Label) ∉ symbols := by
  intro h
  exact Nat.zero_ne_one (((wt_zero 0).mpr rfl).symm.trans (symbols_wt h))

lemma double_not_zero : (0:Label) ∉ doubles := by
  intro h
  exact (by decide : (0:ℕ) ≠ 2) (((wt_zero 0).mpr rfl).symm.trans (doubles_wt h))

lemma disjoint_low : Disjoint symbols doubles := by
  refine disjoint_left.mpr fun p hp hq => ?_
  exact (by decide : (1:ℕ) ≠ 2) ((symbols_wt hp).symm.trans (doubles_wt hq))

def massAll (V : Frame k) :=
  ∑ p : Label, (coeffWeight p:ℝ)*alpha V p

theorem mass_lower (h : Vᴴ * V = 1) :
    3*((k:ℝ)*k) + 3*(∑ p ∈ symbols, alpha V p) + (∑ p ∈ doubles, alpha V p) ≤
    massAll V := by
  let f := fun p => (coeffWeight p:ℝ)*alpha V p
  have ha (p : Label) : 0 ≤ f p :=
    mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)
  have hu : (0:Label) ∉ symbols ∪ doubles := by
    exact fun t => (mem_union.mp t).elim symbol_not_zero double_not_zero
  have h0 : f 0 = 3*((k:ℝ)*k) := by
    simp [f,alpha_zero h,coeffWeight,(wt_zero 0).mpr rfl]
  have h1 : ∑ p ∈ symbols, f p = 3*(∑ p ∈ symbols, alpha V p) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => by simp [f,coeffWeight,symbols_wt hp]
  have h2 : ∑ p ∈ doubles, f p = ∑ p ∈ doubles, alpha V p := by
    exact Finset.sum_congr rfl fun p hp => by simp [f,coeffWeight,doubles_wt hp]
  have ht := sum_le_sum_of_subset_of_nonneg (f:=f)
    (subset_univ (insert (0:Label) (symbols ∪ doubles))) (fun p _ _ => ha p)
  rw [sum_insert hu,sum_union disjoint_low,h0,h1,h2,← add_assoc] at ht
  exact ht

lemma mean_singles (V : Frame k) (X : Op) :
    mean V (singles X) = ∑ q ∈ symbols, mean V (sand q X) := by
  rw [singles,LinearMap.sum_apply,mean_sum]

lemma mean_balance (V : Frame k) : mean V (balanceMap (proj V)) = massAll V := by
  rw [balance_expansion,mean_sum]
  unfold massAll
  exact Finset.sum_congr rfl fun p _ => mean_weighted V p (coeffWeight p)

lemma mean_beta (V : Frame k) (S : Finset Label)
    (L : Op →ₗ[ℂ] Op) (e : L = ∑ p ∈ S, sand p) :
    mean V (L (proj V)) = ∑ p ∈ S, beta V p := by
  rw [e,LinearMap.sum_apply,mean_sum]
  exact Finset.sum_congr rfl fun p _ => mean_sand V p

lemma expand_mean (V : Frame k) (A B C D : Op) :
    mean V ((10:ℂ) • A + (4:ℂ) • B + (2:ℂ) • C - (4:ℂ) • D)
     = 10 * mean V A + 4 * mean V B + 2 * mean V C - 4 * mean V D := by
  have s10 (X : Op) : mean V ((10:ℂ) • X) = 10 * mean V X := by
    simpa only [Nat.cast_ofNat] using mean_smul V 10 X
  have s4 (X : Op) : mean V ((4:ℂ) • X) = 4 * mean V X := by
    simpa only [Nat.cast_ofNat] using mean_smul V 4 X
  have s2 (X : Op) : mean V ((2:ℂ) • X) = 2 * mean V X := by
    simpa only [Nat.cast_ofNat] using mean_smul V 2 X
  rw [mean_sub,mean_add,mean_add,s10,s4,s2,s4]

lemma balance_on (A : Op) : balanceMap A =
    (10:ℂ) • A + (4:ℂ) • singles A + (2:ℂ) • pairs A -
      (4:ℂ) • (spinMap A + singles (spinMap A)) := by
  simp only [balanceMap,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.id_apply,LinearMap.comp_apply]

lemma upper_scalar {a b c d e f : ℝ} (ha : a=10*b+4*c+2*d-4*e)
    (hb : b=f) (he : 0 ≤ e) {q r : ℝ} (hc : c=q) (hd : d=r) :
    a ≤ 10*f+4*q+2*r := by
  rw [ha,hb,hc,hd]
  exact sub_le_self _ (mul_nonneg (by norm_num) he)

lemma mean_shadow_pos (V : Frame k) :
    0 ≤ mean V (singles (spinMap (proj V))) := by
  apply le_of_le_of_eq _ (mean_singles V (spinMap (proj V))).symm
  exact sum_nonneg fun p _ => shadow_pos V p

lemma full_shadow_pos (V : Frame k) :
    0 ≤ mean V (spinMap (proj V) + singles (spinMap (proj V))) :=
  (add_nonneg (shadow_id V) (mean_shadow_pos V)).trans_eq (mean_add V _ _).symm

lemma expanded_balance (V : Frame k) : massAll V =
    10 * mean V (proj V) + 4 * mean V (singles (proj V)) + 2 * mean V (pairs (proj V)) -
    4 * mean V (spinMap (proj V) + singles (spinMap (proj V))) :=
  ((mean_balance V).symm.trans (congrArg (mean V) (balance_on (proj V)))).trans
    (expand_mean V _ _ _ _)

lemma beta_single (V : Frame k) :
    mean V (singles (proj V)) = ∑ p ∈ symbols, beta V p := by
  exact mean_beta V symbols singles (by rw [singles])

lemma beta_pair (V : Frame k) :
    mean V (pairs (proj V)) = ∑ p ∈ doubles, beta V p := by
  exact mean_beta V doubles pairs (by rw [pairs])

theorem mass_upper (h : Vᴴ * V = 1) :
    massAll V ≤ 10*(k:ℝ) + 4*(∑ p ∈ symbols, beta V p) +
      2*(∑ p ∈ doubles, beta V p) := by
  exact upper_scalar (expanded_balance V) (mean_proj h) (full_shadow_pos V)
    (beta_single V) (beta_pair V)

def loss (V : Frame k) (u v : ℝ) (p : Label) := u*beta V p - v*alpha V p

def Almost (V : Frame k) (e : Label) : Prop :=
  ∀ p, 1 ≤ wt p → wt p ≤ 2 → p ≠ e → detected V p

lemma loss_estimate {e : Label} (he : Almost V e)
    (S : Finset Label) (hs : ∀ p ∈ S, 1 ≤ wt p ∧ wt p ≤ 2)
    (u v : ℝ) (hu : u ≤ v*(k:ℝ)) :
    u*(∑ p ∈ S, beta V p) - v*(∑ p ∈ S, alpha V p) ≤
      if e ∈ S then loss V u v e else 0 := by
  have h : (∑ p ∈ S, loss V u v p) ≤ ∑ p ∈ S, if p=e then loss V u v e else 0 := by
    refine sum_le_sum fun p hp => ?_
    by_cases hj : p=e
    · simp [hj]
    rw [if_neg hj,loss,scalar_mass (he p (hs p hp).1 (hs p hp).2 hj),← mul_assoc]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right hu (beta_pos V p))
  simpa only [loss,sum_sub_distrib,← Finset.mul_sum,Finset.sum_ite_eq'] using h

lemma compression_scalar {a b c d e f g l r : ℝ} (h₁ : a+3*b+c ≤ d)
    (h₂ : d ≤ e+4*f+2*g) (h₃ : 4*f-3*b ≤ l) (h₄ : 2*g-1*c ≤ r) :
    a ≤ e+l+r := by linarith

theorem compression_bound (h : Vᴴ * V = 1) (hk : 4 ≤ (k:ℝ))
    {e : Label} (he : Almost V e) :
    3*((k:ℝ)*k) ≤ 10*(k:ℝ) + (if e ∈ symbols then loss V 4 3 e else 0)
                               + (if e ∈ doubles then loss V 2 1 e else 0) := by
  have a := loss_estimate he symbols (fun p hp => by rw [symbols_wt hp]; decide)
    4 3 (by linarith)
  have b := loss_estimate he doubles (fun p hp => by rw [doubles_wt hp]; decide)
    2 1 (by linarith)
  exact compression_scalar (mass_lower h) (mass_upper h) a b

/-- The full list has dimension at most three. This does not decide
whether dimension three can be attained. -/
theorem all_tests (h : Vᴴ * V = 1)
    (tests : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p) : k ≤ 3 := by
  by_contra! h0
  have hk : 4 ≤ (k:ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
  have u := compression_bound h hk (e:=0) (fun p hl hu _ => tests p hl hu)
  rw [if_neg symbol_not_zero,if_neg double_not_zero] at u
  nlinarith only [u,hk]

/-- Allow one arbitrary exception. Even then five columns are impossible. -/
theorem all_but_one (h : Vᴴ * V = 1)
    (e : Label) (he : Almost V e) : k ≤ 4 := by
  by_contra! h0
  have hk : 5 ≤ (k:ℝ) := by exact_mod_cast (show 5 ≤ k by omega)
  have u := compression_bound h (by linarith) he
  have a : 0 ≤ alpha V e := Complex.normSq_nonneg _
  have b := beta_bound h e
  by_cases l : e ∈ symbols
  · have r : e ∉ doubles := disjoint_left.mp disjoint_low l
    rw [if_pos l,if_neg r,loss] at u
    nlinarith only [u,hk,a,b]
  rw [if_neg l] at u
  by_cases r : e ∈ doubles
  · rw [if_pos r,loss] at u
    nlinarith only [u,hk,a,b]
  rw [if_neg r] at u
  nlinarith only [u,hk]

theorem weight_two_tight {V : Frame 4} (h : Vᴴ * V = 1)
    {e : Label} (hw : wt e = 2) (he : Almost V e) :
    beta V e = 4 ∧ alpha V e = 0 := by
  have a : 0 ≤ alpha V e := Complex.normSq_nonneg _
  have b := beta_bound h e
  have u := compression_bound h (by norm_num) he
  have l : e ∉ symbols := fun q => (by decide : (1:ℕ) ≠ 2) ((symbols_wt q).symm.trans hw)
  rw [if_neg l] at u
  norm_num at b u
  split at u
  · unfold loss at u
    constructor <;> linarith only [a,b,u]
  linarith only [u]

end
end Q733.Binary
