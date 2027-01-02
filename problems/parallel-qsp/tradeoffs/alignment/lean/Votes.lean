import Profiles

/-!
# Signed votes

The first conclusion propagates span when the new row is matched in
opposite order. The second conclusion converts a bound on the span
into the exact loss allowed by a bound on the number of positive votes.
-/

noncomputable section
open Finset
namespace Alignment

def Span (k : ℕ) (T : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ i < k, ∀ j < k, f i - f j ≤ T

def Opposite (k : ℕ) (f g : ℕ → ℝ) : Prop :=
  ∀ i < k, ∀ j < k, (f i - f j)*(g i - g j) ≤ 0

def positive (k : ℕ) (f g : ℕ → ℝ) : Finset ℕ :=
  (range k).filter fun i => g i < f i

variable {k m : ℕ} {T U : ℝ} {f g : ℕ → ℝ}

theorem opposite_row (hf : Span k T f) (hg : Span k U g) (h : Opposite k f g) :
    Span k (max T U) (fun i => f i + g i) := by
  intro i hi j hj
  dsimp only
  rcases le_or_gt (f i) (f j) with a|a
  · linarith only [a,hg i hi j hj,le_max_right T U]
  · have v : g i ≤ g j := by
      apply le_of_not_gt
      intro hpos
      exact (not_lt_of_ge (h i hi j hj)) (mul_pos (sub_pos.mpr a) (sub_pos.mpr hpos))
    linarith only [v,hf i hi j hj,le_max_left T U]

theorem opposite_rows {n : ℕ} (x : ℕ → ℕ → ℝ) (hT : 0 ≤ T)
    (hs : ∀ r < n, Span k T (x r))
    (ho : ∀ r < n, Opposite k (fun i => ∑ j ∈ range r, x j i) (x r)) :
    Span k T (fun i => ∑ j ∈ range n, x j i) := by
  induction n with
  | zero =>
    intro i _ j _
    simpa using hT
  | succ n ih =>
    have v := ih (fun r h => hs r (by omega)) (fun r h => ho r (by omega))
    have a := opposite_row v (hs n (by omega)) (ho n (by omega))
    rw [max_self] at a
    simpa only [sum_range_succ] using a

theorem common_sign (hf : Span k T f) (h : k*T < total k f) :
    ∀ i < k, 0 < f i := by
  intro i hi
  by_contra! u
  have b : total k f ≤ ∑ _ ∈ range k, T := by
    refine sum_le_sum ?_
    intro j hj
    linarith only [hf j (mem_range.mp hj) i hi,u]
  rw [sum_const,card_range,nsmul_eq_mul] at b
  exact (not_le_of_gt h) b

theorem common_order_span (hf : Ordered k f) (hg : Ordered k g) :
    Span k 1 (fun i => f i - g i) := by
  intro i hi j hj
  dsimp only
  rcases le_total i j with a|a
  · linarith only [(hf.2 i j a hj).2,(hg.2 i j a hj).1]
  · linarith only [(hf.2 j i a hi).1,(hg.2 j i a hi).2]

theorem positive_subset (k : ℕ) (f g : ℕ → ℝ) : positive k f g ⊆ range k :=
  filter_subset _ _

theorem positive_card (k : ℕ) (f g : ℕ → ℝ) : (positive k f g).card ≤ k := by
  simpa only [card_range] using card_le_card (positive_subset k f g)

theorem positive_sum (k : ℕ) (f g : ℕ → ℝ) :
    ∑ i ∈ positive k f g, (f i - g i) = D k f g := by
  unfold positive D
  rw [sum_filter]
  refine sum_congr rfl ?_
  intro i _
  split
  next h => exact (max_eq_right (sub_nonneg.mpr h.le)).symm
  next h => exact (max_eq_left (sub_nonpos.mpr (le_of_not_gt h))).symm

theorem positive_cut (h : Span k T (fun i => f i - g i)) :
    let d : ℝ := (positive k f g).card
    k * D k f g - d * (total k f - total k g) ≤ d*(k-d)*T := by
  let A := positive k f g
  let B := range k \ A
  let w i := f i - g i
  have sub : A ⊆ range k := positive_subset k f g
  have hc : (B.card:ℝ) = k - (A.card:ℝ) := by
    unfold B
    rw [card_sdiff sub,card_range,Nat.cast_sub (positive_card k f g)]
  have pa : ∑ i ∈ A, w i = D k f g := positive_sum k f g
  have pb : ∑ j ∈ B, w j = (total k f - total k g) - D k f g := by
    have z : (∑ j ∈ B, w j) + ∑ i ∈ A, w i = ∑ i ∈ range k, w i :=
      sum_sdiff sub
    rw [pa] at z
    rw [eq_sub_iff_add_eq]
    exact z.trans (sum_sub_distrib)
  have point : ∀ j ∈ B, D k f g ≤ (A.card:ℝ)*(w j + T) := by
    intro j hj
    rw [← pa,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum ?_
    intro i hi
    have v : w i - w j ≤ T := h i (mem_range.mp (sub hi))
      j (mem_range.mp (mem_sdiff.mp hj).1)
    linarith only [v]
  have all := sum_le_sum point
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib,pb,sum_const,nsmul_eq_mul,hc] at all
  change (k:ℝ) * D k f g - (A.card:ℝ) * (total k f - total k g) ≤
    (A.card:ℝ)*(k-(A.card:ℝ))*T
  linarith only [all]

theorem signed_cut (h : Span k T (fun i => f i - g i)) :
    let d : ℝ := (positive k f g).card
    k * (min (total k f) (total k g) - overlap k f g) ≤ d*(k-d)*T := by
  have u := positive_cut h
  dsimp only at u ⊢
  rw [D_eq] at u
  rcases le_total (total k f) (total k g) with a|a
  · rw [min_eq_left a]
    linarith only [u,mul_nonneg (Nat.cast_nonneg (positive k f g).card) (sub_nonneg.mpr a)]
  · rw [min_eq_right a]
    have b : ((positive k f g).card:ℝ) ≤ k := by exact_mod_cast positive_card k f g
    linarith only [u,mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr a)]

theorem signed_budget (hk : 0 < k) (hT : 0 ≤ T)
    (h : Span k T (fun i => f i - g i)) (hm : (positive k f g).card ≤ m) :
    min (total k f) (total k g) - overlap k f g ≤ E k m * T := by
  have v := gain_le (m:ℝ) (positive_card k f g)
  rw [gain,min_eq_left (by exact_mod_cast hm : ((positive k f g).card:ℝ) ≤ m)] at v
  refine le_trans ?_ (mul_le_mul_of_nonneg_right v hT)
  have K : (0:ℝ) < k := Nat.cast_pos.mpr hk
  apply le_of_mul_le_mul_left _ K
  refine (signed_cut h).trans_eq ?_
  unfold factor
  field_simp

theorem integer_budget (hk : 0 < k) (m : ℕ) :
    E k m = (min m (k/2):ℕ) * factor k (min m (k/2)) := by
  rcases le_or_gt (k/2) m with a|a
  · rw [min_eq_right a]
    exact E_capped hk (by exact_mod_cast a)
  · rw [min_eq_left a.le,E_between hk (Nat.cast_nonneg m) a.le (by omega) le_rfl (by linarith)]
    exact max_eq_left (mul_le_mul_of_nonneg_left (factor_anti k (by omega)) (Nat.cast_nonneg m))

end Alignment
