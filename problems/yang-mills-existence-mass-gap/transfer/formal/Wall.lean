import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite parts of the comparison in "Local couplings and a finite number
of low transfer levels". Costs may be signed. All times here are site indices. -/

namespace YangMills.Wall
noncomputable section
open Finset
variable {I : Type*} [Fintype I]

/-- A variational upper bound on the overlap with the low levels.
The test weights d need not be zero or one. -/
theorem overlap (top : Finset I) (w d : I → ℝ) (t : ℝ)
    (ht : 0 ≤ t) (inside : ∀ i ∈ top, t ≤ w i)
    (outside : ∀ i ∉ top, w i ≤ t)
    (hd : ∀ i, 0 ≤ d i) (hd' : ∀ i, d i ≤ 1)
    (budget : ∑ i, d i ≤ top.card) :
    ∑ i, d i * w i ≤ ∑ i ∈ top, w i := by
  classical
  have h : ∑ i, d i * (w i - t) ≤ ∑ i ∈ top, (w i - t) := by
    have hfilter : univ.filter (fun i => i ∈ top) = top := by ext; simp
    calc
      _ ≤ ∑ i, if i ∈ top then w i - t else 0 := by
        apply sum_le_sum
        intro i hi
        by_cases h : i ∈ top
        · rw [if_pos h]
          exact mul_le_of_le_one_left (sub_nonneg.mpr (inside i h)) (hd' i)
        · rw [if_neg h]
          exact mul_nonpos_of_nonneg_of_nonpos (hd i) (sub_nonpos.mpr (outside i h))
      _ = _ := by rw [← sum_filter, hfilter]
  have h' : ∑ i ∈ top, (w i - t) = ∑ i ∈ top, w i - top.card * t := by
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
  simp_rw [h', mul_sub, sum_sub_distrib, ← sum_mul] at h
  linarith [mul_le_mul_of_nonneg_right budget ht]

/-- Diagonal match probability is at most the square-root affinity. -/
theorem match_le_affinity (a b : I → ℝ) (joint : I → I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hj : ∀ i j, 0 ≤ joint i j)
    (row : ∀ i, ∑ j, joint i j = a i ^ 2)
    (col : ∀ i, ∑ j, joint j i = b i ^ 2) :
    ∑ i, joint i i ≤ ∑ i, a i * b i := by
  apply sum_le_sum
  intro i hi
  rcases le_total (a i) (b i) with h | h
  · calc
      joint i i ≤ ∑ j, joint i j :=
        single_le_sum (fun j _ => hj i j) hi
      _ = a i * a i := by rw [row, pow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (ha i)
  · calc
      joint i i ≤ ∑ j, joint j i :=
        single_le_sum (fun j _ => hj j i) hi
      _ = b i * b i := by rw [col, pow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_right h (hb i)

/-- Upper barrier for the linear inequality coming from optimal replacement.
No positivity of the error vector is used. -/
theorem barrier (n : ℕ) (p u e : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) (hc' : 2*c < 1)
    (left : p 0 ≤ u 0) (right : p n ≤ u n)
    (localCost : ∀ i, i+2 ≤ n → p (i+1) ≤ c*(p i + p (i+2)) + e (i+1))
    (upper : ∀ i, i+2 ≤ n → c*(u i + u (i+2)) + e (i+1) ≤ u (i+1)) :
    ∀ j ≤ n, p j ≤ u j := by
  let f (i : ℕ) := p i - u i
  let s := range (n+1)
  have hs : s.Nonempty := ⟨0, mem_range.mpr (Nat.zero_lt_succ _)⟩
  obtain ⟨k,hk,hm⟩ := exists_max_image s f hs
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have max_nonpos : f k ≤ 0 := by
    rcases k with _|i
    · exact sub_nonpos.mpr left
    rcases eq_or_lt_of_le hkn with he | he
    · rw [he]
      exact sub_nonpos.mpr right
    have h0 : i+2 ≤ n := he
    have hl : f i ≤ f (i+1) := hm i (mem_range.mpr (by omega))
    have hr : f (i+2) ≤ f (i+1) := hm (i+2) (mem_range.mpr (by omega))
    by_contra! hp
    have bound := mul_le_mul_of_nonneg_left (add_le_add hl hr) hc
    have small := mul_lt_mul_of_pos_right hc' hp
    dsimp [f] at bound small ⊢
    linarith [localCost i h0, upper i h0]
  intro j hj
  exact sub_nonpos.mp ((hm j (mem_range.mpr (Nat.lt_succ_of_le hj))).trans max_nonpos)

def profile (n : ℕ) (q p d : ℝ) (i : ℕ) :=
  p * (q^i + q^(n-i)) / (1+q^n) + d

/-- The homogeneous parameter q=e^(-kappa) avoids transcendental
functions in the finite maximum principle. -/
theorem profile_eq (n i : ℕ) (hi : i+2 ≤ n) (q p d c : ℝ)
    (law : c*(1+q^2) = q) :
    c * (profile n q p d i + profile n q p d (i+2)) + (1-2*c)*d =
    profile n q p d (i+1) := by
  unfold profile
  have ha : q^(n-i) = q^(n-(i+2)) * q^2 := by
    rw [← pow_add, show n-(i+2)+2=n-i by omega]
  have hb : q^(n-(i+1)) = q^(n-(i+2)) * q := by
    rw [← pow_succ, show n-(i+2)+1=n-(i+1) by omega]
  rw [ha,hb,pow_add q i 2,pow_succ q i]
  calc
    _ = p * (q^i * (c*(1+q^2)) + q^(n-(i+2)) * (c*(1+q^2))) /
        (1+q^n) + d := by ring
    _ = _ := by rw [law]

theorem middle (m : ℕ) (p e : ℕ → ℝ) (q c d : ℝ)
    (hq : 0 < q) (hc : 0 ≤ c) (hc' : 2*c < 1) (hd : 0 ≤ d)
    (law : c*(1+q^2) = q) (ends : p (2*m) = p 0)
    (localCost : ∀ i, i+2 ≤ 2*m → p (i+1) ≤ c*(p i+p (i+2)) + e (i+1))
    (rare : ∀ i, i+2 ≤ 2*m → e (i+1) ≤ (1-2*c)*d) :
    p m ≤ p 0 * (2*q^m)/(1+q^(2*m)) + d := by
  have hpos : 0 < 1+q^(2*m) := by positivity
  have hzero : p 0 ≤ profile (2*m) q (p 0) d 0 := by
    unfold profile
    rw [pow_zero,Nat.sub_zero,mul_div_cancel_right₀ _ hpos.ne']
    exact le_add_of_nonneg_right hd
  have hn : p (2*m) ≤ profile (2*m) q (p 0) d (2*m) := by
    unfold profile
    rw [ends,Nat.sub_self,pow_zero,add_comm (q^(2*m)),mul_div_cancel_right₀ _ hpos.ne']
    exact le_add_of_nonneg_right hd
  have h := barrier (2*m) p (profile (2*m) q (p 0) d) e hc hc' hzero hn localCost
    (fun i hi => (add_le_add le_rfl (rare i hi)).trans_eq
      (profile_eq (2*m) i hi q (p 0) d c law)) m (by omega)
  simpa only [profile, show 2*m-m=m by omega, ← two_mul] using h

/-- Truncation is charged additively if ordered weights are dominated
term by term. We work prior to normalization and allow zero weights. -/
theorem discard (tail : Finset I) (w v : I → ℝ)
    (eps s : ℝ) (dom : ∀ i, v i ≤ w i)
    (hs : 0 ≤ s)
    (loss : (∑ i, w i) - (∑ i, v i) ≤ eps * ∑ i, w i)
    (small : ∑ i ∈ tail, v i ≤ s * ∑ i, v i) :
    ∑ i ∈ tail, w i ≤ (s+eps) * ∑ i, w i := by
  have h : ∑ i ∈ tail, (w i-v i) ≤ ∑ i, (w i-v i) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ tail)
      (fun i _ _ => sub_nonneg.mpr (dom i))
  simp only [sum_sub_distrib] at h
  have h' := mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=univ) (fun i _ => dom i)) hs
  linarith

end
end YangMills.Wall

#print axioms YangMills.Wall.overlap
#print axioms YangMills.Wall.match_le_affinity
#print axioms YangMills.Wall.barrier
#print axioms YangMills.Wall.profile_eq
#print axioms YangMills.Wall.middle
#print axioms YangMills.Wall.discard
