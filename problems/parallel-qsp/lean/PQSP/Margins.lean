import PQSP.Profile

/-! Simultaneous control of the centered bin logs. The analytic crossing
estimate and the supply of transfers on the chosen intervals are hypotheses.
The probes may form an infinite set. -/
noncomputable section
namespace PQSP.Margins
open Finset
variable {ι X : Type*} [Fintype ι] {k : ℝ}

private lemma sum_const_card (hk : k = (Fintype.card ι : ℝ)) (t : ℝ) :
    (∑ _i : ι, t) = k * t := by simp [hk]

/-- The sum over independently chosen probes retains the saving g once for
each unordered pair of distinct bins. -/
theorem independent (hk : k = (Fintype.card ι : ℝ))
    (z : ι → X → ℝ) (q : X → ℝ) (s : ι → X) (Q g : ℝ)
    (hz : ∀ x, ∑ i, z i x = 0)
    (hc : ∀ i j, i ≠ j →
      z i (s i) - z j (s i) - (z i (s j) - z j (s j)) ≤ 2*Q + q (s i) + q (s j) - g) :
    k * (∑ i, z i (s i)) ≤ (k-1) * (k * (Q - g/2) + ∑ i, q (s i)) := by
  classical
  have one (i j : ι) :
      z i (s i) - z j (s i) - (z i (s j) - z j (s j)) ≤
        2*Q + q (s i) + q (s j) - g - (if i = j then 2*Q + 2*q (s i) - g else 0) := by
    by_cases h : i = j
    · subst j
      simp only [if_true]
      linarith
    · rw [if_neg h, sub_zero]
      exact hc i j h
  have both := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => one i j))
  have zero : ∑ i, ∑ j, z i (s j) = 0 := by
    rw [sum_comm]
    simp [hz]
  have diag (i : ι) :
      (∑ j, if i = j then 2*Q + 2*q (s i) - g else 0) = 2*Q + 2*q (s i) - g := by
    simp
  simp only [sum_sub_distrib, sum_add_distrib, sum_const_card hk, hz, diag,
    sum_mul, ← mul_sum, zero, mul_zero, sum_const_zero] at both
  linarith

/-- There is one coordinate with the stated margin against *every* future
probe. This does not require attainment of any of the suprema. -/
theorem reserve [Nonempty ι] (hk : k = (Fintype.card ι : ℝ))
    (z : ι → X → ℝ) (d : X → ℝ) (p : ℝ → ℝ)
    (a c : ι → ℝ) (Q t R : ℝ) (hz : ∀ x, ∑ i, z i x = 0)
    (ha : ∑ i, a i = 0) (hC : ∑ i, c i = 0)
    (hc : ∀ i j, i ≠ j → ∀ x y, t ≤ d x → t ≤ d y →
      z i x - z j x - (z i y - z j y) ≤ 2*Q + p (d x) + p (d y) - (t+p t))
    (hr : k * R ≤ (k-1) * (t-p t)/2) :
    ∃ l, ∀ x, t ≤ d x →
      k * (z l x - a l - c l + R) ≤ (k-1) * (Q + p (d x) - p t) := by
  classical
  by_contra! hn
  choose s hs hbad using hn
  have h := independent hk z (fun x => p (d x)) s Q (t+p t) hz
    (fun i j hij => hc i j hij _ _ (hs i) (hs j))
  have hb := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hbad i)
  rw [← mul_sum, ← mul_sum] at hb
  simp only [sum_sub_distrib, sum_add_distrib, sum_const_card hk, ha, hC] at hb
  have hpos : 0 ≤ k := hk ▸ Nat.cast_nonneg _
  linarith [mul_le_mul_of_nonneg_left hr hpos]

def Safe (z : ι → X → ℝ) (d : X → ℝ) (p : ℝ → ℝ)
    (a : ι → ℝ) (Q k t : ℝ) (c : ι → ℝ) : Prop :=
  (∑ i, c i = 0) ∧ ∀ i x, t ≤ d x →
    k * (z i x - a i - c i) ≤ (k-1) * (Q + p (d x) - p t)

/-- All off-diagonal motions are provided by the transfers. The chosen
coordinate compensates them, so the total motion is zero. -/
def rate [DecidableEq ι] (r : ι → ι → ℝ) (l i : ι) : ℝ :=
  (if i = l then 0 else r l i) -
    (if i = l then ∑ j, (if j = l then 0 else r l j) else 0)

variable [DecidableEq ι]

lemma rate_sum (r : ι → ι → ℝ) (l : ι) : ∑ i, rate r l i = 0 := by
  simp [rate, sum_sub_distrib]

lemma rate_floor (hk : k = (Fintype.card ι : ℝ))
    (r : ι → ι → ℝ) (l : ι) (hr : ∀ j, j ≠ l → r l j ≤ 3) :
    -3*k ≤ rate r l l := by
  have h : (∑ i, if i = l then 0 else r l i) ≤ ∑ _i : ι, (3 : ℝ) := by
    apply sum_le_sum
    intro i _
    split
    · norm_num
    · exact hr _ ‹_›
  rw [sum_const_card hk] at h
  simp only [rate, if_true]
  linarith

/-- An available interval need not have a small increment. One choice
of the common coordinate works for the entire closed interval. -/
theorem traverse [Nonempty ι] (hk : k = (Fintype.card ι : ℝ)) (hk2 : 2 ≤ k)
    (z : ι → X → ℝ) (d : X → ℝ) (p : ℝ → ℝ)
    (a c : ι → ℝ) (Q t u : ℝ) (r : ι → ι → ℝ)
    (hz : ∀ x, ∑ i, z i x = 0) (ha : ∑ i, a i = 0)
    (hc : ∀ i j, i ≠ j → ∀ x y, t ≤ d x → t ≤ d y →
      z i x - z j x - (z i y - z j y) ≤ 2*Q + p (d x) + p (d y) - (t+p t))
    (hgap : k * ((3*k+1)*(u-t)) ≤ (k-1) * (t-p t)/2)
    (hp : ∀ x, t ≤ x → x ≤ u → p x - p t ≤ x-t)
    (hr : ∀ l i, i ≠ l → 1 ≤ r l i ∧ r l i ≤ 3)
    (hstart : Safe z d p a Q k t c) :
    ∃ l, ∀ x, t ≤ x → x ≤ u →
      Safe z d p a Q k x (fun i => c i + (x-t)*rate r l i) := by
  obtain ⟨l,hl⟩ := reserve hk z d p a c Q t _ hz ha hstart.1 hc hgap
  refine ⟨l,fun x htx hxu => ⟨?_,?_⟩⟩
  · rw [sum_add_distrib, ← mul_sum, hstart.1, rate_sum, mul_zero, add_zero]
  intro i y hxy
  change k * (z i y - a i - (c i + (x-t)*rate r l i)) ≤ (k-1)*(Q + p (d y) - p x)
  have hty := htx.trans hxy
  have hkp : 0 ≤ k := by linarith
  have hgain := mul_le_mul_of_nonneg_left (hp x htx hxu) (show 0 ≤ k-1 by linarith)
  by_cases h : i = l
  · subst i
    have hf := rate_floor hk r l (fun j hj => (hr l j hj).2)
    have hf' := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr htx)
    have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hxu t)
      (show 0 ≤ 3*k+1 by linarith)
    have h2 : x-t ≤ (3*k+1)*(u-t)+(x-t)*rate r l l := by linarith
    linarith only [htx, hgain, mul_le_mul_of_nonneg_left h2 hkp, hl y hty]
  · have he : 1 ≤ rate r l i := by simpa [rate,h] using (hr l i h).1
    have h1 := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr htx)
    linarith only [htx, hgain, mul_le_mul_of_nonneg_left h1 hkp, hstart.2 i y hty]

omit [DecidableEq ι] in
/-- The common offsets can be obtained on any nonempty finite test set.
All inequalities use multiplication by the cardinality to avoid division. -/
theorem start [Fintype X] [Nonempty X] (hk : k = (Fintype.card ι : ℝ))
    (hk2 : 2 ≤ k) (z : ι → X → ℝ) (d : X → ℝ) (p : ℝ → ℝ)
    (Q : ℝ) (hp : p 0 = 0) (hz : ∀ x, ∑ i, z i x = 0)
    (hc : ∀ i j, i ≠ j → ∀ x y,
      z i x - z j x - (z i y - z j y) ≤ 2*Q + p (d x) + p (d y)) :
    ∃ a : ι → ℝ, (∑ i, a i = 0) ∧ Safe z d p a Q k 0 (fun _ => 0) := by
  classical
  have hk0 : 0 < k := by linarith
  let cost (i : ι) (x : X) := k*z i x - (k-1)*(Q+p (d x))
  choose s _hs hmax using fun i => exists_max_image univ (cost i) univ_nonempty
  let b (i : ι) := cost i (s i)
  have h := independent hk z (fun x => p (d x)) s Q 0 hz (fun i j hij => by
    rw [sub_zero]
    exact hc i j hij _ _)
  have hb : ∑ i, b i ≤ 0 := by
    unfold b cost
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_const_card hk]
    linarith
  let a (i : ι) := (b i - (∑ j, b j) / k) / k
  have hdiv (t : ℝ) : k * (t / k) = t := by field_simp
  refine ⟨a, ?_, by simp, ?_⟩
  · apply mul_left_cancel₀ hk0.ne'
    rw [mul_zero, mul_sum]
    have ha (i : ι) : k * a i = b i - (∑ j, b j) / k := hdiv _
    simp_rw [ha]
    rw [sum_sub_distrib, sum_const_card hk, hdiv, sub_self]
  intro i x _
  have hmax' : k*z i x - (k-1)*(Q+p (d x)) ≤ b i := hmax i x (mem_univ x)
  have he : k * a i = b i - (∑ j, b j) / k := hdiv _
  have hneg : (∑ j, b j) / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hb hk0.le
  change k * (z i x - a i - 0) ≤ (k-1) * (Q + p (d x) - p 0)
  rw [hp, sub_zero, sub_zero, mul_sub, he]
  have hbound : b i ≤ b i - (∑ j, b j) / k := by
    simpa only [sub_zero] using sub_le_sub_left hneg (b i)
  apply sub_le_iff_le_add.mpr
  calc
    k*z i x ≤ b i + (k-1)*(Q+p (d x)) := sub_le_iff_le_add.mp hmax'
    _ ≤ (b i - (∑ j, b j) / k) + (k-1)*(Q+p (d x)) := add_le_add hbound le_rfl
    _ = _ := add_comm _ _

end PQSP.Margins
