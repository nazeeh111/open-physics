import Cloning.Retained

/-!
# Signed coefficients through length four

A short coefficient of the right side and a correction on the left
belonging to the same real pairing can be combined before estimating
that pairing. The last theorem uses explicit hypotheses for the earlier
comparison, moment estimates and the two endpoint expansions. Python
produces the two tables and verifies the detailed word calculation.
-/

namespace Cloning.Short
open Cloning.Projection
noncomputable section

section Moments
variable {I : Type*} [Fintype I]

/-- Moving the retained correction across the inequality uses its sign. -/
theorem subtract (b c m : I → ℝ) {p R z U : ℝ}
    (h : p + z*(∑ i, c i*m i) ≤ U + ∑ i, b i*m i)
    (hr : U ≤ R) :
    p ≤ R + ∑ i, (b i - z*c i)*m i := by
  have e : ∑ i, (b i - z*c i)*m i =
      (∑ i, b i*m i) - z*(∑ i, c i*m i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e]
  linarith only [h, hr]

/-- Removing the known short part from a sum of absolute coefficients. -/
theorem remove [DecidableEq I] (s : Finset I) (c : I → ℝ) :
    (∑ i, |c i|) - (∑ i ∈ s, |c i|) =
      ∑ i ∈ (Finset.univ \ s), |c i| := by
  exact (Finset.sum_sdiff_eq_sub (Finset.subset_univ s)).symm

theorem absPair (c m w : I → ℝ) (h : ∀ i, |m i| ≤ w i) :
    (∑ i, c i*m i) ≤ ∑ i, |c i| * w i := by
  apply Finset.sum_le_sum
  intro i _
  refine (le_abs_self (c i*m i)).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem cheaper (c d w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, |c i - d i| * w i) ≤ (∑ i, |c i| * w i) + ∑ i, |d i| * w i := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub (c i) (d i)) (hw i)

end Moments

def slopePoint : ℝ := 1081529 / 10^6
def bound : ℝ := 57488966429732551 / 10^17

/-- Common denominator for both rows. The row at the upper trial
is multiplied by the small denominator of E times the trial change. -/
def units : ℝ := 2025000000000000000000000000000000000000000000000000000000000000000
def near : Five :=
  ⟨9313212394045438869693496381429872467389417672648751158482374400000,
   9313212369100277931584912030084555629296222521619341982583324800000,
   82814913551501248759027979905321384138707338113388083200000,
   266195742785064201424862685290121137246221484996143968000000,
   51126914193309652031215173505876297043695511764084694400000,
   79392044816782746451227038686428976759875204712455628800000,
   103184135336457432659414277328233225490895464007276678400000⟩

def far : Five :=
  ⟨9313212379408288171997202761950395614389417672648751158482374400000,
   9313212372858306438875914314888959606856222521619341982583324800000,
   116978011404721225681322274825539062779692661886611916800000,
   387607191254913941386892287993600539292607213261850048000000,
   91680999544216827178325221266640606042536141347991676800000,
   87716807559076502745886547568675031397967477638491718400000,
   138129470288324936039207465303313516109797056376937708800000⟩

def value (f : Five) (a b : ℝ) : ℝ :=
  (f.d₀*a + f.d₁*b + Retained.fee slopePoint f a b) / units

theorem constants : 0 < units ∧ 0 < slopePoint ∧ 4*bound < Retained.trial ∧
    38/10^10 < Retained.threshold - bound := by
  norm_num [units, slopePoint, bound, Retained.threshold, Retained.trial]

set_option maxHeartbeats 2000000 in
theorem exactSigns :
    value near (7/32) (9/32) < 4*bound - 37/10^17 ∧
    value near (1/4) (1/4) < 4*bound - 12/10^18 ∧
    value far (7/32) (9/32) < Retained.trial - 27/10^8 ∧
    value far (1/4) (1/4) < Retained.trial - 27/10^8 := by
  norm_num [value, near, far, units, Retained.fee, slopePoint, bound, Retained.trial]

theorem masses (f : Five) {z a b : ℝ}
    (ha : 7/32 ≤ a) (hab : a ≤ b) (hm : a+b=1/2)
    (h : value f (7/32) (9/32) < z) (h' : value f (1/4) (1/4) < z) :
    value f a b < z := by
  let x := value f 1 0
  let y := value f 0 1
  have e (u v : ℝ) : value f u v = x*u + y*v := by
    dsimp [x, y, value, Retained.fee]
    ring
  rw [e] at h h' ⊢
  apply lt_of_le_of_lt (band ha hab hm x y)
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 32), max_lt_iff]
  constructor <;> linarith only [h, h']

theorem both {a b : ℝ} (ha : 7/32 ≤ a) (hab : a ≤ b) (hm : a+b=1/2) :
    value near a b < 4*bound ∧ value far a b < Retained.trial := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := exactSigns
  constructor
  · apply masses near ha hab hm
    · linarith only [h₀]
    · linarith only [h₁]
  · apply masses far ha hab hm
    · linarith only [h₂]
    · linarith only [h₃]

/-- The tail and short charges are both included in each row's fee. -/
theorem row {I : Type*} [Fintype I] (f : Five) (c m w : I → ℝ)
    {a b r : ℝ} (h : ∀ i, |m i| ≤ w i)
    (hc : r + ∑ i, |c i| * w i ≤ Retained.fee slopePoint f a b) :
    (Retained.atRow f a b c m + r) / units ≤ value f a b := by
  apply div_le_div_of_nonneg_right _ constants.1.le
  unfold Retained.atRow
  linarith only [hc, absPair c m w h]

/-- The inequality in the last premise is supplied by the signed expansion
at the limiting score, interpolated between its two endpoint lists. -/
theorem assembled {I : Type*} [Fintype I] (c d m w : I → ℝ)
    {a b p r : ℝ} (ha : 7/32 ≤ a) (hab : a ≤ b) (hm : a+b=1/2)
    (hp : p ≤ Retained.trial)
    (hw : ∀ i, |m i| ≤ w i)
    (hc : r + ∑ i, |c i| * w i ≤ Retained.fee slopePoint near a b)
    (hd : r + ∑ i, |d i| * w i ≤ Retained.fee slopePoint far a b)
    (he : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → p = (1-t)*(4*bound)+t*Retained.trial →
        p ≤ (1-t)*((Retained.atRow near a b c m + r)/units) +
             t*((Retained.atRow far a b d m + r)/units)) :
    p/4 < bound := by
  apply lt_of_not_ge
  intro h
  obtain ⟨t,ht,hu,eq⟩ := Retained.located constants.2.2.1
    (by linarith only [h] : 4*bound ≤ p) hp
  obtain ⟨lo,hi⟩ := both ha hab hm
  have q := Retained.segment (lt_of_le_of_lt (row near c m w hw hc) lo)
    (lt_of_le_of_lt (row far d m w hw hd) hi) ht hu
  exact (lt_irrefl p) ((lt_of_le_of_lt (he t ht hu eq) q).trans_le eq.ge)

end
end Cloning.Short
