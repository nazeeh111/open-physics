import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interactive feedback and heralded tests

A test has positive success probability `p`, conditional Bell score `f`
and joint score `h = p*f`. A binary public tree records Alice's conditional
probabilities given the indicated replies. Bob's bits carry no assigned
probabilities here. His whole compatible branch is charged once, through
the leaf's `p`. Impossible paths may be omitted. The total actual mass is a
separate normalization condition.

This file works with the resulting classical probabilities. The reductions
from local quantum operations to such paths, and from an isotropic twirl to
the scalar projection formula, are physical inputs from feedback/main.tex.
`Delivery.cost_identity` proves equality of lower bounds under the two
explicit physical closure assumptions. `BudgetModel.exponent_formula`
gives the infimum of the single-test profiles as a genuine limit, with
the additional mixing, repetition and dimension-reduction assumptions
listed in `BudgetModel`. `BudgetModel.exponent_positive` and
`BudgetModel.cost_line` use projection closure to locate the threshold.
Logarithms are natural, with factors of `log 2` converting bits to nats.
-/

noncomputable section
open Real Filter Topology
namespace QubitCapacity.Feedback

structure Test where
  p : ℝ
  f : ℝ
  p_pos : 0 < p
  p_le : p ≤ 1
  f_nonneg : 0 ≤ f
  f_le : f ≤ 1

def Test.h (t : Test) := t.p * t.f

theorem Test.h_le (t : Test) : t.h ≤ t.p :=
  mul_le_of_le_one_right t.p_pos.le t.f_le

theorem Test.h_nonneg (t : Test) : 0 ≤ t.h :=
  mul_nonneg t.p_pos.le t.f_nonneg

def tilt (b : ℝ) := b / (1 + b)

def Passes (d b : ℝ) (t : Test) : Prop := t.h ≤ (t.p / d) ^ tilt b

variable {b d : ℝ}

private theorem tilt_pos (hb : 0 < b) : 0 < tilt b := by
  unfold tilt
  positivity

private theorem tilt_lt_one (hb : 0 < b) : tilt b < 1 := by
  unfold tilt
  rw [div_lt_iff₀ (by linarith : 0 < 1 + b)]
  linarith

theorem log_criterion (hd : 1 < d) (hb : 0 < b) (t : Test) (hf : 0 < t.f) :
    Passes d b t ↔ b * log (d * t.f) ≤ -log t.h := by
  have hd0 : 0 < d := by linarith
  have hp := t.p_pos
  unfold Passes Test.h tilt
  rw [← log_le_log_iff (mul_pos hp hf) (by positivity), log_rpow (by positivity),
    log_div hp.ne' hd0.ne', log_mul hp.ne' hf.ne', log_mul hd0.ne' hf.ne',
    div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + b)]
  constructor <;> intro h <;> linarith only [h]

/-- The ratio test needs only branches of strictly positive gain. -/
theorem ratio_criterion (hd : 1 < d) (hb : 0 < b) (t : Test) :
    Passes d b t ↔ (1 < d * t.f → b ≤ -log t.h / log (d * t.f)) := by
  have hd0 : 0 < d := by linarith
  by_cases hf : 0 < t.f
  · rw [log_criterion hd hb t hf]
    by_cases hg : 1 < d * t.f
    · rw [le_div_iff₀ (log_pos hg)]
      exact ⟨fun h _ => h, fun h => h hg⟩
    · have h0 := log_nonpos (mul_pos hd0 hf).le (le_of_not_gt hg)
      have h1 := log_nonpos t.h_nonneg (t.h_le.trans t.p_le)
      exact iff_of_true (le_trans (mul_nonpos_of_nonneg_of_nonpos hb.le h0)
        (neg_nonneg.mpr h1)) (fun h => (hg h).elim)
  · have h0 : t.f = 0 := le_antisymm (le_of_not_gt hf) t.f_nonneg
    have hp := t.p_pos
    unfold Passes Test.h
    rw [h0, mul_zero, mul_zero]
    exact iff_of_true (by positivity) (fun h => by linarith)

structure Path where
  test : Test
  a : ℝ
  a_nonneg : 0 ≤ a
  bits : ℕ

namespace Path

def mass (i : Path) := i.a * i.test.p
def score (i : Path) := i.a * i.test.h
def spent (i : Path) := i.mass * i.bits
def weight (i : Path) := i.a / 2 ^ i.bits
def surprise (i : Path) := i.mass * (-log i.test.p)

def scale (w : ℝ) (hw : 0 ≤ w) (i : Path) : Path :=
  {i with a := w * i.a, a_nonneg := mul_nonneg hw i.a_nonneg}

def charge (i : Path) : Path := {i with bits := i.bits + 1}

theorem mass_nonneg (i : Path) : 0 ≤ i.mass :=
  mul_nonneg i.a_nonneg i.test.p_pos.le

theorem weight_charge (i : Path) : i.charge.weight = (1/2) * i.weight := by
  unfold weight charge
  dsimp
  rw [pow_succ]
  ring

theorem weight_scale (w : ℝ) (hw : 0 ≤ w) (i : Path) :
    (i.scale w hw).weight = w * i.weight := by
  change w * i.a / 2 ^ i.bits = w * (i.a / 2 ^ i.bits)
  ring

end Path

/-- Alice may split again after any Bob bit. A cut removes unused or
impossible paths, so the Kraft sum may be strictly less than one. -/
inductive Tree where
  | cut
  | leaf (test : Test)
  | alice (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) (left right : Tree)
  | bob (left right : Tree)

def Tree.paths : Tree → List Path
  | .cut => []
  | .leaf t => [⟨t, 1, zero_le_one, 0⟩]
  | .alice w hw hw' l r => l.paths.map (Path.scale w hw) ++
      r.paths.map (Path.scale (1 - w) (sub_nonneg.mpr hw'))
  | .bob l r => (l.paths ++ r.paths).map Path.charge

def total (L : List Path) (g : Path → ℝ) := (L.map g).sum

private theorem total_add (L : List Path) (f g : Path → ℝ) :
    total L (fun i => f i + g i) = total L f + total L g :=
  List.sum_map_add

private theorem total_mul (L : List Path) (r : ℝ) (f : Path → ℝ) :
    total L (fun i => r * f i) = r * total L f :=
  List.sum_map_mul_left L f r

private theorem total_mono {L : List Path} {f g : Path → ℝ}
    (h : ∀ i ∈ L, f i ≤ g i) : total L f ≤ total L g :=
  List.sum_le_sum h

/-- Fair simulated bits give a subprobability even with adaptive turns. -/
theorem Tree.kraft (T : Tree) : total T.paths Path.weight ≤ 1 := by
  induction T with
  | cut => simp [paths, total]
  | leaf t => simp [paths, total, Path.weight]
  | alice w hw hw' l r hl hr =>
    unfold total at *
    simp only [paths, List.map_append, List.map_map, Function.comp_def,
      Path.weight_scale, List.sum_append, List.sum_map_mul_left]
    linarith only [mul_le_mul_of_nonneg_left hl hw,
      mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hw')]
  | bob l r hl hr =>
    unfold total at *
    simp only [paths, List.map_map, Function.comp_def, Path.weight_charge,
      List.sum_map_mul_left, List.map_append, List.sum_append]
    linarith only [hl, hr]

/-- Normalization is for the actual experiment, not the fair-bit simulation. -/
structure Protocol where
  tree : Tree
  normalized : total tree.paths Path.mass = 1

namespace Protocol

def F (T : Protocol) := total T.tree.paths Path.score
def expected (T : Protocol) := total T.tree.paths Path.spent
def A (T : Protocol) := total T.tree.paths Path.a
def Capped (T : Protocol) (c : ℕ) := ∀ i ∈ T.tree.paths, i.bits ≤ c
def Valid (T : Protocol) (d b : ℝ) := ∀ i ∈ T.tree.paths, Passes d b i.test

theorem one_le_A (T : Protocol) : 1 ≤ T.A := by
  calc
    1 = total T.tree.paths Path.mass := T.normalized.symm
    _ ≤ T.A := total_mono fun i _ => mul_le_of_le_one_right i.a_nonneg i.test.p_le

theorem A_le (T : Protocol) {c : ℕ} (hc : T.Capped c) : T.A ≤ 2 ^ c := by
  calc
    T.A ≤ total T.tree.paths (fun i => 2 ^ c * i.weight) := by
      apply total_mono
      intro i hi
      unfold Path.weight
      rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm i.a]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hc i hi)) i.a_nonneg
    _ ≤ 2 ^ c := by
      rw [total_mul]
      exact mul_le_of_le_one_right (by positivity) T.tree.kraft

theorem F_le_one (T : Protocol) : T.F ≤ 1 := by
  calc
    T.F ≤ total T.tree.paths Path.mass :=
      total_mono fun i _ => mul_le_mul_of_nonneg_left i.test.h_le i.a_nonneg
    _ = 1 := T.normalized

/-- The pathwise logarithmic inequality includes the Kraft slack. -/
private theorem path_surprise (i : Path) :
    i.surprise + i.mass ≤ log 2 * i.spent + i.weight := by
  have hp := i.test.p_pos
  have h2 : 0 < (2 : ℝ) ^ i.bits := by positivity
  have h := log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hp h2))
  rw [log_inv, log_mul hp.ne' h2.ne', log_pow] at h
  have h' := mul_le_mul_of_nonneg_left h i.mass_nonneg
  have eq : i.mass * (i.test.p * 2 ^ i.bits)⁻¹ = i.weight := by
    unfold Path.mass Path.weight
    field_simp
    ring
  unfold Path.surprise Path.spent
  linarith only [h', eq]

/-- Nonnegativity of the path relative entropy, in nats. -/
theorem expected_surprise (T : Protocol) :
    total T.tree.paths Path.surprise ≤ log 2 * T.expected := by
  have h := total_mono (L := T.tree.paths)
    (f := fun i => i.surprise + i.mass)
    (g := fun i => log 2 * i.spent + i.weight) (fun i _ => path_surprise i)
  rw [total_add, total_add, total_mul, T.normalized] at h
  unfold expected
  linarith only [h, T.tree.kraft]

end Protocol

/-- A branch score bound from weighted AM-GM. The second term accounts for
the Alice mass of that leaf, divided by the size of Bob's alphabet. -/
private theorem fixed_path (hd : 1 < d) (hb : 0 < b) {B : ℝ} (hB : 0 < B)
    (i : Path) (hi : Passes d b i.test) :
    i.score ≤ (B * (1 / (B * d)) ^ tilt b) *
      (tilt b * i.mass + ((1 - tilt b) / B) * i.a) := by
  have hd0 : 0 < d := by linarith
  have hp := i.test.p_pos
  have ha := i.a_nonneg
  have hu := geom_mean_le_arith_mean2_weighted (tilt_pos hb).le
    (sub_nonneg.mpr (tilt_lt_one hb).le) (mul_pos hB hp).le (zero_le_one : (0:ℝ) ≤ 1)
    (by ring)
  rw [one_rpow, mul_one, mul_one] at hu
  calc
    i.score ≤ i.a * (i.test.p / d) ^ tilt b := mul_le_mul_of_nonneg_left hi ha
    _ = i.a * (1 / (B * d)) ^ tilt b * (B * i.test.p) ^ tilt b := by
      rw [mul_assoc, ← mul_rpow (by positivity) (by positivity),
        show (1 : ℝ) / (B * d) * (B * i.test.p) = i.test.p / d by field_simp; ring]
    _ ≤ i.a * (1 / (B * d)) ^ tilt b *
        (tilt b * (B * i.test.p) + (1 - tilt b)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by
      unfold Path.mass
      field_simp
      ring

/-- Finite worst-case converse, with the exponent written using natural logs. -/
theorem Protocol.worst_case (T : Protocol) {c : ℕ} (hc : T.Capped c)
    (hd : 1 < d) (hb : 0 < b) (ht : T.Valid d b) :
    T.F ≤ exp ((c * log 2 - b * log d) / (1 + b)) := by
  let B : ℝ := 2 ^ c
  have hB : 0 < B := by unfold B; positivity
  have hd0 : 0 < d := by linarith
  have hA : T.A ≤ B := T.A_le hc
  have hsmall : tilt b + (1 - tilt b) / B * T.A ≤ 1 := by
    have hcoef := div_nonneg (sub_nonneg.mpr (tilt_lt_one hb).le) hB.le
    have h := mul_le_mul_of_nonneg_left hA hcoef
    rw [div_mul_cancel₀ _ hB.ne'] at h
    linarith only [h]
  calc
    T.F ≤ total T.tree.paths (fun i => (B * (1 / (B * d)) ^ tilt b) *
        (tilt b * i.mass + ((1 - tilt b) / B) * i.a)) :=
      total_mono (fun i hi => fixed_path hd hb hB i (ht i hi))
    _ ≤ B * (1 / (B * d)) ^ tilt b := by
      rw [total_mul, total_add, total_mul, total_mul, T.normalized, mul_one]
      exact mul_le_of_le_one_right (by positivity) hsmall
    _ = _ := by
      apply Real.log_injOn_pos (by exact Set.mem_Ioi.mpr (by positivity))
        (by exact Set.mem_Ioi.mpr (by positivity))
      rw [log_mul hB.ne' (by positivity), log_rpow (by positivity),
        log_div one_ne_zero (by positivity), log_one, log_mul hB.ne' hd0.ne',
        log_exp, show log B = c * log 2 from log_pow 2 c]
      unfold tilt
      field_simp
      ring

def baseline (d b : ℝ) := d ^ (-tilt b)

theorem baseline_lt_one (hd : 1 < d) (hb : 0 < b) : baseline d b < 1 := by
  have hd0 : 0 < d := by linarith
  unfold baseline
  rw [rpow_def_of_pos hd0, exp_lt_one_iff]
  exact mul_neg_of_pos_of_neg (log_pos hd) (neg_neg_of_pos (tilt_pos hb))

private theorem log_chord {δ f : ℝ} (hd0 : 0 < δ) (hd1 : δ < 1)
    (hf0 : δ ≤ f) (hf1 : f ≤ 1) :
    (1 - f) * log δ ≤ (1 - δ) * log f := by
  have hδ := sub_pos.mpr hd1
  have ha := div_nonneg (sub_nonneg.mpr hf1) hδ.le
  have hb := div_nonneg (sub_nonneg.mpr hf0) hδ.le
  have hab : (1 - f) / (1 - δ) + (f - δ) / (1 - δ) = 1 := by
    rw [← add_div, show 1 - f + (f - δ) = 1 - δ by ring, div_self hδ.ne']
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr hd0) (Set.mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1)) ha hb hab
  have heq : (1 - f) / (1 - δ) * δ + (f - δ) / (1 - δ) * 1 = f := by
    field_simp
    ring
  simp only [smul_eq_mul, heq, log_one, mul_zero, add_zero] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h
  linarith only [h]

/-- The chord argument also covers zero conditional score. -/
theorem branch_chord (hd : 1 < d) (hb : 0 < b) (t : Test) (ht : Passes d b t) :
    t.f ≤ baseline d b + ((1 - baseline d b) / (b * log d)) * (-log t.p) := by
  have hd0 : 0 < d := by linarith
  have hbase : 0 < baseline d b := by unfold baseline; positivity
  have hl := baseline_lt_one hd hb
  have hden := mul_pos hb (log_pos hd)
  by_cases hf : baseline d b ≤ t.f
  · have hc := log_chord hbase hl hf t.f_le
    have hf0 := hbase.trans_le hf
    have hx := (log_criterion hd hb t hf0).mp ht
    rw [Test.h, log_mul hd0.ne' hf0.ne', log_mul t.p_pos.ne' hf0.ne'] at hx
    have he : (1 + b) * log (baseline d b) = -(b * log d) := by
      unfold baseline tilt
      rw [log_rpow hd0]
      field_simp
      ring
    have h1 := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hl.le)
    have h2 := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 1 + b)
    rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ hden]
    linarith only [h1, h2, congrArg (fun z => (1 - t.f) * z) he]
  · exact (le_of_not_ge hf).trans (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg (sub_nonneg.mpr hl.le) hden.le)
        (neg_nonneg.mpr (log_nonpos t.p_pos.le t.p_le))))

/-- Finite expected-length converse with unrestricted interaction. -/
theorem Protocol.average_case (T : Protocol) (hd : 1 < d) (hb : 0 < b)
    (ht : T.Valid d b) :
    T.F ≤ baseline d b + (1 - baseline d b) * (T.expected * log 2 / (b * log d)) := by
  let k := (1 - baseline d b) / (b * log d)
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr (baseline_lt_one hd hb).le)
    (mul_pos hb (log_pos hd)).le
  calc
    T.F ≤ total T.tree.paths (fun i => baseline d b * i.mass + k * i.surprise) := by
      apply total_mono
      intro i hi
      have h := mul_le_mul_of_nonneg_left (branch_chord hd hb i.test (ht i hi)) i.mass_nonneg
      unfold Path.score Test.h Path.surprise Path.mass k
      unfold Path.mass at h
      linarith only [h]
    _ ≤ baseline d b + k * (log 2 * T.expected) := by
      rw [total_add, total_mul, total_mul, T.normalized, mul_one]
      exact add_le_add_left (mul_le_mul_of_nonneg_left T.expected_surprise hk) _
    _ = _ := by unfold k; ring

/-! ## Fixed budget and one-reply lists -/

/-- A single test's contribution to the finite-budget envelope. -/
def value (c : ℕ) (t : Test) := min t.f (2 ^ c * t.h)

/-- Change the success probability to exactly one over the list length.
Thin high-probability successes. Otherwise count enough failures with
zero Bell contribution to reach the prescribed probability. -/
def equalize (c : ℕ) (t : Test) : Test where
  p := 1 / 2 ^ c
  f := value c t
  p_pos := by positivity
  p_le := div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  f_nonneg := le_min t.f_nonneg (mul_nonneg (by positivity) t.h_nonneg)
  f_le := (min_le_left _ _).trans t.f_le

theorem equalize_thin (c : ℕ) (t : Test) (hp : 1 / 2 ^ c ≤ t.p) :
    (equalize c t).f = t.f := by
  have h := (div_le_iff₀ (by positivity : 0 < (2:ℝ) ^ c)).mp hp
  change min t.f _ = _
  apply min_eq_left
  unfold Test.h
  linarith only [mul_le_mul_of_nonneg_right h t.f_nonneg]

theorem equalize_pad (c : ℕ) (t : Test) (hp : t.p ≤ 1 / 2 ^ c) :
    (equalize c t).h = t.h := by
  have h := (le_div_iff₀ (by positivity : 0 < (2:ℝ) ^ c)).mp hp
  change 1 / 2 ^ c * min t.f (2 ^ c * t.h) = _
  have hx : 2 ^ c * t.h ≤ t.f := by
    unfold Test.h
    linarith only [mul_le_mul_of_nonneg_right h t.f_nonneg]
  rw [min_eq_right hx]
  field_simp

/-- The quantum mixing step need only approximate the two scalar moments.
No assumption that the limiting decoder is attained is needed. -/
def Approximates (T : Protocol) (u : ℕ → Test) : Prop :=
  Tendsto (fun n => (u n).p) atTop (𝓝 (1 / T.A)) ∧
  Tendsto (fun n => (u n).h) atTop (𝓝 (T.F / T.A))

theorem Protocol.budget_upper (T : Protocol) {c : ℕ} (hc : T.Capped c)
    {u : ℕ → Test} (hu : Approximates T u) {U : ℝ} (hU : ∀ n, value c (u n) ≤ U) :
    T.F ≤ U := by
  have hA : 0 < T.A := zero_lt_one.trans_le T.one_le_A
  have hf : 0 ≤ T.F := by
    have h := ge_of_tendsto hu.2 (Eventually.of_forall fun n => (u n).h_nonneg)
    rwa [le_div_iff₀ hA, zero_mul] at h
  have hlim := (hu.2.div hu.1 (by positivity)).min
    (hu.2.const_mul ((2:ℝ) ^ c))
  have hs : ∀ᶠ n in atTop, min ((u n).h / (u n).p) (2 ^ c * (u n).h) ≤ U := by
    apply Eventually.of_forall
    intro n
    rw [show (u n).h / (u n).p = (u n).f by
      unfold Test.h
      exact mul_div_cancel_left₀ _ (u n).p_pos.ne']
    exact hU n
  have h := le_of_tendsto hlim hs
  have he : T.F / T.A / (1 / T.A) = T.F := by field_simp
  have hx : T.F ≤ 2 ^ c * (T.F / T.A) := by
    rw [← mul_div_assoc, le_div_iff₀ hA, mul_comm T.F]
    exact mul_le_mul_of_nonneg_right (T.A_le hc) hf
  rwa [he, min_eq_left hx] at h

/-- With a zero-score fallback, the score of the first winner is given by
this recursion. Each extra try pays the preceding failure probability. -/
def firstWinner (p f : ℝ) : ℕ → ℝ
  | 0 => 0
  | M + 1 => p * f + (1 - p) * firstWinner p f M

theorem firstWinner_formula (p f : ℝ) (M : ℕ) :
    firstWinner p f M = (1 - (1 - p)^M) * f := by
  induction M with
  | zero => simp [firstWinner]
  | succ M ih => rw [firstWinner, ih, pow_succ]; ring

theorem miss_bound {p : ℝ} (hp : p ≤ 1) (M : ℕ) :
    (1 - p)^M ≤ exp (-(M * p)) := by
  rw [← mul_neg, exp_nat_mul]
  apply pow_le_pow_left₀ (sub_nonneg.mpr hp)
  linarith only [add_one_le_exp (-p)]

def fraction (c : ℕ) : ℝ := 1 - (1 - 1 / (2:ℝ)^c) ^ (2^c : ℕ)

theorem fraction_lower (c : ℕ) : 1 - exp (-1) ≤ fraction c := by
  apply sub_le_sub_left
  have h := miss_bound (p := 1 / 2 ^ c) (div_le_self zero_le_one
    (one_le_pow₀ (by norm_num))) (2 ^ c)
  push_cast at h
  rwa [mul_one_div_cancel (by positivity : (2:ℝ) ^ c ≠ 0)] at h

theorem budget_list (c : ℕ) (t : Test) :
    firstWinner (equalize c t).p (equalize c t).f (2 ^ c) =
      fraction c * value c t := by
  rw [firstWinner_formula]
  rfl

/-- The two-sided finite-budget bound for suprema. `mix` is the channel
label construction. `list` says finite supply can approximate the explicit
one-reply recursion arbitrarily closely. Neither premise contains either
supremum. The theorem does not assume compactness or optimal decoders. -/
theorem finite_budget (c : ℕ) (tests : Set Test) (runs : Set Protocol)
    (cap : ∀ T ∈ runs, T.Capped c)
    (mix : ∀ T ∈ runs, ∃ u : ℕ → Test, (∀ n, u n ∈ tests) ∧ Approximates T u)
    (list : ∀ t ∈ tests, ∀ ε : ℝ, 0 < ε → ∃ T ∈ runs,
      firstWinner (equalize c t).p (equalize c t).f (2 ^ c) ≤ T.F + ε)
    {U F : ℝ} (hU : IsLUB (value c '' tests) U) (hF : IsLUB (Protocol.F '' runs) F) :
    fraction c * U ≤ F ∧ F ≤ U := by
  constructor
  · have hpos : 0 < fraction c := lt_of_lt_of_le
      (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0))) (fraction_lower c)
    rw [mul_comm, ← le_div_iff₀ hpos]
    apply hU.2
    rintro _ ⟨t, ht, rfl⟩
    rw [le_div_iff₀ hpos, mul_comm, ← budget_list]
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨T, hT, h⟩ := list t ht ε hε
    exact h.trans (add_le_add_right (hF.1 ⟨T, hT, rfl⟩) _)
  · apply hF.2
    rintro _ ⟨T, hT, rfl⟩
    obtain ⟨u, hu, h⟩ := mix T hT
    exact T.budget_upper (cap T hT) h (fun n => hU.1 ⟨u n, hu n, rfl⟩)

/-! ## Projection and list scaling -/

/-- Success probability and Bell contribution after the matching projections,
conditioned only on Alice's pass. Here `P` and `G` already include the powers
from independent repetition, and `k` of `L` coordinates are retained. -/
def projectProb (P G L k : ℝ) :=
  P * (G + (1 - G) * ((L * k - 1) / (L^2 - 1)))

def projectScore (P G L k : ℝ) :=
  P * (G + (1 - G) * ((L - k) / (k * (L^2 - 1))))

theorem projection_example :
    projectProb 1 ((1 - 4873/20000)^2) 4 2 = 771768172/1000000000 ∧
    projectScore 1 ((1 - 4873/20000)^2) 4 2 = 600594301/1000000000 := by
  norm_num [projectProb, projectScore]

theorem projection_bounds {P G L k : ℝ} (hP : 0 ≤ P) (hP1 : P ≤ 1)
    (hG : 0 ≤ G) (hG1 : G ≤ 1) (hL : 1 < L) (hk : 1 ≤ k) (hkL : k ≤ L) :
    P * G ≤ projectScore P G L k ∧ projectScore P G L k ≤ projectProb P G L k ∧
    projectProb P G L k ≤ 1 ∧ projectProb P G L k ≤ P * (G + k / L) := by
  have hL0 : 0 < L := by linarith
  have hk0 : 0 < k := by linarith
  have hden : 0 < L^2 - 1 := by nlinarith
  have hr : 0 ≤ (L * k - 1) / (L^2 - 1) :=
    div_nonneg (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hL.le hk)) hden.le
  have hrl : (L * k - 1) / (L^2 - 1) ≤ k / L := by
    rw [div_le_div_iff₀ hden hL0]
    linarith only [hkL]
  have hrr := hrl.trans ((div_le_one hL0).mpr hkL)
  have hcmp : (L - k) / (k * (L^2 - 1)) ≤ (L * k - 1) / (L^2 - 1) := by
    rw [← div_div, div_le_div_iff_of_pos_right hden, div_le_iff₀ hk0]
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ k^2 by nlinarith) hL0.le
    linarith only [h]
  unfold projectScore projectProb
  refine ⟨mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) hP,
    mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hP, ?_,
    mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hP⟩
  · exact mul_nonneg (sub_nonneg.mpr hG1) (div_nonneg (sub_nonneg.mpr hkL) (by positivity))
  · exact mul_le_mul_of_nonneg_left hcmp (sub_nonneg.mpr hG1)
  · have h := mul_le_of_le_one_right (sub_nonneg.mpr hG1) hrr
    exact (mul_le_of_le_one_right hP (by linarith only [h])).trans hP1
  · exact (mul_le_of_le_one_left hr (by linarith only [hG])).trans hrl

/-- A fixed-length code includes one failure symbol in addition to the indices. -/
def candidates (h : ℝ) (m : ℕ) := ⌈(m : ℝ) / h^m⌉₊
def replyBits (h : ℝ) (m : ℕ) := ⌈log ((candidates h m : ℝ) + 1) / log 2⌉₊
def outputBits (g : ℝ) (m : ℕ) := ⌊(m : ℝ) * (log g / log 2) - √(m : ℝ)⌋₊
def attenuation (m : ℕ) := exp (-(√(m : ℝ) * log 2))

theorem reply_fits (h : ℝ) (m : ℕ) :
    candidates h m + 1 ≤ (2 : ℕ) ^ replyBits h m := by
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hle : (candidates h m : ℝ) + 1 ≤ (2:ℝ) ^ replyBits h m := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow]
    exact (div_le_iff₀ h2).mp (Nat.le_ceil _)
  exact_mod_cast hle

theorem winner_probability {h p : ℝ} (hh : 0 < h) (m : ℕ) (hp : h^m ≤ p) (hp1 : p ≤ 1) :
    1 - exp (-(m : ℝ)) ≤ 1 - (1 - p) ^ candidates h m := by
  have h0 : 0 < h^m := pow_pos hh _
  have h1 : (m : ℝ) ≤ (candidates h m : ℝ) * h^m :=
    (div_le_iff₀ h0).mp (Nat.le_ceil _)
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
  exact sub_le_sub_left ((miss_bound hp1 _).trans (exp_le_exp.mpr (neg_le_neg h2))) _

theorem output_bound {g : ℝ} (hg : 0 < g) (m : ℕ)
    (hm : 0 ≤ (m : ℝ) * (log g / log 2) - √(m : ℝ)) :
    (2 : ℝ) ^ outputBits g m ≤ g^m * attenuation m := by
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  unfold attenuation
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow,
    log_mul (by positivity) (by positivity), log_pow, log_exp]
  have h := mul_le_mul_of_nonneg_right (Nat.floor_le hm) h2.le
  rw [sub_mul, mul_assoc, div_mul_cancel₀ _ h2.ne'] at h
  exact h.trans_eq (sub_eq_add_neg _ _)

def projectedP (t : Test) (d : ℝ) (m : ℕ) :=
  projectProb (t.p^m) (t.f^m) (d^m) (2 ^ outputBits (d * t.f) m)
def projectedH (t : Test) (d : ℝ) (m : ℕ) :=
  projectScore (t.p^m) (t.f^m) (d^m) (2 ^ outputBits (d * t.f) m)

/-- The relative projection overhead tends to zero. The same event also
certifies a positive Bell contribution and a probability at most one. -/
theorem projected_bounds (t : Test) (hd : 1 < d) (m : ℕ) (hm : 0 < m)
    (hsize : 0 ≤ (m : ℝ) * (log (d * t.f) / log 2) - √(m : ℝ)) :
    t.h^m ≤ projectedH t d m ∧ projectedH t d m ≤ projectedP t d m ∧
    projectedP t d m ≤ 1 ∧ projectedP t d m ≤ t.h^m * (1 + attenuation m) := by
  have hd0 := zero_lt_one.trans hd
  have hf : 0 < t.f := by
    by_contra h
    have hz := le_antisymm (le_of_not_gt h) t.f_nonneg
    have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
    simp only [hz, mul_zero, log_zero, zero_div, sub_nonneg] at hsize
    exact (not_lt_of_ge hsize) (sqrt_pos.mpr hm0)
  have hL := one_lt_pow₀ hd hm.ne'
  have hL0 := pow_pos hd0 m
  have hK := output_bound (mul_pos hd0 hf) m hsize
  rw [mul_pow, mul_assoc] at hK
  have hf1 : t.f^m ≤ 1 := pow_le_one₀ hf.le t.f_le
  have hat : attenuation m ≤ 1 := exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (sqrt_nonneg _) (log_pos (by norm_num : (1:ℝ) < 2)).le))
  have hkL := hK.trans (mul_le_of_le_one_right hL0.le
    ((mul_le_of_le_one_right (pow_pos hf m).le hat).trans hf1))
  have hk := (div_le_iff₀ hL0).mpr (hK.trans_eq (mul_comm _ _))
  have h := projection_bounds (pow_pos t.p_pos m).le (pow_le_one₀ t.p_pos.le t.p_le)
    (pow_pos hf m).le hf1 hL (one_le_pow₀ (by norm_num)) hkL
  unfold projectedH projectedP Test.h
  rw [mul_pow]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans ?_⟩
  rw [mul_assoc, mul_add (t.f ^ m), mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add_left hk _) (pow_pos t.p_pos m).le

def guaranteed (m : ℕ) :=
  (1 - 1 / (m:ℝ)) * ((1 - exp (-(m:ℝ))) * (1 / (1 + attenuation m)))

/-- Shortfall is the probability Alice exhausts her finite supply. On all
other runs Bob keeps the first winner. Failures are assigned score zero. -/
def listScore (t : Test) (d : ℝ) (m : ℕ) (shortfall : ℝ) :=
  (1 - shortfall) * firstWinner (projectedP t d m)
    (projectedH t d m / projectedP t d m) (candidates t.h m)

theorem list_score_bounds (t : Test) (hd : 1 < d) (hh : 0 < t.h)
    (m : ℕ) (hm : 0 < m) (hsize : 0 ≤ (m : ℝ) * (log (d * t.f) / log 2) - √(m : ℝ))
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / (m:ℝ)) :
    guaranteed m ≤ listScore t d m s ∧ listScore t d m s ≤ 1 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := projected_bounds t hd m hm hsize
  have hH := (pow_pos hh m).trans_le h₁
  have hP := hH.trans_le h₂
  have hF : 1 / (1 + attenuation m) ≤ projectedH t d m / projectedP t d m := by
    have hpos : 0 < attenuation m := exp_pos _
    rw [div_le_div_iff₀ (by positivity) hP, one_mul]
    exact h₄.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  have hW := winner_probability hh m (h₁.trans h₂) h₃
  have hW0 : 0 ≤ 1 - exp (-(m:ℝ)) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _)))
  have hW1 := sub_le_self (1:ℝ) (pow_nonneg (sub_nonneg.mpr h₃) (candidates t.h m))
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 := sub_nonneg.mpr (div_le_self (zero_le_one : (0:ℝ) ≤ 1) hm1)
  have hss := sub_le_sub_left hs' 1
  have hat : 0 < attenuation m := exp_pos _
  unfold guaranteed listScore
  rw [firstWinner_formula]
  constructor
  · exact mul_le_mul hss (mul_le_mul hW hF (by positivity) (hW0.trans hW))
      (mul_nonneg hW0 (by positivity)) (hm0.trans hss)
  · have hf := (div_le_one hP).mpr h₂
    exact (mul_le_of_le_one_right (hm0.trans hss)
      ((mul_le_of_le_one_right (hW0.trans hW) hf).trans hW1)).trans (sub_le_self _ hs)

/-! ## Limits with the integer rounding retained -/

private theorem nat_top : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

private theorem sqrt_top : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop := by
  simp only [sqrt_eq_rpow]
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp nat_top

private theorem one_over_m : Tendsto (fun m : ℕ => 1 / (m:ℝ)) atTop (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp nat_top

private theorem root_over_m : Tendsto (fun m : ℕ => √(m:ℝ) / (m:ℝ)) atTop (𝓝 0) := by
  apply (tendsto_inv_atTop_zero.comp sqrt_top).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hs := sqrt_pos.mpr hm'
  change (√(m:ℝ))⁻¹ = _
  field_simp

theorem eventually_fits {g : ℝ} (hg : 1 < g) :
    ∀ᶠ m : ℕ in atTop, 0 ≤ (m:ℝ) * (log g / log 2) - √(m:ℝ) := by
  have hpos := div_pos (log_pos hg) (log_pos (by norm_num : (1:ℝ) < 2))
  filter_upwards [root_over_m.eventually (gt_mem_nhds hpos), eventually_gt_atTop 0]
    with m h hm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  exact sub_nonneg.mpr (((div_lt_iff₀ hm').mp h).le.trans_eq (mul_comm _ _))

theorem output_rate {g : ℝ} (hg : 1 < g) :
    Tendsto (fun m : ℕ => (outputBits g m : ℝ) / m) atTop (𝓝 (log g / log 2)) := by
  have hlo := ((tendsto_const_nhds (x := log g / log 2)).sub root_over_m).sub one_over_m
  simp only [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    have hl := Nat.lt_floor_add_one ((m:ℝ) * (log g / log 2) - √(m:ℝ))
    unfold outputBits
    rw [le_div_iff₀ hm', sub_mul, sub_mul, div_mul_cancel₀ _ hm'.ne',
      div_mul_cancel₀ _ hm'.ne']
    linarith only [hl]
  · filter_upwards [eventually_gt_atTop 0, eventually_fits hg] with m hm hx
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    rw [div_le_iff₀ hm', mul_comm]
    exact (Nat.floor_le hx).trans (sub_le_self _ (sqrt_nonneg _))

theorem output_grows {g : ℝ} (hg : 1 < g) :
    Tendsto (fun m : ℕ => (outputBits g m : ℝ)) atTop atTop := by
  have hpos := div_pos (log_pos hg) (log_pos (by norm_num : (1:ℝ) < 2))
  apply (nat_top.atTop_mul_pos hpos (output_rate hg)).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact mul_div_cancel₀ _ (by exact_mod_cast hm.ne' : (m:ℝ) ≠ 0)

theorem reply_bounds {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {m : ℕ} (hm : 0 < m) :
    m * (-log h / log 2) ≤ (replyBits h m : ℝ) ∧
    (replyBits h m : ℝ) ≤ m * (-log h / log 2) + (log 3 + log m) / log 2 + 1 := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 := zero_lt_one.trans_le hm1
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hpow := pow_pos hh m
  have hpow1 : h^m ≤ 1 := pow_le_one₀ hh.le hh1
  have hmdiv : 1 ≤ (m:ℝ) / h^m := (one_le_div hpow).mpr (hpow1.trans hm1)
  have hlo : 1 / h^m ≤ (candidates h m : ℝ) + 1 :=
    (div_le_div_of_nonneg_right hm1 hpow.le).trans
      ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))
  have hhi : (candidates h m : ℝ) + 1 ≤ 3 * m / h^m := by
    have h' := Nat.ceil_lt_add_one (zero_le_one.trans hmdiv)
    unfold candidates
    rw [mul_div_assoc]
    linarith only [h', hmdiv]
  have hlog := log_le_log (by positivity) hlo
  have hlog' := log_le_log (by positivity) hhi
  rw [log_div one_ne_zero hpow.ne', log_one, log_pow] at hlog
  rw [log_div (by positivity) hpow.ne', log_mul (by norm_num) hm0.ne', log_pow] at hlog'
  constructor
  · refine le_trans ?_ (Nat.le_ceil (log ((candidates h m : ℝ) + 1) / log 2))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hlog]) h2.le
  · have hnonneg : 0 ≤ log ((candidates h m : ℝ) + 1) :=
      log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (candidates h m)])
    refine (Nat.ceil_lt_add_one (div_nonneg hnonneg h2.le)).le.trans ?_
    rw [← mul_div_assoc, ← add_div]
    exact add_le_add_right (div_le_div_of_nonneg_right (by linarith only [hlog']) h2.le) _

theorem reply_rate {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    Tendsto (fun m : ℕ => (replyBits h m : ℝ) / m) atTop (𝓝 (-log h / log 2)) := by
  have hlog : Tendsto (fun m : ℕ => log (m:ℝ) / m) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp nat_top
  have hsmall := ((((one_over_m.const_mul (log 3)).add hlog).div_const (log 2)).add one_over_m)
  have hhi := hsmall.const_add (-log h / log 2)
  simp only [mul_zero, add_zero, zero_div] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    rw [le_div_iff₀ hm', mul_comm]
    exact (reply_bounds hh hh1 hm).1
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    refine (div_le_div_of_nonneg_right (reply_bounds hh hh1 hm).2 hm'.le).trans_eq ?_
    rw [add_div, add_div, mul_div_cancel_left₀ _ hm'.ne']
    ring

theorem guaranteed_tends_to_one : Tendsto guaranteed atTop (𝓝 1) := by
  have he : Tendsto (fun m : ℕ => exp (-(m:ℝ))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp nat_top
  have ha : Tendsto attenuation atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp
      (sqrt_top.atTop_mul_const (log_pos (by norm_num : (1:ℝ) < 2)))
  have h := (one_over_m.const_sub 1).mul
    ((he.const_sub 1).mul ((tendsto_const_nhds (x := (1:ℝ))).div (ha.const_add 1) (by norm_num)))
  simpa only [sub_zero, add_zero, div_one, mul_one] using h

theorem list_reliable (t : Test) (hd : 1 < d) (hg : 1 < d * t.f)
    {s : ℕ → ℝ} (hs : ∀ᶠ m in atTop, 0 ≤ s m ∧ s m ≤ 1 / (m:ℝ)) :
    Tendsto (fun m => listScore t d m (s m)) atTop (𝓝 1) := by
  have hf : 0 < t.f := pos_of_mul_pos_right (zero_lt_one.trans hg) (zero_le_one.trans hd.le)
  have hh : 0 < t.h := mul_pos t.p_pos hf
  have h : ∀ᶠ m in atTop, guaranteed m ≤ listScore t d m (s m) ∧ listScore t d m (s m) ≤ 1 := by
    filter_upwards [eventually_gt_atTop 0, eventually_fits hg, hs] with m hm hm' hs'
    exact list_score_bounds t hd hh m hm hm' hs'.1 hs'.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' guaranteed_tends_to_one
    tendsto_const_nhds (h.mono fun _ h' => h'.1) (h.mono fun _ h' => h'.2)

/-- The constructed sequence achieves the same ratio as the converse,
with an integer number of output ebits and one fixed-size reply. -/
theorem list_cost (t : Test) (hd : 1 < d) (hg : 1 < d * t.f) :
    Tendsto (fun m => (replyBits t.h m : ℝ) / outputBits (d * t.f) m)
      atTop (𝓝 (-log t.h / log (d * t.f))) := by
  have hf : 0 < t.f := pos_of_mul_pos_right (zero_lt_one.trans hg) (zero_le_one.trans hd.le)
  have hh : 0 < t.h := mul_pos t.p_pos hf
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have h := (reply_rate hh (t.h_le.trans t.p_le)).div (output_rate hg)
    (div_pos (log_pos hg) h2).ne'
  rw [div_div_div_cancel_right₀ h2.ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact div_div_div_cancel_right₀ (by exact_mod_cast hm.ne' : (m:ℝ) ≠ 0) _ _

/-! ## Reliable sequences -/

/-- A finite cutoff suffices to make the union bound for Alice's failed
retry groups arbitrarily small, even if the number of candidates is huge. -/
theorem finite_retries {q ε : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (M : ℕ) (hε : 0 < ε) : ∃ n : ℕ, (M:ℝ) * (1 - q)^n ≤ ε := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hq1)
    (sub_lt_self 1 hq)).const_mul (M:ℝ)
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds hε)).exists.imp (fun _ hn => le_of_lt hn)

theorem Protocol.expected_le_cap (T : Protocol) {c : ℕ} (hc : T.Capped c) :
    T.expected ≤ c := by
  calc
    T.expected ≤ total T.tree.paths (fun i => (c:ℝ) * i.mass) := by
      apply total_mono
      intro i hi
      unfold Path.spent
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc i hi)) i.mass_nonneg
    _ = _ := by rw [total_mul, T.normalized, mul_one]

/-- The rates supplied by all the positive-gain tests in a family. -/
def ratios (S : ℝ → Set Test) : Set ℝ :=
  {r | ∃ d : ℝ, 1 < d ∧ ∃ t ∈ S d, 1 < d * t.f ∧ r = -log t.h / log (d * t.f)}

theorem lower_bound_iff {S : ℝ → Set Test} (hb : 0 < b) :
    b ∈ lowerBounds (ratios S) ↔ ∀ d, 1 < d → ∀ t ∈ S d, Passes d b t := by
  constructor
  · intro h d hd t ht
    rw [ratio_criterion hd hb t]
    exact fun hg => h ⟨d, hd, t, ht, hg, rfl⟩
  · rintro h _ ⟨d, hd, t, ht, hg, rfl⟩
    exact (ratio_criterion hd hb t).mp (h d hd t ht) hg

theorem Protocol.expected_lower (T : Protocol) (hd : 1 < d) (hb : 0 < b)
    (ht : T.Valid d b) :
    b * (T.F - baseline d b) / (1 - baseline d b) ≤ T.expected * log 2 / log d := by
  have h := T.average_case hd hb ht
  rw [← sub_le_iff_le_add', ← mul_div_assoc, le_div_iff₀ (mul_pos hb (log_pos hd))] at h
  rw [div_le_div_iff₀ (sub_pos.mpr (baseline_lt_one hd hb)) (log_pos hd)]
  linarith only [h]

/-- For any sequence of reliable trees, every strict lower bound on the
test ratios is eventually a lower bound on the expected bits per ebit.
The same conclusion holds when the positive-gain family is empty. -/
theorem reliable_converse {S : ℝ → Set Test} (hb : 0 < b) (hS : b ∈ lowerBounds (ratios S))
    (T : ℕ → Protocol) {D : ℕ → ℝ} (hD : Tendsto D atTop atTop)
    (hpaths : ∀ n, ∀ i ∈ (T n).tree.paths, i.test ∈ S (D n))
    (hF : Tendsto (fun n => (T n).F) atTop (𝓝 1)) {r : ℝ} (hr : r < b) :
    ∀ᶠ n in atTop, r < (T n).expected * log 2 / log (D n) := by
  have hbase : Tendsto (fun n => baseline (D n) b) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (tilt_pos hb)).comp hD
  have hlim := ((hF.sub hbase).const_mul b).div (tendsto_const_nhds.sub hbase)
    (by norm_num : (1:ℝ) - 0 ≠ 0)
  simp only [sub_zero, mul_one, div_one] at hlim
  filter_upwards [hD.eventually (eventually_gt_atTop 1), hlim.eventually (lt_mem_nhds hr)]
    with n hd h
  exact lt_of_lt_of_le h ((T n).expected_lower hd hb
    (fun i hi => (lower_bound_iff hb).mp hS (D n) hd _ (hpaths n i hi)))

/-- Realization of each positive-gain rate by the scalar list construction.
The retry cutoff is chosen separately at each block length. -/
theorem achieve_ratio {S : ℝ → Set Test} {r : ℝ} (hr : r ∈ ratios S)
    {q : ℕ → ℝ} (hq : ∀ m, 0 < q m ∧ q m ≤ 1) :
    ∃ d : ℝ, 1 < d ∧ ∃ t ∈ S d, ∃ cutoff : ℕ → ℕ,
      Tendsto (fun m : ℕ => (outputBits (d * t.f) m : ℝ)) atTop atTop ∧
      Tendsto (fun m => (replyBits t.h m : ℝ) / outputBits (d * t.f) m) atTop (𝓝 r) ∧
      Tendsto (fun m => listScore t d m
        ((candidates t.h m : ℝ) * (1 - q m) ^ cutoff m)) atTop (𝓝 1) := by
  obtain ⟨d, hd, t, ht, hg, rfl⟩ := hr
  have hex : ∀ m : ℕ, ∃ k : ℕ, (candidates t.h m : ℝ) * (1 - q m)^k ≤ 1 / ((m:ℝ) + 1) :=
    fun m => finite_retries (hq m).1 (hq m).2 _ (by positivity)
  choose k hk using hex
  refine ⟨d, hd, t, ht, k, output_grows hg, list_cost t hd hg, list_reliable t hd hg ?_⟩
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr (hq m).2) _),
    (hk m).trans (one_div_le_one_div_of_le hm' (le_add_of_nonneg_right zero_le_one))⟩

/-! ## The infimum identity

We separate two physical closure properties from the real analysis.
Projecting a repeated and twirled test supplies a new test with the stated
two moments. A finite independent list can approximate its first-winner
recursion using one codeword per candidate and one for failure. -/

abbrev Runs := ℝ → ℕ → Set Protocol

structure Delivery (S : ℝ → Set Test) (R : Runs) : Prop where
  paths : ∀ D c, ∀ T ∈ R D c, ∀ i ∈ T.tree.paths, i.test ∈ S D
  cap : ∀ D c, ∀ T ∈ R D c, T.Capped c
  project : ∀ d, 1 < d → ∀ t ∈ S d, 1 < d * t.f → ∀ m : ℕ, 0 < m →
    1 < (2:ℝ) ^ outputBits (d * t.f) m →
    ∃ u ∈ S (2 ^ outputBits (d * t.f) m),
      u.p = projectedP t d m ∧ u.h = projectedH t d m
  supply : ∀ D, 1 < D → ∀ u ∈ S D, ∀ M c : ℕ, M + 1 ≤ 2^c →
    ∀ ε : ℝ, 0 < ε → ∃ T ∈ R D c, firstWinner u.p u.f M ≤ T.F + ε

/-- An upper bound on the limsup rate is expressed by eventual inequalities
at every larger rate. `G` is a lower bound on the achieved score, `C` an
upper bound on the charge. If `peak` is true, charge the declared cap. -/
def reliableRates (R : Runs) (peak : Bool) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ D C G : ℕ → ℝ, Tendsto D atTop atTop ∧ Tendsto G atTop (𝓝 1) ∧
    (∀ᶠ n in atTop, ∃ c : ℕ, ∃ T ∈ R (D n) c, G n ≤ T.F ∧
      (if peak then (c:ℝ) else T.expected) ≤ C n) ∧
    ∀ a : ℝ, r < a → ∀ᶠ n in atTop, C n * log 2 / log (D n) < a}

theorem output_dimension {g : ℝ} (hg : 1 < g) :
    Tendsto (fun m : ℕ => (2:ℝ) ^ outputBits g m) atTop atTop := by
  have h := tendsto_exp_atTop.comp
    ((output_grows hg).atTop_mul_const (log_pos (by norm_num : (1:ℝ) < 2)))
  simpa only [Function.comp_def, exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)] using h

namespace Delivery

variable {S : ℝ → Set Test} {R : Runs}

/-- Every positive-gain test yields a reliable rate under either convention. -/
theorem ratios_achievable (H : Delivery S R) (peak : Bool) :
    ratios S ⊆ reliableRates R peak := by
  rintro _ ⟨d, hd, t, ht, hg, rfl⟩
  let D := fun m => (2:ℝ) ^ outputBits (d * t.f) m
  let C := fun m => (replyBits t.h m : ℝ)
  let G := fun m => guaranteed m - 1 / (m:ℝ)
  have hd0 := zero_lt_one.trans hd
  have hf : 0 < t.f := pos_of_mul_pos_right (zero_lt_one.trans hg) hd0.le
  have hh := mul_pos t.p_pos hf
  have hD : Tendsto D atTop atTop := output_dimension hg
  have hG : Tendsto G atTop (𝓝 1) := by
    simpa only [sub_zero] using guaranteed_tends_to_one.sub one_over_m
  have hrate := div_nonneg (neg_nonneg.mpr (log_nonpos t.h_nonneg (t.h_le.trans t.p_le)))
    (log_pos hg).le
  refine ⟨hrate, D, C, G, hD, hG, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 0, eventually_fits hg,
      hD.eventually (eventually_gt_atTop 1)] with m hm hsize hDm
    obtain ⟨u, hu, hup, huh⟩ := H.project d hd t ht hg m hm hDm
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    obtain ⟨T, hT, hscore⟩ :=
      H.supply (D m) hDm u hu _ _ (reply_fits t.h m) (1 / m) (by positivity)
    refine ⟨replyBits t.h m, T, hT, ?_, ?_⟩
    · have h := (list_score_bounds t hd hh m hm hsize le_rfl (by positivity)).1
      have he : projectedH t d m / projectedP t d m = u.f := by
        rw [← huh, ← hup, Test.h, mul_div_cancel_left₀ _ u.p_pos.ne']
      rw [listScore, sub_zero, one_mul, he, ← hup] at h
      unfold G
      linarith only [h, hscore]
    · cases peak
      · exact T.expected_le_cap (H.cap _ _ T hT)
      · exact le_rfl
  · intro a ha
    filter_upwards [(list_cost t hd hg).eventually (gt_mem_nhds ha)] with m hm
    unfold C D
    rwa [log_pow, mul_div_mul_right _ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne']

/-- Lower bounds agree even for empty rate sets. This gives equality of the
two infima in the extended reals without a separate finite-attainment case. -/
theorem cost_identity (H : Delivery S R) (peak : Bool) :
    lowerBounds (reliableRates R peak) = lowerBounds (ratios S) := by
  ext b
  constructor
  · exact fun h _ hx => h (H.ratios_achievable peak hx)
  · rintro hS r ⟨hr, D, C, G, hD, hG, hrun, hrate⟩
    by_cases hb : 0 < b
    · by_contra! h
      obtain ⟨a, hra, hab⟩ := exists_between h
      have hbase : Tendsto (fun n => baseline (D n) b) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (tilt_pos hb)).comp hD
      have hlim := ((hG.sub hbase).const_mul b).div (tendsto_const_nhds.sub hbase)
        (by norm_num : (1:ℝ) - 0 ≠ 0)
      simp only [sub_zero, mul_one, div_one] at hlim
      obtain ⟨n, hd, ⟨c, T, hT, hF, hC⟩, hcost, hlow⟩ :=
        ((hD.eventually (eventually_gt_atTop 1)).and
        (hrun.and ((hrate a hra).and (hlim.eventually (lt_mem_nhds hab))))).exists
      have hc : T.expected ≤ C n := by
        cases peak
        · exact hC
        · exact (T.expected_le_cap (H.cap _ _ T hT)).trans hC
      have hf := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hF (baseline (D n) b)) hb.le)
        (sub_nonneg.mpr (baseline_lt_one hd hb).le)
      have hbound := T.expected_lower hd hb (fun i hi =>
        (lower_bound_iff hb).mp hS _ hd _ (H.paths _ _ T hT i hi))
      have hupper := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (log_pos (by norm_num : (1:ℝ) < 2)).le)
        (log_pos hd).le
      exact (not_lt.mpr (hf.trans (hbound.trans hupper))) (hcost.trans hlow)
    · exact (le_of_not_gt hb).trans hr

theorem charging_equivalence (H : Delivery S R) :
    lowerBounds (reliableRates R false) = lowerBounds (reliableRates R true) :=
  (H.cost_identity false).trans (H.cost_identity true).symm

end Delivery

/-! ## Asymptotic score at a fixed budget

We derive the finite sandwich from the protocol assumptions above, then
use independent repetition and the dimension-reduction estimate. This
applies to either communication model under those assumptions. `dims` can
be the image in the reals of the integers at least two. -/

def Test.repeat (t : Test) (j : ℕ) : Test where
  p := t.p ^ j
  f := t.f ^ j
  p_pos := pow_pos t.p_pos j
  p_le := pow_le_one₀ t.p_pos.le t.p_le
  f_nonneg := pow_nonneg t.f_nonneg j
  f_le := pow_le_one₀ t.f_nonneg t.f_le

def budgetBits (r D : ℝ) := ⌊r / log 2 * log D⌋₊
def copies (d D : ℝ) := ⌈(1 / log d) * log D⌉₊

/-- Conditional loss plus the part of the rarity not covered by feedback. -/
def profile (d r : ℝ) (t : Test) :=
  -log t.f / log d + max (-log t.p / log d - r) 0

theorem value_pos (c : ℕ) (t : Test) (hf : 0 < t.f) : 0 < value c t :=
  lt_min hf (mul_pos (by positivity) (mul_pos t.p_pos hf))

theorem log_value (c : ℕ) (t : Test) (hf : 0 < t.f) :
    -log (value c t) = -log t.f + max (-log t.p - c * log 2) 0 := by
  have hlog : log (2 ^ c * t.h) = c * log 2 + log t.p + log t.f := by
    unfold Test.h
    rw [log_mul (by positivity) (mul_pos t.p_pos hf).ne', log_pow,
      log_mul t.p_pos.ne' hf.ne', add_assoc]
  have hpos : 0 < 2 ^ c * t.h := mul_pos (by positivity) (mul_pos t.p_pos hf)
  unfold value
  rcases le_total t.f (2 ^ c * t.h) with h|h
  · have h' := log_le_log hf h
    rw [min_eq_left h, max_eq_right (by linarith only [h', hlog] :
      -log t.p - (c:ℝ) * log 2 ≤ 0), add_zero]
  · have h' := log_le_log hpos h
    rw [min_eq_right h, hlog, max_eq_left (by linarith only [h', hlog] :
      0 ≤ -log t.p - (c:ℝ) * log 2)]
    ring

theorem copies_bounds {D : ℝ} (hd : 1 < d) (hD : 1 < D) :
    0 < copies d D ∧ D ≤ d ^ copies d D ∧ d ^ copies d D ≤ d * D := by
  have hd0 := zero_lt_one.trans hd
  have hD0 := zero_lt_one.trans hD
  have h := log_pos hd
  have h' := log_pos hD
  have he : (1 / log d * log D) * log d = log D := by field_simp
  have hle := mul_le_mul_of_nonneg_right (Nat.le_ceil (1 / log d * log D)) h.le
  have hge := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / log d * log D)).le h.le
  unfold copies
  refine ⟨Nat.ceil_pos.mpr (by positivity), ?_, ?_⟩
  · rw [← log_le_log_iff hD0 (by positivity), log_pow]
    exact he.symm.trans_le hle
  · rw [← log_le_log_iff (by positivity) (by positivity), log_pow,
      log_mul hd0.ne' hD0.ne']
    linarith only [hge, he]

structure BudgetModel where
  dims : Set ℝ
  tests : ℝ → Set Test
  F : ℝ → ℕ → ℝ
  U : ℝ → ℕ → ℝ
  gt_one : ∀ d ∈ dims, 1 < d
  pos : ∀ d ∈ dims, ∀ c, 0 < F d c
  envelope : ∀ d ∈ dims, ∀ c, IsLUB (value c '' tests d) (U d c)
  runs : ℝ → ℕ → Set Protocol
  optimum : ∀ d ∈ dims, ∀ c, IsLUB (Protocol.F '' runs d c) (F d c)
  cap : ∀ d ∈ dims, ∀ c, ∀ T ∈ runs d c, T.Capped c
  mix : ∀ d ∈ dims, ∀ c, ∀ T ∈ runs d c,
    ∃ u : ℕ → Test, (∀ n, u n ∈ tests d) ∧ Approximates T u
  list : ∀ d ∈ dims, ∀ c, ∀ t ∈ tests d, ∀ ε : ℝ, 0 < ε → ∃ T ∈ runs d c,
    firstWinner (equalize c t).p (equalize c t).f (2 ^ c) ≤ T.F + ε
  product : ∀ d ∈ dims, ∀ t ∈ tests d, ∀ j : ℕ, 0 < j →
    d ^ j ∈ dims ∧ t.repeat j ∈ tests (d ^ j)
  reduce : ∀ D ∈ dims, ∀ L ∈ dims, D ≤ L → ∀ c, D / L * F L c ≤ F D c

namespace BudgetModel

theorem sandwich (M : BudgetModel) (d : ℝ) (hd : d ∈ M.dims) (c : ℕ) :
    fraction c * M.U d c ≤ M.F d c ∧ M.F d c ≤ M.U d c :=
  finite_budget c (M.tests d) (M.runs d c) (M.cap d hd c) (M.mix d hd c)
    (M.list d hd c) (M.envelope d hd c) (M.optimum d hd c)

def profiles (M : BudgetModel) (r : ℝ) : Set ℝ :=
  {z | ∃ d ∈ M.dims, ∃ t ∈ M.tests d, 0 < t.f ∧ z = profile d r t}

/-- Reducing a repeated test to the target dimension loses only a constant
factor, independent of the target dimension and the number of bits. -/
theorem repeated_lower (M : BudgetModel) (hd : d ∈ M.dims) {t : Test} (ht : t ∈ M.tests d)
    {D : ℝ} (hD : D ∈ M.dims) (c : ℕ) :
    ((1 - exp (-1)) / d) * value c (t.repeat (copies d D)) ≤ M.F D c := by
  obtain ⟨hj, hlo, hhi⟩ := copies_bounds (M.gt_one _ hd) (M.gt_one _ hD)
  obtain ⟨hL, hu⟩ := M.product _ hd _ ht _ hj
  have hd0 := zero_lt_one.trans (M.gt_one _ hd)
  have hD0 := zero_lt_one.trans (M.gt_one _ hD)
  have hL0 := hD0.trans_le hlo
  have hs : 1 / d ≤ D / d ^ copies d D := by
    rw [div_le_div_iff₀ hd0 hL0, one_mul, mul_comm D]
    exact hhi
  have hf : 0 < 1 - exp (-1) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  have hU := (M.envelope _ hL c).1 (Set.mem_image_of_mem _ hu)
  have hv : 0 ≤ value c (t.repeat (copies d D)) := (equalize c _).f_nonneg
  rw [show (1 - exp (-1)) / d = 1 / d * (1 - exp (-1)) by ring, mul_assoc]
  exact (mul_le_mul hs ((mul_le_mul (fraction_lower c) hU hv
    (hf.le.trans (fraction_lower c))).trans (M.sandwich _ hL c).1)
    (mul_nonneg hf.le hv) (div_nonneg hD0.le hL0.le)).trans (M.reduce D hD _ hL hlo c)

/-- Every available one-shot test has exponent at least any lower bound
on the profiles. This also holds for the optimized interactive score. -/
theorem exponent_lower (M : BudgetModel) {r e D : ℝ} (hr : 0 ≤ r)
    (he : e ∈ lowerBounds (M.profiles r)) (hD : D ∈ M.dims) :
    e ≤ -log (M.F D (budgetBits r D)) / log D := by
  have hlog := log_pos (M.gt_one _ hD)
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  let c := budgetBits r D
  have hc : (c:ℝ) * log 2 / log D ≤ r := by
    have h : (c:ℝ) ≤ r / log 2 * log D := Nat.floor_le (by positivity)
    rw [div_le_iff₀ hlog]
    exact (mul_le_mul_of_nonneg_right h h2.le).trans_eq (by field_simp)
  have hub : M.U D c ≤ exp (-(e * log D)) := by
    apply (M.envelope D hD c).2
    rintro _ ⟨t, ht, rfl⟩
    by_cases hf : 0 < t.f
    · have h := he (show profile D r t ∈ M.profiles r from ⟨D, hD, t, ht, hf, rfl⟩)
      have h' : e ≤ -log (value c t) / log D := by
        rw [log_value c t hf, add_div, ← max_div_div_right hlog.le, sub_div, zero_div]
        exact h.trans (add_le_add_left (max_le_max (sub_le_sub_left hc _) le_rfl) _)
      rw [← log_le_log_iff (value_pos c t hf) (exp_pos _), log_exp]
      linarith only [(le_div_iff₀ hlog).mp h']
    · exact (min_le_left _ _).trans ((le_of_not_gt hf).trans (exp_pos _).le)
  have h := log_le_log (M.pos _ hD c) ((M.sandwich _ hD c).2.trans hub)
  rw [log_exp] at h
  rw [le_div_iff₀ hlog]
  change e * log D ≤ -log (M.F D c)
  linarith only [h]

/-- The rounding of both the budget and the copy count disappears on the
logarithmic scale. A fixed multiplicative loss `K` also disappears. -/
theorem repeated_limit {r K : ℝ} (hr : 0 ≤ r) (hK : 0 < K)
    (hd : 1 < d) (t : Test) (hf : 0 < t.f)
    {D : ℕ → ℝ} (hD : Tendsto D atTop atTop) :
    Tendsto (fun n => -log (K * value (budgetBits r (D n)) (t.repeat (copies d (D n)))) /
      log (D n)) atTop (𝓝 (profile d r t)) := by
  have hlog := tendsto_log_atTop.comp hD
  have hd' := log_pos hd
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hj : Tendsto (fun n => (copies d (D n) : ℝ) / log (D n)) atTop (𝓝 (1 / log d)) :=
    (tendsto_nat_ceil_mul_div_atTop (by positivity : 0 ≤ 1 / log d)).comp hlog
  have hc : Tendsto (fun n => (budgetBits r (D n) : ℝ) / log (D n)) atTop (𝓝 (r / log 2)) :=
    (tendsto_nat_floor_mul_div_atTop (by positivity : 0 ≤ r / log 2)).comp hlog
  have hk : Tendsto (fun n => -log K / log (D n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have h := hk.add ((hj.mul_const (-log t.f)).add
    (((hj.mul_const (-log t.p)).sub (hc.mul_const (log 2))).max (tendsto_const_nhds (x := 0))))
  rw [zero_add, div_mul_cancel₀ _ h2.ne',
    show 1 / log d * -log t.p = -log t.p / log d by ring,
    show 1 / log d * -log t.f = -log t.f / log d by ring] at h
  apply h.congr'
  filter_upwards [hD.eventually (eventually_gt_atTop 1)] with n hn
  let j := copies d (D n)
  let c := budgetBits r (D n)
  have hf' : 0 < (t.repeat j).f := pow_pos hf j
  rw [log_mul hK.ne' (value_pos c (t.repeat j) hf').ne', neg_add, add_div,
    log_value c _ hf', add_div, ← max_div_div_right (log_pos hn).le, zero_div]
  simp only [Test.repeat, log_pow]
  congr 2
  · ring
  · congr 1
    ring

/-- The score exponent exists along every diverging sequence of target
dimensions. Its value is the infimum of the single-test profiles. -/
theorem budget_limit (M : BudgetModel) {r e : ℝ} (hr : 0 ≤ r)
    (he : IsGLB (M.profiles r) e) {D : ℕ → ℝ} (hD : Tendsto D atTop atTop)
    (hdims : ∀ᶠ n in atTop, D n ∈ M.dims) :
    Tendsto (fun n => -log (M.F (D n) (budgetBits r (D n))) / log (D n)) atTop (𝓝 e) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · exact hdims.mono fun _ h => ha.trans_le (M.exponent_lower hr he.1 h)
  · have hex : ∃ z ∈ M.profiles r, z < a := by
      by_contra h
      have hub : a ∈ lowerBounds (M.profiles r) :=
        fun _ hz => le_of_not_gt (fun h' => h ⟨_, hz, h'⟩)
      exact (not_le.mpr ha) (he.2 hub)
    obtain ⟨_, ⟨d, hd, t, ht, hf, rfl⟩, hlt⟩ := hex
    have hK := div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0)))
      (zero_lt_one.trans (M.gt_one _ hd))
    have hlim := repeated_limit hr hK (M.gt_one _ hd) t hf hD
    filter_upwards [hdims, hlim.eventually (gt_mem_nhds hlt)] with n hn hu
    have hp : 0 < (t.repeat (copies d (D n))).f := pow_pos hf _
    have h := log_le_log (mul_pos hK (value_pos _ _ hp))
      (M.repeated_lower hd ht hn (budgetBits r (D n)))
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (neg_le_neg h)
      (log_pos (M.gt_one _ hn)).le) hu

theorem profiles_glb (M : BudgetModel) (r : ℝ) (hd : d ∈ M.dims) :
    IsGLB (M.profiles r) (sInf (M.profiles r)) := by
  apply isGLB_csInf
  · have hex : ∃ t ∈ M.tests d, 0 < t.f := by
      by_contra h
      have hu : M.U d 0 ≤ 0 := by
        apply (M.envelope d hd 0).2
        rintro _ ⟨t, ht, rfl⟩
        exact (min_le_left _ _).trans (le_of_not_gt (fun hf => h ⟨t, ht, hf⟩))
      exact (not_le.mpr (M.pos d hd 0)) ((M.sandwich d hd 0).2.trans hu)
    obtain ⟨t, ht, hf⟩ := hex
    exact ⟨_, d, hd, t, ht, hf, rfl⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨D, hD, t, _, hf, rfl⟩
    exact add_nonneg (div_nonneg (neg_nonneg.mpr (log_nonpos hf.le t.f_le))
      (log_pos (M.gt_one _ hD)).le) (le_max_right _ _)

theorem exponent_formula (M : BudgetModel) {r : ℝ} (hr : 0 ≤ r)
    {D : ℕ → ℝ} (hD : Tendsto D atTop atTop) (hdims : ∀ᶠ n in atTop, D n ∈ M.dims) :
    Tendsto (fun n => -log (M.F (D n) (budgetBits r (D n))) / log (D n))
      atTop (𝓝 (sInf (M.profiles r))) := by
  obtain ⟨_, hd⟩ := hdims.exists
  exact M.budget_limit hr (M.profiles_glb r hd) hD hdims

end BudgetModel

/-! ## The reliable threshold on the score curve -/

/-- Both moments of a projected test have the original joint score as
their exponential rate. -/
private theorem moment_rate {h : ℝ} (hh : 0 < h) {z : ℕ → ℝ}
    (hz : ∀ᶠ m in atTop, h^m ≤ z m ∧ z m ≤ h^m * 2) :
    Tendsto (fun m => -log (z m) / (m:ℝ)) atTop (𝓝 (-log h)) := by
  have hzero : Tendsto (fun m : ℕ => log 2 / (m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo := hzero.const_sub (-log h)
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hz, eventually_gt_atTop 0] with m hm hm'
    have hpos : 0 < (m:ℝ) := by exact_mod_cast hm'
    have h := log_le_log ((pow_pos hh m).trans_le hm.1) hm.2
    rw [log_mul (pow_pos hh m).ne' (by norm_num), log_pow] at h
    rw [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
    linarith only [h]
  · filter_upwards [hz, eventually_gt_atTop 0] with m hm hm'
    have hpos : 0 < (m:ℝ) := by exact_mod_cast hm'
    have h := log_le_log (pow_pos hh m) hm.1
    rw [log_pow] at h
    rw [div_le_iff₀ hpos]
    linarith only [h]

def rarity (d p : ℝ) := -log p / log d

theorem projected_coordinates (t : Test) (hd : 1 < d) (hg : 1 < d * t.f) :
    Tendsto (fun m => rarity (2 ^ outputBits (d * t.f) m) (projectedP t d m))
      atTop (𝓝 (-log t.h / log (d * t.f))) ∧
    Tendsto (fun m => rarity (2 ^ outputBits (d * t.f) m)
      (projectedH t d m / projectedP t d m)) atTop (𝓝 0) := by
  have hf := pos_of_mul_pos_right (zero_lt_one.trans hg) (zero_le_one.trans hd.le)
  have hh : 0 < t.h := mul_pos t.p_pos hf
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have h : ∀ᶠ m in atTop, t.h^m ≤ projectedH t d m ∧
      projectedH t d m ≤ projectedP t d m ∧ projectedP t d m ≤ t.h^m * 2 := by
    filter_upwards [eventually_gt_atTop 0, eventually_fits hg] with m hm hsize
    obtain ⟨hl, hm', _, hu⟩ := projected_bounds t hd m hm hsize
    have hat : attenuation m ≤ 1 :=
      exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sqrt_nonneg _) h2.le))
    exact ⟨hl, hm', hu.trans (mul_le_mul_of_nonneg_left (by linarith only [hat])
      (pow_pos hh m).le)⟩
  have hp := moment_rate hh (z := projectedP t d)
    (h.mono fun _ h' => ⟨h'.1.trans h'.2.1, h'.2.2⟩)
  have hs := moment_rate hh (z := projectedH t d)
    (h.mono fun _ h' => ⟨h'.1, h'.2.1.trans h'.2.2⟩)
  have hden := (output_rate hg).mul_const (log 2)
  rw [div_mul_cancel₀ _ h2.ne'] at hden
  have hx := hp.div hden (log_pos hg).ne'
  have hy := (hs.sub hp).div hden (log_pos hg).ne'
  rw [sub_self, zero_div] at hy
  constructor
  · apply hx.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [Pi.div_apply, rarity]
    rw [log_pow, div_mul_eq_mul_div, div_div_div_cancel_right₀ hm0]
  · apply hy.congr'
    filter_upwards [h, eventually_gt_atTop 0] with m h' hm
    have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hH := (pow_pos hh m).trans_le h'.1
    simp only [Pi.div_apply, rarity]
    rw [log_pow, log_div hH.ne' (hH.trans_le h'.2.1).ne', ← sub_div,
      div_mul_eq_mul_div, div_div_div_cancel_right₀ hm0]
    ring

theorem profile_zero (hd : 1 < d) (t : Test) (hf : 0 < t.f) :
    profile d 0 t = -log t.h / log d := by
  have hp := div_nonneg (neg_nonneg.mpr (log_nonpos t.p_pos.le t.p_le)) (log_pos hd).le
  unfold profile Test.h
  rw [sub_zero, max_eq_left hp, log_mul t.p_pos.ne' hf.ne']
  ring

namespace BudgetModel

def family (M : BudgetModel) (d : ℝ) : Set Test :=
  {t | d ∈ M.dims ∧ t ∈ M.tests d}

private theorem halfspace (M : BudgetModel) (hb : 0 < b)
    (hS : b ∈ lowerBounds (ratios M.family)) (hd : d ∈ M.dims)
    {t : Test} (ht : t ∈ M.tests d) (hf : 0 < t.f) :
    b ≤ rarity d t.p + (1 + b) * rarity d t.f := by
  have hd' := M.gt_one _ hd
  have h := (log_criterion hd' hb t hf).mp
    ((lower_bound_iff hb).mp hS d hd' t ⟨hd, ht⟩)
  rw [Test.h, log_mul t.p_pos.ne' hf.ne',
    log_mul (zero_lt_one.trans hd').ne' hf.ne'] at h
  unfold rarity
  rw [← mul_div_assoc, ← add_div, le_div_iff₀ (log_pos hd')]
  linarith only [h]

/-- Pass any pointwise condition on the two normalized log coordinates
to the entire tail of the projected family. -/
private theorem projected_eventually {R : Runs} (M : BudgetModel) (H : Delivery M.family R)
    {D : ℝ} (hD : 1 < D) {t : Test} (ht : t ∈ M.family D) (hg : 1 < D * t.f)
    (P : ℝ → ℝ → Prop) (hP : ∀ k ∈ M.dims, ∀ u ∈ M.tests k, 0 < u.f →
      P (rarity k u.p) (rarity k u.f)) :
    ∀ᶠ m in atTop, P (rarity (2 ^ outputBits (D * t.f) m) (projectedP t D m))
      (rarity (2 ^ outputBits (D * t.f) m) (projectedH t D m / projectedP t D m)) := by
  filter_upwards [eventually_gt_atTop 0, eventually_fits hg,
    (output_dimension hg).eventually (eventually_gt_atTop 1)] with m hm hs hk
  obtain ⟨u, ⟨hku, hu⟩, hup, huh⟩ := H.project D hD t ht hg m hm hk
  have hf := pos_of_mul_pos_right (zero_lt_one.trans hg) (zero_le_one.trans hD.le)
  have hH := (pow_pos (mul_pos t.p_pos hf) m).trans_le (projected_bounds t hD m hm hs).1
  have hu0 : 0 < u.f := pos_of_mul_pos_right (hH.trans_eq huh.symm) u.p_pos.le
  rw [← huh, ← hup, Test.h, mul_div_cancel_left₀ _ u.p_pos.ne']
  exact hP _ hku u hu hu0

theorem exponent_positive {R : Runs} (M : BudgetModel) (H : Delivery M.family R)
    {r : ℝ} (hr : 0 ≤ r) (hb : IsGLB (ratios M.family) b) (hd : d ∈ M.dims) :
    0 < sInf (M.profiles r) ↔ r < b := by
  have he := M.profiles_glb r hd
  constructor
  · intro hpos
    suffices sInf (M.profiles r) + r ≤ b by linarith only [this, hpos]
    apply hb.2
    rintro _ ⟨D, hD, t, ht, hg, rfl⟩
    obtain ⟨hx, hy⟩ := projected_coordinates t hD hg
    have hlim := hy.add ((hx.sub_const r).max (tendsto_const_nhds (x := 0)))
    rw [zero_add] at hlim
    have h : sInf (M.profiles r) ≤ max (-log t.h / log (D * t.f) - r) 0 := by
      apply ge_of_tendsto hlim
      exact M.projected_eventually H hD ht hg
        (fun x y => sInf (M.profiles r) ≤ y + max (x - r) 0)
        (fun k hk u hu hu0 => he.1 ⟨k, hk, u, hu, hu0, rfl⟩)
    exact (le_sub_iff_add_le.mp (le_of_not_gt fun hlt =>
      (not_lt_of_ge h) (max_lt hlt hpos)))
  · intro h
    have hb0 := hr.trans_lt h
    have hb1 : 0 < 1 + b := by linarith
    refine lt_of_lt_of_le (div_pos (sub_pos.mpr h) hb1) (he.2 ?_)
    rintro _ ⟨D, hD, t, ht, hf, rfl⟩
    have hxy := M.halfspace hb0 hb.1 hD ht hf
    change (b - r) / (1 + b) ≤ rarity D t.f + max (rarity D t.p - r) 0
    rw [div_le_iff₀ hb1]
    have hmax := le_max_left (rarity D t.p - r) (0:ℝ)
    have hnonneg := mul_nonneg hb0.le (le_max_right (rarity D t.p - r) (0:ℝ))
    linarith only [hxy, hmax, hnonneg]

def planes (M : BudgetModel) (w : ℝ) : Set ℝ :=
  {z | ∃ d ∈ M.dims, ∃ t ∈ M.tests d, 0 < t.f ∧
    z = rarity d t.f + w * rarity d t.p}

/-- The initial linear segment of the supporting function. -/
theorem cost_line {R : Runs} (M : BudgetModel) (H : Delivery M.family R)
    (hb : IsGLB (ratios M.family) b) (hb0 : 0 ≤ b)
    {w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1 / (1 + b)) :
    IsGLB (M.planes w) (w * b) := by
  constructor
  · rintro _ ⟨D, hD, t, ht, hf, rfl⟩
    have hlog := (log_pos (M.gt_one _ hD)).le
    have hy : 0 ≤ rarity D t.f := div_nonneg (neg_nonneg.mpr (log_nonpos hf.le t.f_le)) hlog
    have hx : 0 ≤ rarity D t.p :=
      div_nonneg (neg_nonneg.mpr (log_nonpos t.p_pos.le t.p_le)) hlog
    have hxy : b ≤ rarity D t.p + (1 + b) * rarity D t.f := by
      rcases hb0.eq_or_lt with he|hb'
      · rw [← he]
        positivity
      · exact M.halfspace hb' hb.1 hD ht hf
    have hw' := (le_div_iff₀ (by linarith only [hb0] : 0 < 1 + b)).mp hw1
    linarith only [mul_le_mul_of_nonneg_left hxy hw, mul_le_mul_of_nonneg_right hw' hy]
  · intro z hz
    have hm : ∀ q ∈ ratios M.family, z ≤ w * q := by
      rintro _ ⟨D, hD, t, ht, hg, rfl⟩
      obtain ⟨hx, hy⟩ := projected_coordinates t hD hg
      have hlim := hy.add (hx.const_mul w)
      rw [zero_add] at hlim
      apply ge_of_tendsto hlim
      exact M.projected_eventually H hD ht hg (fun x y => z ≤ y + w * x)
        (fun k hk u hu hu0 => hz ⟨k, hk, u, hu, hu0, rfl⟩)
    rcases hw.eq_or_lt with he|hw'
    · have hex : (ratios M.family).Nonempty := by
        by_contra h
        have hle := hb.2 (show b + 1 ∈ lowerBounds (ratios M.family)
          from fun x hx => (h ⟨x, hx⟩).elim)
        linarith only [hle]
      obtain ⟨q, hq⟩ := hex
      simpa only [← he, zero_mul] using hm q hq
    · rw [mul_comm, ← div_le_iff₀ hw']
      exact hb.2 (fun q hq => (div_le_iff₀ hw').mpr ((hm q hq).trans_eq (mul_comm _ _)))

/-- With no positive-gain test, no finite feedback budget beats the
score of a product output. -/
theorem no_gain_upper (M : BudgetModel) (h : ratios M.family = ∅)
    (hd : d ∈ M.dims) (c : ℕ) : M.F d c ≤ 1 / d := by
  have hd' := M.gt_one _ hd
  refine (M.sandwich d hd c).2.trans ((M.envelope d hd c).2 ?_)
  rintro _ ⟨t, ht, rfl⟩
  refine (min_le_left _ _).trans ?_
  rw [le_div_iff₀ (zero_lt_one.trans hd'), mul_comm]
  by_contra! hg
  have hx : -log t.h / log (d * t.f) ∈ ratios M.family :=
    ⟨d, hd', t, ⟨hd, ht⟩, hg, rfl⟩
  rw [h] at hx
  exact hx

end BudgetModel

end QubitCapacity.Feedback
