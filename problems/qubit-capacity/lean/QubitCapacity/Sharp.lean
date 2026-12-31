import QubitCapacity.Shell
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# A finite lower bound for the fixed-weight discrepancy

For a block length divisible by 17 and total error rate between 4/17 and
1/4, `lower_witness` proves a one-sided discrepancy estimate for a family
of inputs described by two finite readouts. It assumes the classical-flag
data-processing inequality, their cardinalities, their pairwise collision
bounds, and the identity `ReadoutFormula` for the information on each shell.
The logarithms are natural. The term `log 2` is one bit expressed in nats.

The argument uses the entropy estimate `entropy_interval`, a fourth-moment
lower bound on binomial fluctuations, and a count of words with four errors
in each 17-site group. The two readout sizes put a change of slope at the
rounded mean. The corollary `lower_order` gives an explicit square-root
lower bound for lengths at least ten billion.
-/

open Real Finset QubitCapacity.Shell

namespace QubitCapacity.Sharp

noncomputable section

/-- A finite ensemble, with no restriction on whether probabilities vanish. -/
structure Ensemble (U : Type) [Fintype U] where
  p : U → ℝ
  nonneg : ∀ u, 0 ≤ p u
  total : ∑ u, p u = 1

variable {U : Type} [Fintype U]

namespace Ensemble

def avg (e : Ensemble U) (f : U → ℝ) : ℝ := ∑ u, e.p u * f u

theorem const (e : Ensemble U) (b : ℝ) : e.avg (fun _ => b) = b := by
  rw [avg, ← sum_mul, e.total, one_mul]

theorem mono (e : Ensemble U) {f g : U → ℝ} (h : ∀ u, f u ≤ g u) : e.avg f ≤ e.avg g :=
  sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (e.nonneg u)

theorem sub (e : Ensemble U) (f g : U → ℝ) :
    e.avg (fun u => f u - g u) = e.avg f - e.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem add (e : Ensemble U) (f g : U → ℝ) :
    e.avg (fun u => f u + g u) = e.avg f + e.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem scale (e : Ensemble U) (b : ℝ) (f : U → ℝ) :
    e.avg (fun u => b * f u) = b * e.avg f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem over_sum {A : Type} (e : Ensemble U) (s : Finset A) (f : U → A → ℝ) :
    e.avg (fun u => ∑ a ∈ s, f u a) = ∑ a ∈ s, e.avg (fun u => f u a) := by
  simp only [avg, mul_sum]
  exact sum_comm

theorem exists_ge (e : Ensemble U) (f : U → ℝ) : ∃ u, e.avg f ≤ f u := by
  have hu : (univ : Finset U).Nonempty := by
    by_contra he
    have h := e.total
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at h
    exact zero_ne_one h
  obtain ⟨u, _, hm⟩ := exists_max_image univ f hu
  exact ⟨u, (e.mono (g := fun _ => f u) (fun v => hm v (mem_univ v))).trans_eq (e.const _)⟩

private theorem log_lower (e : Ensemble U) {f : U → ℝ} {b : ℝ} (hb : 0 < b)
    (hp : ∀ u, 0 < f u) (h : e.avg f ≤ b) :
    -log b ≤ e.avg (fun u => -log (f u)) := by
  calc
    _ ≤ 1 - b⁻¹ * e.avg f - log b := by
      have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hb.le)
      rw [inv_mul_cancel₀ hb.ne'] at h'
      linarith
    _ = e.avg (fun u => 1 - b⁻¹ * f u - log b) := by
      rw [e.sub, e.sub, e.const, e.const, e.scale]
    _ ≤ _ := by
      apply e.mono
      intro u
      have hl := log_le_sub_one_of_pos (div_pos (hp u) hb)
      rw [log_div (hp u).ne' hb.ne', div_eq_inv_mul] at hl
      linarith

end Ensemble

section Hash

variable {A B : Type} [Fintype B] [DecidableEq B]

/-- Output law of a map on an equally weighted finite set. -/
def push (s : Finset A) (h : A → B) (b : B) : ℝ :=
  ∑ x ∈ s, if h x = b then 1 / (s.card : ℝ) else 0

def readoutEntropy (s : Finset A) (h : A → B) : ℝ :=
  ∑ b, push s h b * (-log (push s h b))

/-- Only an upper bound on the collision probability is needed. -/
def CollisionBound (e : Ensemble U) (h : U → A → B) : Prop :=
  ∀ x y, x ≠ y →
    e.avg (fun u => if h u x = h u y then 1 else 0) ≤ 1 / (Fintype.card B : ℝ)

private theorem uniform_const {s : Finset A} (hs : 0 < s.card) (a : ℝ) :
    (∑ _x ∈ s, (1 / (s.card : ℝ)) * a) = a := by
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_one_div,
    div_self (Nat.cast_ne_zero.mpr hs.ne'), one_mul]

private theorem entropy_by_inputs (s : Finset A) (h : A → B) :
    readoutEntropy s h = ∑ x ∈ s, (1 / (s.card : ℝ)) * (-log (push s h (h x))) := by
  calc
    _ = ∑ b, ∑ x ∈ s, if h x = b then (1 / (s.card : ℝ)) * (-log (push s h b)) else 0 := by
      refine sum_congr rfl ?_
      intro b _
      rw [show push s h b = ∑ x ∈ s, if h x = b then 1 / (s.card : ℝ) else 0 from rfl, sum_mul]
      refine sum_congr rfl ?_
      intro x _
      by_cases he : h x = b <;> simp [he, push]
    _ = _ := by rw [sum_comm]; simp

omit [Fintype B] in
private theorem push_min {s : Finset A} (h : A → B) {x : A} (hx : x ∈ s) :
    1 / (s.card : ℝ) ≤ push s h (h x) := by
  let f := fun y => if h y = h x then 1 / (s.card : ℝ) else 0
  have hp : ∀ y ∈ s, 0 ≤ f y := by
    intro y _
    unfold f
    split <;> positivity
  simpa only [f, ↓reduceIte, push] using single_le_sum hp hx

private theorem entropy_upper {s : Finset A} (hs : 0 < s.card)
    (h : A → B) (hc : 0 < Fintype.card B) :
    readoutEntropy s h ≤ min (log s.card) (log (Fintype.card B)) := by
  have hs' : 0 < (s.card : ℝ) := by exact_mod_cast hs
  apply le_min
  · rw [entropy_by_inputs, ← uniform_const hs (log s.card)]
    apply sum_le_sum
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hl := log_le_log (by positivity) (push_min h hx)
    rw [log_div one_ne_zero hs'.ne', log_one] at hl
    linarith
  · apply entropy_le_log_card (push s h) hc
    · intro b
      apply sum_nonneg
      intro x _
      split <;> positivity
    · unfold push
      rw [sum_comm]
      simp only [Fintype.sum_ite_eq, sum_const, nsmul_eq_mul, mul_one_div,
        div_self hs'.ne']

private theorem mean_fiber {s : Finset A} (hs : 0 < s.card) {e : Ensemble U}
    {h : U → A → B} (hc : CollisionBound e h) {x : A} (hx : x ∈ s) :
    e.avg (fun u => push s (h u) (h u x)) ≤
      1 / (s.card : ℝ) + 1 / (Fintype.card B : ℝ) := by
  classical
  have hs' : 0 < (s.card : ℝ) := by exact_mod_cast hs
  unfold push
  rw [e.over_sum]
  calc
    _ ≤ ∑ y ∈ s, (1 / (s.card : ℝ)) *
        ((if y = x then 1 else 0) + 1 / (Fintype.card B : ℝ)) := by
      apply sum_le_sum
      intro y _
      have he : e.avg (fun u => if h u y = h u x then 1 / (s.card : ℝ) else 0) =
          (1 / (s.card : ℝ)) * e.avg (fun u => if h u y = h u x then 1 else 0) := by
        rw [← e.scale]
        congr 1
        funext u
        split <;> simp
      rw [he]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases hxy : y = x
      · subst y
        simp only [↓reduceIte, e.const, le_add_iff_nonneg_right]
        positivity
      · simpa [hxy] using hc y x hxy
    _ = _ := by
      simp only [mul_add, sum_add_distrib, uniform_const hs]
      rw [← mul_sum, sum_ite_eq', if_pos hx, mul_one]

private theorem entropy_lower {s : Finset A} (hs : 0 < s.card) {e : Ensemble U}
    {h : U → A → B} (hD : 0 < Fintype.card B) (hc : CollisionBound e h) :
    min (log s.card) (log (Fintype.card B)) - log 2 ≤ e.avg (fun u => readoutEntropy s (h u)) := by
  have hs' : 0 < (s.card : ℝ) := by exact_mod_cast hs
  have hD' : 0 < (Fintype.card B : ℝ) := by exact_mod_cast hD
  simp only [entropy_by_inputs]
  rw [e.over_sum, ← uniform_const hs (min (log s.card) (log (Fintype.card B)) - log 2)]
  apply sum_le_sum
  intro x hx
  rw [e.scale]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpos : ∀ u, 0 < push s (h u) (h u x) :=
    fun u => lt_of_lt_of_le (by positivity) (push_min (h u) hx)
  have hb := mean_fiber hs hc hx
  rcases le_total (s.card : ℝ) (Fintype.card B) with hle | hle
  · have hbound : e.avg (fun u => push s (h u) (h u x)) ≤ 2 / (s.card : ℝ) := by
      rw [show 2 / (s.card : ℝ) = 1 / (s.card : ℝ) + 1 / (s.card : ℝ) from by ring]
      exact hb.trans (add_le_add le_rfl (one_div_le_one_div_of_le hs' hle))
    have hj := e.log_lower (by positivity) hpos hbound
    rw [log_div (by norm_num) hs'.ne'] at hj
    rw [min_eq_left (log_le_log hs' hle)]
    linarith
  · have hbound : e.avg (fun u => push s (h u) (h u x)) ≤ 2 / (Fintype.card B : ℝ) := by
      rw [show 2 / (Fintype.card B : ℝ) =
          1 / (Fintype.card B : ℝ) + 1 / (Fintype.card B : ℝ) from by ring]
      exact hb.trans (add_le_add (one_div_le_one_div_of_le hD' hle) le_rfl)
    have hj := e.log_lower (by positivity) hpos hbound
    rw [log_div (by norm_num) hD'.ne'] at hj
    rw [min_eq_right (log_le_log hD' hle)]
    linarith

/-- Under the pairwise collision bound, the average output entropy lies
within one bit of the smaller logarithmic cardinality. -/
theorem entropy_interval {s : Finset A} (hs : 0 < s.card) {e : Ensemble U}
    {h : U → A → B} (hD : 0 < Fintype.card B) (hc : CollisionBound e h) :
    min (log s.card) (log (Fintype.card B)) - log 2 ≤ e.avg (fun u => readoutEntropy s (h u)) ∧
    e.avg (fun u => readoutEntropy s (h u)) ≤ min (log s.card) (log (Fintype.card B)) :=
  ⟨entropy_lower hs hD hc, (e.mono fun u => entropy_upper hs (h u) hD).trans_eq (e.const _)⟩

end Hash

section Moments

private theorem weight_third (n : ℕ) (q : ℝ) :
    ∑ k ∈ range (n + 1), weight n q k * k * (k - 1 : ℝ) * (k - 2 : ℝ) =
      n * (n - 1 : ℝ) * (n - 2 : ℝ) * q ^ 3 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, weight_shift]
    calc
      _ = (↑(n + 1) : ℝ) * q * (∑ k ∈ range (n + 1), weight n q k * k * (k - 1 : ℝ)) := by
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro k _
        rw [Nat.cast_add_one k]
        ring
      _ = _ := by rw [weight_factorial_moment, Nat.cast_succ]; ring

private theorem weight_fourth (n : ℕ) (q : ℝ) :
    ∑ k ∈ range (n + 1), weight n q k * k * (k - 1 : ℝ) * (k - 2 : ℝ) * (k - 3 : ℝ) =
      n * (n - 1 : ℝ) * (n - 2 : ℝ) * (n - 3 : ℝ) * q ^ 4 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, weight_shift]
    calc
      _ = (↑(n + 1) : ℝ) * q * (∑ k ∈ range (n + 1),
          weight n q k * k * (k - 1 : ℝ) * (k - 2 : ℝ)) := by
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro k _
        rw [Nat.cast_add_one k]
        ring
      _ = _ := by rw [weight_third, Nat.cast_succ]; ring

/-- The fourth central moment of the binomial distribution. -/
theorem fourth_central (n : ℕ) (q : ℝ) :
    ∑ k ∈ range (n + 1), weight n q k * (k - n * q : ℝ) ^ 4 =
      n * q * (1 - q) * (3 * (n * q * (1 - q)) + 1 - 6 * q * (1 - q)) := by
  let μ := n * q
  calc
    _ = (∑ k ∈ range (n + 1), weight n q k * k * (k - 1 : ℝ) * (k - 2 : ℝ) * (k - 3 : ℝ)) +
        (6 - 4 * μ) * (∑ k ∈ range (n + 1), weight n q k * k * (k - 1 : ℝ) * (k - 2 : ℝ)) +
        (7 - 12 * μ + 6 * μ ^ 2) * (∑ k ∈ range (n + 1), weight n q k * k * (k - 1 : ℝ)) +
        (1 - 4 * μ + 6 * μ ^ 2 - 4 * μ ^ 3) * (∑ k ∈ range (n + 1), weight n q k * k) +
        μ ^ 4 * (∑ k ∈ range (n + 1), weight n q k) := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro k _
      change weight n q k * (k - μ : ℝ) ^ 4 = _
      ring
    _ = _ := by
      rw [weight_fourth, weight_third, weight_factorial_moment, weight_mean, weight_sum]
      unfold μ
      ring

private theorem fourth_minorant {σ : ℝ} (hσ : 0 ≤ σ) (x : ℝ) :
    12 * σ ^ 2 * x ^ 2 ≤ x ^ 4 + 16 * σ ^ 3 * |x| := by
  have h := mul_nonneg (mul_nonneg (abs_nonneg x) (sq_nonneg (|x| - 2 * σ)))
    (add_nonneg (abs_nonneg x) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hσ))
  have hfour : x ^ 4 = |x| ^ 4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [hfour, ← sq_abs x]
  linarith

private theorem absolute_deviation {n : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hv : 1 ≤ n * q * (1 - q)) :
    √(n * q * (1 - q)) / 2 ≤
      ∑ k ∈ range (n + 1), weight n q k * |(k : ℝ) - n * q| := by
  let v := n * q * (1 - q)
  let σ := √v
  change 1 ≤ v at hv
  have hv' : 0 < v := lt_of_lt_of_le (by norm_num) hv
  have hσ : 0 < σ := sqrt_pos.mpr hv'
  have he : σ ^ 2 = v := sq_sqrt hv'.le
  have hup : ∑ k ∈ range (n + 1), weight n q k * (k - n * q : ℝ) ^ 4 ≤ 4 * σ ^ 4 := by
    rw [fourth_central, show σ ^ 4 = v ^ 2 from by rw [← he]; ring]
    change v * (3 * v + 1 - 6 * q * (1 - q)) ≤ 4 * v ^ 2
    have hstep : 3 * v + 1 - 6 * q * (1 - q) ≤ 4 * v := by
      linarith [mul_nonneg hq (sub_nonneg.mpr hq')]
    linarith [mul_le_mul_of_nonneg_left hstep hv'.le]
  have hminor : 12 * σ ^ 2 * (∑ k ∈ range (n + 1), weight n q k * (k - n * q : ℝ) ^ 2)
      ≤ (∑ k ∈ range (n + 1), weight n q k * (k - n * q : ℝ) ^ 4) +
        16 * σ ^ 3 * (∑ k ∈ range (n + 1), weight n q k * |(k : ℝ) - n * q|) := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro k _
    have h := mul_le_mul_of_nonneg_left (fourth_minorant hσ.le ((k : ℝ) - n * q))
      (weight_nonneg n hq hq' k)
    linarith
  rw [weight_variance, show n * q * (1 - q) = σ ^ 2 from he.symm] at hminor
  apply (mul_le_mul_left (show 0 < 16 * σ ^ 3 from by positivity)).mp
  change 16 * σ ^ 3 * (σ / 2) ≤ _
  linarith

/-- One-sided fluctuation below the rounded mean. No limit theorem is needed. -/
theorem binomial_lower_tail {n : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hv : 1 ≤ n * q * (1 - q)) :
    √(n * q * (1 - q)) / 4 - 1 ≤
    ∑ k ∈ range (n + 1), weight n q k * max ((⌊n * q⌋₊ : ℝ) - k) 0 := by
  have h : (∑ k ∈ range (n + 1), weight n q k * |(k : ℝ) - n * q|) -
      (∑ k ∈ range (n + 1), weight n q k * k) +
      (n * q - 2) * (∑ k ∈ range (n + 1), weight n q k) ≤
      2 * (∑ k ∈ range (n + 1), weight n q k * max ((⌊n * q⌋₊ : ℝ) - k) 0) := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro k _
    have hp : |(k : ℝ) - n * q| - k + (n * q - 2) ≤
        2 * max ((⌊n * q⌋₊ : ℝ) - k) 0 := by
      have hfloor := Nat.lt_floor_add_one (n * q)
      rw [abs_eq_max_neg]
      have h1 := le_max_left ((⌊n * q⌋₊ : ℝ) - k) 0
      have h2 := le_max_right ((⌊n * q⌋₊ : ℝ) - k) 0
      rcases max_choice ((k : ℝ) - n * q) (-((k : ℝ) - n * q)) with he | he <;>
        rw [he] <;> linarith
    linarith [mul_le_mul_of_nonneg_left hp (weight_nonneg n hq hq' k)]
  rw [weight_mean, weight_sum] at h
  linarith [absolute_deviation hq hq' hv]

end Moments

section Counting

variable {n k m r : ℕ}

private theorem wt_sum (w : Word n) :
    wt w = ∑ i, (if w i ≠ 0 then 1 else 0 : ℕ) := by
  rw [wt, card_eq_sum_ones, sum_filter]

private theorem wt_append {a b : ℕ} (u : Word a) (v : Word b) :
    wt (Fin.append u v) = wt u + wt v := by
  rw [wt_sum, Fin.sum_univ_add, wt_sum, wt_sum]
  simp only [Fin.append_left, Fin.append_right]

private theorem shell_append (a b j k : ℕ) :
    (shell a j).card * (shell b k).card ≤ (shell (a+b) (j+k)).card := by
  let join := fun p : Word a × Word b => Fin.append p.1 p.2
  have hi : Function.Injective join := by
    intro x y h
    apply Prod.ext
    · funext i
      simpa only [join, Fin.append_left] using congrFun h (Fin.castAdd b i)
    · funext i
      simpa only [join, Fin.append_right] using congrFun h (Fin.natAdd a i)
  rw [← card_product, ← card_image_of_injective _ hi]
  apply card_le_card
  intro w hw
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp hw
  obtain ⟨hu, hv⟩ := mem_product.mp huv
  rw [mem_shell]
  change wt (Fin.append u v) = _
  rw [wt_append, (mem_shell u j).mp hu, (mem_shell v k).mp hv]

private theorem block_count (r : ℕ) :
    192780 ^ r ≤ (shell (17 * r) (4 * r)).card := by
  induction r with
  | zero => simp [card_shell]
  | succ r ih =>
    rw [Nat.mul_succ, Nat.mul_succ, pow_succ]
    apply le_trans _ (shell_append _ _ _ _)
    apply Nat.mul_le_mul ih
    rw [card_shell]
    decide

private theorem block_log : 1751 / 100 * log 2 ≤ log 192780 := by
  have h := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ 193)
    (by norm_num : (2 : ℝ) ^ 193 ≤ 192780 ^ 11)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

def logSize (n k : ℕ) : ℝ := log (shell n k).card

private theorem logSize_step (hk : 4 * (k + 1) ≤ n) :
    logSize n k + log 2 ≤ logSize n (k+1) := by
  have h : (shell n k).card * 2 ≤ (shell n (k+1)).card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [mul_assoc, ← degree_balance]
    exact Nat.mul_le_mul_left _ (by omega)
  have hpos : 0 < ((shell n k).card : ℝ) := by
    exact_mod_cast shell_pos (show k ≤ n from by omega)
  unfold logSize
  rw [← log_mul hpos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  exact log_le_log (by positivity) (by exact_mod_cast h)

private theorem logSize_gap (hkm : k ≤ m) (hm : 4 * m ≤ n) :
    logSize n k + ((m : ℝ) - k) * log 2 ≤ logSize n m := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [Nat.cast_add_one]
    linarith [ih (by omega), logSize_step hm]

private theorem logSize_block (hn : n = 17 * r) (hm : 4 * m ≤ n) (hr : 4 * r ≤ m) :
    103 / 100 * n * log 2 ≤ logSize n m := by
  have h0 : 0 < (192780 : ℝ) ^ r := by positivity
  have h1 := Real.log_le_log h0
    (show (192780 : ℝ) ^ r ≤ (shell n (4*r)).card from by rw [hn]; exact_mod_cast block_count r)
  rw [Real.log_pow] at h1
  have h2 := mul_le_mul_of_nonneg_left block_log (Nat.cast_nonneg (α := ℝ) r)
  have h3 := logSize_gap hr hm
  have h4 := mul_nonneg (sub_nonneg.mpr
    (show (↑(4*r) : ℝ) ≤ m from by exact_mod_cast hr))
    (log_nonneg (show (1 : ℝ) ≤ 2 from by norm_num))
  change (r : ℝ) * log 192780 ≤ logSize n (4 * r) at h1
  have he : (n : ℝ) = 17 * r := by exact_mod_cast hn
  calc
    _ = (r : ℝ) * (1751 / 100 * log 2) := by rw [he]; ring
    _ ≤ logSize n (4 * r) := h2.trans h1
    _ ≤ _ := by linarith

private theorem logSize_upper (hm : m ≤ n) : logSize n m ≤ 2 * n * log 2 := by
  have h : (shell n m).card ≤ 4 ^ n := by
    simpa [Word, Pauli, Fintype.card_fun, Fintype.card_prod] using card_le_univ (shell n m)
  unfold logSize
  calc
    _ ≤ log ((4 : ℝ) ^ n) :=
      Real.log_le_log (by exact_mod_cast shell_pos hm) (by exact_mod_cast h)
    _ = _ := by
      rw [show (4 : ℝ) = 2 ^ 2 from by norm_num, log_pow, log_pow]
      norm_num
      ring

end Counting

/- The crossover is placed at the logarithmic size of the rounded mean shell.
The two dimensions sum to twice the number of sites. -/

def upperDim (n m : ℕ) : ℕ := ⌊logSize n m / log 2⌋₊

def lowerDim (n m : ℕ) : ℕ := 2 * n - upperDim n m

def profile (a b x : ℝ) : ℝ := min x a - min x b

section Profile

variable {n m r : ℕ}

theorem dimensions (hn : n = 17 * r) (hm : 4 * m ≤ n) (hr : 4 * r ≤ m) :
    n ≤ upperDim n m ∧ upperDim n m ≤ 2 * n ∧
    (3 / 50 * n - 2) * log 2 ≤ upperDim n m * log 2 - lowerDim n m * log 2 ∧
    upperDim n m * log 2 ≤ logSize n m ∧ logSize n m - log 2 ≤ upperDim n m * log 2 := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hl := logSize_block hn hm hr
  have hmin : (n : ℝ) ≤ logSize n m / log 2 := by
    apply (le_div_iff₀ hp).mpr
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp.le]
  have hmax : logSize n m / log 2 ≤ ↑(2 * n) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact (div_le_iff₀ hp).mpr (logSize_upper (by omega))
  have hu : upperDim n m ≤ 2 * n := (Nat.floor_mono hmax).trans_eq (Nat.floor_natCast _)
  have hu' : (upperDim n m : ℝ) * log 2 ≤ logSize n m := by
    exact (le_div_iff₀ hp).mp (Nat.floor_le ((Nat.cast_nonneg n).trans hmin))
  have hlo : logSize n m - log 2 ≤ upperDim n m * log 2 := by
    have h := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (logSize n m / log 2))
    unfold upperDim
    linarith
  refine ⟨Nat.le_floor hmin, hu, ?_, hu', hlo⟩
  rw [lowerDim, Nat.cast_sub hu, Nat.cast_mul, Nat.cast_ofNat]
  linarith

private theorem profile_floor {a b x y : ℝ} (hab : a ≤ b) (hy : b ≤ y) :
    max 0 (min (b - a) (b - x)) ≤ profile a b x - profile a b y := by
  unfold profile
  rw [min_eq_right hy, min_eq_right (hab.trans hy)]
  rcases le_total x a with h | h
  · rw [min_eq_left h, min_eq_left (h.trans hab)]
    exact max_le (by linarith) ((min_le_left _ _).trans (by linarith))
  · rw [min_eq_right h]
    rcases le_total x b with h' | h'
    · rw [min_eq_left h']
      exact max_le (by linarith) ((min_le_right _ _).trans (by linarith))
    · rw [min_eq_right h']
      exact max_le (by linarith) ((min_le_right _ _).trans (by linarith))

private theorem profile_gap (hn : n = 17 * r) (hm : 4 * m ≤ n) (hr : 4 * r ≤ m) (k : ℕ) :
    (3 / 50 * max ((m : ℝ) - k) 0 - 2) * log 2 ≤
      profile (lowerDim n m * log 2) (upperDim n m * log 2) (logSize n k) -
      profile (lowerDim n m * log 2) (upperDim n m * log 2) (logSize n m) := by
  obtain ⟨hlo, _, hsep, hub, hlb⟩ := dimensions hn hm hr
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hle : lowerDim n m ≤ upperDim n m := by unfold lowerDim; omega
  apply le_trans _ (profile_floor
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hp.le) hub)
  rcases le_total k m with hkm | hmk
  · have ha : (k : ℝ) ≤ m := by exact_mod_cast hkm
    rw [max_eq_left (sub_nonneg.mpr ha)]
    apply le_trans _ (le_max_right _ _)
    apply le_min
    · have hmn : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n from by omega)
      have hx := mul_nonneg (sub_nonneg.mpr hmn) hp.le
      have hy := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hp.le
      linarith
    · have hgap := logSize_gap hkm hm
      have hx := mul_nonneg (sub_nonneg.mpr ha) hp.le
      linarith
  · have ha : (m : ℝ) ≤ k := by exact_mod_cast hmk
    rw [max_eq_right (sub_nonpos.mpr ha)]
    exact le_trans (by linarith) (le_max_left _ _)

end Profile

section Lower

variable {n m r : ℕ}
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The information formula to supply for each member of the ensemble.
The first map gives the syndrome, and the second labels errors modulo the
stabilizer. The offset may depend on the code but is independent of weight. -/
def ReadoutFormula (F : U → (Word n → ℝ) → ℝ) (offset : U → ℝ)
    (a : U → Word n → A) (b : U → Word n → B) : Prop :=
  ∀ u k, k ≤ n → F u (fixedWeight n k) = offset u +
    readoutEntropy (shell n k) (a u) - readoutEntropy (shell n k) (b u)

private theorem profile_error {e : Ensemble U} {F : U → (Word n → ℝ) → ℝ}
    {offset : U → ℝ} {a : U → Word n → A} {b : U → Word n → B}
    (ha : Fintype.card A = 2 ^ lowerDim n m)
    (hb : Fintype.card B = 2 ^ upperDim n m)
    (hca : CollisionBound e a) (hcb : CollisionBound e b)
    (hread : ReadoutFormula F offset a b) {k : ℕ} (hk : k ≤ n) :
    |e.avg (fun u => F u (fixedWeight n k)) - e.avg offset -
      profile (lowerDim n m * log 2) (upperDim n m * log 2) (logSize n k)| ≤ log 2 := by
  have hs := entropy_interval (shell_pos hk) (show 0 < Fintype.card A by rw [ha]; positivity) hca
  have ht := entropy_interval (shell_pos hk) (show 0 < Fintype.card B by rw [hb]; positivity) hcb
  rw [ha, Nat.cast_pow, Nat.cast_ofNat, log_pow] at hs
  rw [hb, Nat.cast_pow, Nat.cast_ofNat, log_pow] at ht
  have he : e.avg (fun u => F u (fixedWeight n k)) =
      e.avg offset + e.avg (fun u => readoutEntropy (shell n k) (a u)) -
      e.avg (fun u => readoutEntropy (shell n k) (b u)) := by
    rw [← e.add, ← e.sub]
    exact congrArg e.avg (funext fun u => hread u k hk)
  rw [he, abs_le]
  unfold profile logSize
  constructor <;> linarith

private theorem shell_advantage {e : Ensemble U} {F : U → (Word n → ℝ) → ℝ}
    {offset : U → ℝ} {a : U → Word n → A} {b : U → Word n → B}
    (hn : n = 17 * r) (hm : 4 * m ≤ n) (hr : 4 * r ≤ m)
    (ha : Fintype.card A = 2 ^ lowerDim n m)
    (hb : Fintype.card B = 2 ^ upperDim n m)
    (hca : CollisionBound e a) (hcb : CollisionBound e b)
    (hread : ReadoutFormula F offset a b) {k : ℕ} (hk : k ≤ n) :
    (3 / 50 * max ((m : ℝ) - k) 0 - 4) * log 2 ≤
      e.avg (fun u => F u (fixedWeight n k) - F u (fixedWeight n m)) := by
  have hu := (abs_le.mp (profile_error ha hb hca hcb hread (show m ≤ n by omega))).2
  have hl := (abs_le.mp (profile_error ha hb hca hcb hread hk)).1
  rw [e.sub]
  linarith [profile_gap hn hm hr k]

private theorem averaged_mixture {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (e : Ensemble U) {F : U → (Word n → ℝ) → ℝ} (hF : ∀ u, FlagDataProcessing (F u)) (m : ℕ) :
    (∑ k ∈ range (n + 1), weight n q k *
      e.avg (fun u => F u (fixedWeight n k) - F u (fixedWeight n m))) ≤
    e.avg (fun u => F u (independent n q) - F u (fixedWeight n m)) + log (n + 1 : ℝ) := by
  calc
    _ = e.avg (fun u => ∑ k ∈ range (n + 1), weight n q k *
          (F u (fixedWeight n k) - F u (fixedWeight n m))) := by
      rw [e.over_sum]
      exact sum_congr rfl fun _ _ => (e.scale _ _).symm
    _ ≤ e.avg (fun u => F u (independent n q) - F u (fixedWeight n m) + log (n + 1 : ℝ)) := by
      apply e.mono
      intro u
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, weight_sum, one_mul]
      linarith [(independent_mixture (hF u) hq hq').2]
    _ = _ := by rw [e.add, e.const]

theorem rate_window {q : ℝ} (hn : n = 17 * r) (hr : 0 < r) (hlo : 4 / 17 ≤ q)
    (hhi : q ≤ 1 / 4) :
    4 * r ≤ ⌊n * q⌋₊ ∧ 4 * ⌊n * q⌋₊ ≤ n ∧ 1 ≤ n * q * (1 - q) := by
  have hq : 0 ≤ q := by linarith
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hn' : (n : ℝ) = 17 * r := by exact_mod_cast hn
  have hl : (↑(4 * r) : ℝ) ≤ n * q := by
    rw [Nat.cast_mul, Nat.cast_ofNat, hn']
    nlinarith
  have hfloor := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hq)
  have hfloor' : (↑(4 * ⌊n * q⌋₊) : ℝ) ≤ n := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α := ℝ) n)]
  have hnq : 4 ≤ n * q := by
    rw [Nat.cast_mul, Nat.cast_ofNat] at hl
    linarith
  refine ⟨Nat.le_floor hl, by exact_mod_cast hfloor', ?_⟩
  have h := mul_le_mul_of_nonneg_left (show 3 / 4 ≤ 1 - q from by linarith)
    (show 0 ≤ n * q from by linarith)
  linarith

/-- A finite lower bound under the two readout-size and collision conditions
and the entropy identity. The proof takes the average over the code ensemble
before selecting one code. It needs no asymptotic distribution theorem. -/
theorem lower_witness {q : ℝ} (hn : n = 17 * r) (hr : 0 < r)
    (hlo : 4 / 17 ≤ q) (hhi : q ≤ 1 / 4) {e : Ensemble U}
    {F : U → (Word n → ℝ) → ℝ} (hF : ∀ u, FlagDataProcessing (F u))
    {offset : U → ℝ} {a : U → Word n → A} {b : U → Word n → B}
    (ha : Fintype.card A = 2 ^ lowerDim n ⌊n * q⌋₊)
    (hb : Fintype.card B = 2 ^ upperDim n ⌊n * q⌋₊)
    (hca : CollisionBound e a) (hcb : CollisionBound e b)
    (hread : ReadoutFormula F offset a b) :
    ∃ u, (3 / 200 * √(n * q * (1 - q)) - 203 / 50) * log 2 - log (n + 1 : ℝ) ≤
      F u (independent n q) - F u (fixedWeight n ⌊n * q⌋₊) := by
  have hq : 0 ≤ q := by linarith
  have hq' : q ≤ 1 := by linarith
  obtain ⟨hm₁, hm₂, hv⟩ := rate_window hn hr hlo hhi
  have htail := binomial_lower_tail hq hq' hv
  have hmix := averaged_mixture hq hq' e hF ⌊n * q⌋₊
  have hlog : 0 < log 2 := log_pos (by norm_num)
  let d := fun u => F u (independent n q) - F u (fixedWeight n ⌊n * q⌋₊)
  obtain ⟨u, hu⟩ := e.exists_ge d
  refine ⟨u, ?_⟩
  have lower : (3 / 200 * √(n * q * (1 - q)) - 203 / 50) * log 2 ≤
      e.avg d + log (n + 1 : ℝ) := by
    apply le_trans _ hmix
    calc
      _ ≤ (3 / 50 * (∑ k ∈ range (n + 1), weight n q k * max ((⌊n * q⌋₊ : ℝ) - k) 0) -
          4 * (∑ k ∈ range (n + 1), weight n q k)) * log 2 := by
        rw [weight_sum]
        apply mul_le_mul_of_nonneg_right _ hlog.le
        linarith
      _ = ∑ k ∈ range (n + 1), weight n q k *
          ((3 / 50 * max ((⌊n * q⌋₊ : ℝ) - k) 0 - 4) * log 2) := by
        simp only [mul_sum, ← sum_sub_distrib, sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left
          (shell_advantage hn hm₂ hm₁ ha hb hca hcb hread (Nat.le_of_lt_succ (mem_range.mp hk)))
          (weight_nonneg n hq hq' k)
  exact (sub_le_iff_le_add.mpr lower).trans hu

end Lower

end

/-- The concrete parameter of the two-channel test belongs to the interval
on which the lower witness applies. -/
theorem target_interval :
    (4 : ℝ) / 17 ≤ 4873 / 20000 ∧ (4873 : ℝ) / 20000 ≤ 1 / 4 := by norm_num

/-- A simple consequence with no logarithmic remainder. For sufficiently
large multiples of 17, the lower bound in `lower_witness` exceeds a fixed
positive multiple of the square root of the block length. -/
theorem lower_order {n : ℕ} {q : ℝ} (hn : 10000000000 ≤ n)
    (hlo : 4 / 17 ≤ q) (hhi : q ≤ 1 / 4) :
    √n / 1000 ≤ (3 / 200 * √(n * q * (1 - q)) - 203 / 50) * log 2 - log (n + 1 : ℝ) := by
  have hn' : 10000000000 ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : 100000 ≤ √n := by
    apply (sq_le_sq₀ (by norm_num) (sqrt_nonneg _)).mp
    rw [sq_sqrt (Nat.cast_nonneg _)]
    linarith
  have hq : 4 / 25 ≤ q * (1 - q) := by
    have := mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ 1 - q from by linarith)
    linarith
  have hs : 2 / 5 * √n ≤ √(n * q * (1 - q)) := by
    have hv := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) n)
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt (by linarith : 0 ≤ n * q * (1 - q)), mul_pow, sq_sqrt (Nat.cast_nonneg _)]
    linarith
  have hlog2 : 1 / 2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (show 0 < (1 : ℝ) / 2 from by norm_num)
    rw [log_div one_ne_zero (by norm_num), log_one] at h
    linarith
  have hlog : log (n + 1 : ℝ) ≤ 72 + √n / 2500 := by
    have h := log_le_sub_one_of_pos (show 0 < √((n : ℝ) + 1) / 10000 from by positivity)
    rw [log_div (by positivity) (by norm_num), log_sqrt (by positivity),
      show (10000 : ℝ) = 10 ^ 4 from by norm_num, log_pow] at h
    have ht : √((n : ℝ) + 1) ≤ 2 * √n := by
      apply sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, sq_sqrt (Nat.cast_nonneg _)]
      linarith
    norm_num at h
    linarith [log_le_sub_one_of_pos (by norm_num : 0 < (10 : ℝ))]
  have hpos : 0 ≤ 3 / 200 * √(n * q * (1 - q)) - 203 / 50 := by linarith
  linarith [mul_le_mul_of_nonneg_left hlog2 hpos]

end QubitCapacity.Sharp
