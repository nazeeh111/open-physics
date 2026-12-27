import Tradeoffs.Complex
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simultaneous rounding in the finite endpoint construction. -/

noncomputable section
open Finset
namespace Tradeoffs

variable {k : ℕ}

/-- Integer rounding in the hyperplane of sum zero with strict
coordinate error below one, including preservation of integers. -/
theorem round_balanced (x : Fin k → ℝ) (hx : ∑ i, x i = 0) :
    ∃ u : Fin k → ℤ, (∑ i, u i) = 0 ∧ ∀ i, |x i - (u i : ℝ)| < 1 := by
  let a : Fin k → ℤ := fun i => ⌊x i⌋
  let t := univ.filter (fun i => (a i : ℝ) < x i)
  let d : ℤ := -(∑ i, a i)
  have hsum : (d : ℝ) = ∑ i, (x i - (a i : ℝ)) := by
    rw [sum_sub_distrib, hx, zero_sub]
    simp [d]
  have h0 : 0 ≤ d := by
    have hn : (0:ℝ) ≤ (d:ℝ) := by
      rw [hsum]
      exact sum_nonneg fun i _ => sub_nonneg.mpr (Int.floor_le _)
    exact_mod_cast hn
  have h1 : (d:ℝ) ≤ (t.card:ℝ) := by
    rw [hsum]
    calc
      _ ≤ ∑ i, if i ∈ t then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro i _
        split_ifs with hi
        · exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x i))).le
        · have h : ¬ (a i : ℝ) < x i := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
          exact sub_nonpos.mpr (not_lt.mp h)
      _ = _ := by rw [← sum_filter]; simp
  have hs : d ≤ (t.card:ℤ) := by exact_mod_cast h1
  have hd : d.toNat ≤ t.card := by omega
  obtain ⟨s,hst,hsc⟩ := Finset.exists_subset_card_eq hd
  refine ⟨fun i => a i + if i ∈ s then 1 else 0, ?_, ?_⟩
  · rw [sum_add_distrib, ← sum_filter]
    have cc : (s.card:ℤ) = -(∑ i, a i) := by
      change (s.card:ℤ) = d
      omega
    simp [cc]
  · intro i
    have low : (a i : ℝ) ≤ x i := Int.floor_le _
    have high : x i < (a i : ℝ) + 1 := Int.lt_floor_add_one _
    change |x i - ((a i + if i ∈ s then 1 else 0 : ℤ) : ℝ)| < 1
    split_ifs with hi
    · have lt : (a i : ℝ) < x i := (mem_filter.mp (hst hi)).2
      push_cast
      rw [abs_lt]
      constructor <;> linarith
    · simp only [add_zero]
      rw [abs_lt]
      constructor <;> linarith

/-- Each list may move at most one unit into or out of each bin.
The recursion removes such a vector and keeps the other lists free. -/
def realizable : ℕ → (Fin k → ℤ) → Prop
  | 0, u => ∀ i, u i = 0
  | m+1, u => ∃ v : Fin k → ℤ, (∑ i, v i) = 0 ∧
      (∀ i, |v i| ≤ 1) ∧ realizable m (fun i => u i - v i)

theorem decompose_transfer (m : ℕ) (u : Fin k → ℤ)
    (hu : (∑ i, u i) = 0) (h : ∀ i, |u i| ≤ (m:ℤ)) : realizable m u := by
  induction m generalizing u with
  | zero =>
    rw [realizable]
    intro i
    simpa using h i
  | succ m ih =>
    let a : ℝ := (m:ℝ) + 1
    have ha : 0 < a := by unfold a; positivity
    let w : Fin k → ℝ := fun i => (u i : ℝ) / a
    have zero : ∑ i, w i = 0 := by
      unfold w
      simp only [div_eq_mul_inv, ← sum_mul, ← Int.cast_sum, hu, Int.cast_zero, zero_mul]
    obtain ⟨v,hv,err⟩ := round_balanced w zero
    have lim (i : Fin k) : |w i| ≤ 1 := by
      have bound : |(u i:ℝ)| ≤ a := by unfold a; exact_mod_cast h i
      rw [show w i = (u i : ℝ)/a from rfl, abs_div, abs_of_pos ha, div_le_iff₀ ha]
      simpa using bound
    rw [realizable]
    refine ⟨v,hv,?_,ih _ ?_ ?_⟩
    · intro i
      have lt : |(v i:ℝ)| < 2 := by
        rw [abs_lt]
        have hw := abs_le.mp (lim i)
        have he := abs_lt.mp (err i)
        constructor <;> linarith
      have z : |v i| < 2 := by exact_mod_cast lt
      omega
    · rw [sum_sub_distrib,hu,hv,sub_zero]
    · intro i
      have eq : (u i:ℝ) = ((m:ℝ)+1) * w i := by
        change _ = a * ((u i:ℝ)/a)
        field_simp
      have hm : (0:ℝ) ≤ (m:ℝ) := by positivity
      have hw := abs_le.mp (lim i)
      have he := abs_lt.mp (err i)
      have lt : |(u i:ℝ) - v i| < (m:ℝ)+1 := by
        rw [abs_lt]
        constructor <;> nlinarith
      have z : |u i-v i| < (m:ℤ)+1 := by exact_mod_cast lt
      omega

/-- Feedback for one block with increment d, step length g and
error allowance H. The guarantee does not grow with the number of bins. -/
theorem feedback (d E : Fin k → ℝ) (g H : ℝ) (hg : 0 < g) (hH : g ≤ H)
    (ds : ∑ i, d i = 0) (es : ∑ i, E i = 0)
    (db : ∀ i, |d i| ≤ 5*g) (eb : ∀ i, |E i| ≤ H) :
    ∃ u : Fin k → ℤ, realizable 6 u ∧ (∑ i, u i) = 0 ∧
      (∑ i, (E i + d i - g * u i)) = 0 ∧
      ∀ i, |E i + d i - g * u i| ≤ H := by
  have pos := lt_of_lt_of_le hg hH
  let w := fun i => d i / g + E i / H
  have zero : (∑ i, w i) = 0 := by
    unfold w
    simp only [sum_add_distrib, div_eq_mul_inv, ← sum_mul, ds, es, zero_mul, add_zero]
  obtain ⟨u,hs,he⟩ := round_balanced w zero
  refine ⟨u,decompose_transfer _ u hs ?_,hs,?_,?_⟩
  · intro i
    have one : |E i / H| ≤ 1 := by
      rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,one_mul]
      exact eb i
    have five : |d i / g| ≤ 5 := by
      rw [abs_div,abs_of_pos hg,div_le_iff₀ hg]
      exact db i
    have lim : |w i| ≤ 6 :=
      (abs_add_le _ _).trans (by linarith)
    have hw := abs_le.mp lim
    have herr := abs_lt.mp (he i)
    have bound : |(u i : ℝ)| < 7 := by
      rw [abs_lt]
      constructor <;> linarith
    have z : |u i| < 7 := by exact_mod_cast bound
    omega
  · rw [sum_sub_distrib,sum_add_distrib,ds,es,← mul_sum]
    simp [← Int.cast_sum,hs]
  · intro i
    have gH : 0 ≤ 1 - g/H := by
      rw [sub_nonneg,div_le_iff₀ pos,one_mul]
      exact hH
    have eq : E i + d i - g * (u i:ℝ) =
        (1-g/H)*E i + g*(w i - u i) := by
      unfold w
      field_simp
      ring
    rw [eq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg gH,abs_of_pos hg]
    calc
      _ ≤ (1-g/H)*H + g*1 := add_le_add
        (mul_le_mul_of_nonneg_left (eb i) gH)
        (mul_le_mul_of_nonneg_left (he i).le hg.le)
      _ = H := by field_simp

open Polynomial

/-- Strict alternating signs on n+1 extrema need degree at least n. -/
theorem strict_alternation {n : ℕ} (hn : 0 < n) (p : ℝ[X])
    (h : ∀ i ≤ n, (-1:ℝ)^i * p.eval (node n i) < 0) : n ≤ p.natDegree := by
  by_contra! hd
  let f : ℕ → ℝ := fun i => (-1:ℝ)^i * p.eval (node n i)
  have nonempty : (Finset.range (n+1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨a,ha,hlo⟩ := Finset.exists_min_image _ f nonempty
  obtain ⟨b,hb,hhi⟩ := Finset.exists_max_image _ f nonempty
  have neg : f b < 0 := h b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))
  have neg' : f a < 0 := (hlo b hb).trans_lt neg
  let q := C (-f a) * cheb n + p
  have deg : q.natDegree ≤ n :=
    (natDegree_add_le _ _).trans (max_le
        ((natDegree_C_mul_le _ _).trans (cheb_top n).1) hd.le)
  have bound (i : ℕ) (hi : i ≤ n) :
      |q.eval (node n i)| ≤ f b - f a := by
    have hmem := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    have eq : (-1:ℝ)^i * q.eval (node n i) = f i - f a := by
      dsimp only [q]
      rw [eval_add, eval_mul, eval_C, node_val hn, mul_add,
          show (-1:ℝ)^i * (-f a * (-1)^i) = -f a by
            rw [mul_left_comm, ← mul_pow]; norm_num]
      dsimp only [f]
      ring
    have e := congrArg abs eq
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (sub_nonneg.mpr (hlo i hmem))] at e
    rw [e]
    linarith [hhi i hmem]
  have t := node_coeff_bound hn q deg bound
  have lead : q.coeff n = -f a * (2:ℝ)^(n-1) := by
    dsimp only [q]
    rw [coeff_add, coeff_C_mul, (cheb_top n).2, coeff_eq_zero_of_natDegree_lt hd, add_zero]
  rw [lead,abs_of_pos (mul_pos (neg_pos.mpr neg') (by positivity))] at t
  have lt : f b - f a < -f a := by linarith
  exact (not_le_of_gt (mul_lt_mul_of_pos_right lt (by positivity : (0:ℝ)<2^(n-1)))) t

/-- A degree-limited ratio cannot decrease the product when the two
current bins attain their respective maxima at alternating extrema.
The bounds a and b are for changes in squared bin norms. -/
theorem exchange_barrier {n m : ℕ} (hm : 2*m < n)
    (p q : ℂ[X]) (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ m)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : ∀ i ≤ n,
       ((-1:ℝ)^i = 1 → p.eval (node n i : ℂ) ≠ 0 ∧
        ‖q.eval (node n i : ℂ)‖^2 ≤ a * ‖p.eval (node n i : ℂ)‖^2) ∧
       ((-1:ℝ)^i = -1 → q.eval (node n i : ℂ) ≠ 0 ∧
        ‖p.eval (node n i : ℂ)‖^2 ≤ b * ‖q.eval (node n i : ℂ)‖^2)) :
    1 ≤ a*b := by
  by_contra! bad
  let r := C b * magnitude q - C ((1+a*b)/2) * magnitude p
  have hd : r.natDegree ≤ 2*m := by
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans ((mag_degree q).trans
        (Nat.mul_le_mul_left 2 hq))) ((natDegree_C_mul_le _ _).trans
        ((mag_degree p).trans (Nat.mul_le_mul_left 2 hp)))
  apply (not_le_of_gt (hd.trans_lt hm))
  apply strict_alternation (by omega)
  intro i hi
  dsimp only [r]
  rw [eval_sub,eval_mul,eval_mul,eval_C,eval_C,mag_eval,mag_eval]
  rcases neg_one_pow_eq_or ℝ i with e|e
  · obtain ⟨nz,bnd⟩ := (ht i hi).1 e
    have epos := pow_pos (norm_pos_iff.mpr nz) 2
    have lt := mul_lt_mul_of_pos_right bad epos
    have le := mul_le_mul_of_nonneg_left bnd hb.le
    rw [e,one_mul]
    linarith only [lt,le]
  · obtain ⟨nz,bnd⟩ := (ht i hi).2 e
    have epos := pow_pos (norm_pos_iff.mpr nz) 2
    have lt := mul_lt_mul_of_pos_right bad (mul_pos hb epos)
    have le := mul_le_mul_of_nonneg_left bnd (by positivity : 0 ≤ 1+a*b)
    rw [e,neg_one_mul]
    linarith only [lt,le]

end Tradeoffs
