import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Finite parts of the circle argument.  Occurrences and sample outcomes
are different types, allowing repeated positions and dependent sampling.
All expectations are finite weighted sums. Analytic estimates for the
logarithmic derivative are hypotheses in the finite reduction.
-/

namespace PQSP.Circles
open Finset
noncomputable section

variable {ι Ω : Type*}

section Median

/-- The two extreme choices of slope at a tie. -/
def low (z c : ℝ) : ℝ := if z ≤ c then -1 else 1

def high (z c : ℝ) : ℝ := if z < c then -1 else 1

/-- A median for an arbitrary nonempty finite list, with multiplicity. -/
theorem median_exists (s : Finset ι) (hs : s.Nonempty) (v : ι → ℝ) :
    ∃ c ∈ s.image v, (∑ i ∈ s, low (v i) c) ≤ 0 ∧ 0 ≤ ∑ i ∈ s, high (v i) c := by
  let S := s.image v
  have hS : S.Nonempty := hs.image v
  let A := S.filter fun c => (∑ i ∈ s, low (v i) c) ≤ 0
  have hA : A.Nonempty := by
    refine ⟨S.max' hS, mem_filter.mpr ⟨S.max'_mem hS, ?_⟩⟩
    apply sum_nonpos
    intro i hi
    rw [low, if_pos (le_max' S (v i) (mem_image_of_mem v hi))]
    norm_num
  let c := A.min' hA
  obtain ⟨hc, hneg⟩ := mem_filter.mp (show c ∈ A from min'_mem A hA)
  refine ⟨c, hc, hneg, ?_⟩
  let P := S.filter fun z => z < c
  by_cases hp : P.Nonempty
  · let d := P.max' hp
    obtain ⟨hd, hdc⟩ := mem_filter.mp (show d ∈ P from max'_mem P hp)
    have hn : 0 < ∑ i ∈ s, low (v i) d := by
      by_contra! hh
      have hm : d ∈ A := mem_filter.mpr ⟨hd, hh⟩
      exact (not_lt_of_ge (show c ≤ d from min'_le A d hm)) hdc
    apply hn.le.trans
    apply sum_le_sum
    intro i hi
    by_cases h : v i < c
    · have h' : v i ≤ d := le_max' P (v i) (mem_filter.mpr ⟨mem_image_of_mem v hi,h⟩)
      simp [high, low, h, h']
    · rw [high, if_neg h, low]
      split <;> norm_num
  · apply sum_nonneg
    intro i hi
    have h : ¬v i < c := fun hh => hp ⟨v i, mem_filter.mpr ⟨mem_image_of_mem v hi,hh⟩⟩
    simp [high,h]

/-- Fill every median tie with a common fractional value, giving
zero total slope and the full absolute deviation as objective. -/
theorem median_slopes (s : Finset ι) (hs : s.Nonempty) (v : ι → ℝ) :
    ∃ c ∈ s.image v, ∃ t : ι → ℝ, (∑ i ∈ s, t i) = 0 ∧
      ∀ i ∈ s, |t i| ≤ 1 ∧ t i * (v i - c) = |v i - c| := by
  obtain ⟨c, hc, hn, hp⟩ := median_exists s hs v
  let a := ∑ i ∈ s, low (v i) c
  let b := ∑ i ∈ s, high (v i) c
  have ha : a ≤ 0 := hn
  have hb : 0 ≤ b := hp
  have ex : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ u*a+(1-u)*b = 0 := by
    by_cases e : b-a = 0
    · exact ⟨0,le_rfl,zero_le_one, by nlinarith⟩
    · have h : 0 < b-a := lt_of_le_of_ne (by linarith) (Ne.symm e)
      refine ⟨b/(b-a), div_nonneg hb h.le, (div_le_one h).2 (by linarith), ?_⟩
      field_simp
      ring
  obtain ⟨u,hu,hv,he⟩ := ex
  refine ⟨c,hc,fun i => u*low (v i) c + (1-u)*high (v i) c, ?_, ?_⟩
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    exact he
  intro i _
  simp only [low, high]
  rcases lt_trichotomy (v i) c with h|h|h
  · rw [if_pos h.le, if_pos h, abs_of_neg (sub_neg.mpr h)]
    constructor
    · rw [abs_le]
      constructor <;> linarith
    ring
  · rw [h]
    simp only [if_pos le_rfl, if_neg (lt_irrefl c), sub_self, mul_zero,
      abs_zero, and_true]
    rw [abs_le]
    constructor <;> linarith
  · rw [if_neg (not_le.mpr h), if_neg (not_lt.mpr h.le), abs_of_pos (sub_pos.mpr h)]
    constructor
    · rw [abs_le]
      constructor <;> linarith
    ring

/-- Build a bounded assignment with a prescribed small bias. -/
theorem median_gain (s : Finset ι) (hs : s.Nonempty) (v : ι → ℝ)
    (d : ℝ) (hd : |d| ≤ 1/10) :
    ∃ c ∈ s.image v, ∃ w : ι → ℝ, (∀ i ∈ s, |w i| ≤ 1) ∧
     (∑ i ∈ s, w i) = s.card * d ∧
      s.card * d * c + 2/5 * ∑ i ∈ s, |v i - c| ≤ ∑ i ∈ s, w i * v i := by
  obtain ⟨c,hc,t,ht,h⟩ := median_slopes s hs v
  let w := fun i => d + (1/2)*t i
  have hw : ∑ i ∈ s, w i = s.card * d := by
    unfold w
    rw [sum_add_distrib, ← mul_sum, ht, sum_const, nsmul_eq_mul]
    ring
  refine ⟨c,hc,w,?_,hw,?_⟩
  · intro i hi
    unfold w
    obtain ⟨h1,h2⟩ := abs_le.mp (h i hi).1
    obtain ⟨h3,h4⟩ := abs_le.mp hd
    rw [abs_le]
    constructor <;> linarith
  rw [← hw, sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨_,he⟩ := h i hi
  have l := mul_le_mul_of_nonneg_right hd (abs_nonneg (v i - c))
  rw [← abs_mul] at l
  have b := (neg_le_abs (d*(v i-c))).trans l
  unfold w
  linarith

end Median
section Expected

/-- A sampled conjugate pair can create two poles. Only the individual
selection probabilities enter this inequality. -/
theorem two_poles (s : Finset ι) (o : Finset Ω) (p : Ω → ℝ)
    (hp : ∀ a ∈ o, 0 ≤ p a) (hit : Ω → ι → ℝ) (d : ι → ℝ)
    (hd : ∀ i ∈ s, 0 ≤ d i)
    {θ : ℝ} (hθ : ∀ i ∈ s, ∑ a ∈ o, p a * hit a i ≤ θ)
    (cost : Ω → ℝ) (hc : ∀ a ∈ o, cost a ≤ ∑ i ∈ s, 2 * hit a i * d i) :
    ∑ a ∈ o, p a * cost a ≤ 2 * θ * ∑ i ∈ s, d i := by
  calc
    _ ≤ ∑ a ∈ o, p a * ∑ i ∈ s, 2 * hit a i * d i :=
        sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hc a ha) (hp a ha)
    _ = ∑ i ∈ s, 2 * (∑ a ∈ o, p a * hit a i) * d i := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring
    _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hθ i hi) (by norm_num)) (hd i hi)

/-- From a winding comparison in every sample to an estimate on the sum
of the child orders, independent of the chosen distribution of samples. -/
theorem order_bound (s : Finset ι) (o : Finset Ω) (p : Ω → ℝ)
    (hp : ∀ a ∈ o, 0 ≤ p a) (one : ∑ a ∈ o, p a = 1)
    (hit : Ω → ι → ℝ) {θ parent children : ℝ}
    (hθ : ∀ i ∈ s, ∑ a ∈ o, p a * hit a i ≤ θ)
    (hw : ∀ a ∈ o, children ≤ parent + ∑ i ∈ s, 2 * hit a i) :
    children ≤ parent + 2 * θ * s.card := by
  have h := two_poles s o p hp hit (fun _ => 1) (fun _ _ => zero_le_one)
    hθ (fun _ => children - parent)
    (fun a ha => by simpa only [mul_one] using sub_le_iff_le_add'.mpr (hw a ha))
  rw [← sum_mul, one, one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  exact sub_le_iff_le_add'.mp h

/-- Matched-pair loss and the one-percent reference charge still leave
room for one tenth of the full absolute deviation. -/
theorem pay_reference {S S' err ref : ℝ} (hs : 0 ≤ S)
    (hpair : S ≤ 2*S' + err) (href : ref ≤ S/100) :
    ref + S/10 ≤ 2/5*S' + err/5 := by
  linarith

/-- Marginal sampling plus the local inequality absorbs the expected poles.
This step needs no product-measure or independence hypothesis. -/
theorem absorb_sample (s : Finset ι) (o : Finset Ω) (p : Ω → ℝ)
    (hp : ∀ a ∈ o, 0 ≤ p a) (one : ∑ a ∈ o, p a = 1)
    (hit : Ω → ι → ℝ) (d : ι → ℝ) (hd : ∀ i ∈ s, 0 ≤ d i)
    (hθ : ∀ i ∈ s, ∑ a ∈ o, p a * hit a i ≤ 1/100)
    (cost : Ω → ℝ) (hc : ∀ a ∈ o, cost a ≤ ∑ i ∈ s, 2 * hit a i * d i)
    {P cap : ℝ} (local_bound : ∀ a ∈ o, P ≤ cap + cost a) :
    P - (∑ i ∈ s, d i)/10 ≤ cap := by
  have h := two_poles s o p hp hit d hd hθ cost hc
  have k : ∑ a ∈ o, p a * (P - cap) ≤ ∑ a ∈ o, p a * cost a :=
    sum_le_sum fun a ha =>
      mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (local_bound a ha)) (hp a ha)
  rw [← sum_mul, one, one_mul] at k
  have hsum : 0 ≤ ∑ i ∈ s, d i := sum_nonneg hd
  linarith

end Expected

section Boundaries

/-- One-sided contribution at an outer boundary. -/
theorem outer_bound {q N : ℝ} (hq : 0 ≤ q) (hN : q ≤ N) (F c : ℝ) :
    q*(F-c) ≤ -N*max (c-F) 0 + N*|F-c| := by
  rcases le_total c F with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [mul_le_mul_of_nonneg_right hN (sub_nonneg.mpr h)]
  · rw [max_eq_left (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [mul_nonpos_of_nonneg_of_nonpos hq (sub_nonpos.mpr h)]

/-- One-sided contribution from a hole in a region. -/
theorem inner_bound {q N : ℝ} (hq : 0 ≤ q) (hN : q ≤ N) (F c : ℝ) :
    q*(c-F) ≤ N*max (c-F) 0 :=
  (mul_le_mul_of_nonneg_left (le_max_left _ _) hq).trans
    (mul_le_mul_of_nonneg_right hN (le_max_right _ _))

/-- Simultaneous one-sided accounting at all the holes of one region. -/
theorem regional_estimate (s : Finset ι) (q N F : ι → ℝ)
    {q₀ N₀ : ℝ} (h₀ : 0 ≤ q₀) (h₁ : q₀ ≤ N₀)
    (h : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ N i) (u c : ℝ) :
    q₀*u - (∑ i ∈ s, q i*F i) - (q₀ - ∑ i ∈ s, q i)*c ≤
      (∑ i ∈ s, N i*max (c-F i) 0) - N₀*max (c-u) 0 + N₀*|u-c| := by
  have r := sum_le_sum (s := s) (fun i hi => inner_bound (h i hi).1 (h i hi).2 (F i) c)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at r
  linarith [outer_bound h₀ h₁ u c]

/-- The inward normal at a removed disk reverses the sign of its flux. -/
theorem inward_flux {b B mass w pos : ℝ}
    (hb : b ≤ B) (hl : 0 ≤ mass) (hw : w ≤ pos) :
    (b-B)*(mass-w) ≤ (B-b)*pos := by
  linarith [mul_le_mul_of_nonneg_left (show w-mass ≤ pos by linarith) (sub_nonneg.mpr hb)]

/-- Replace the mass of a child in a link by the mass of the parent. -/
theorem link_charge {b t M m : ℝ} (ht : 0 ≤ t) (hm : m ≤ M) :
    (b-t)*M ≤ b*M-t*m := by
  linarith [mul_le_mul_of_nonneg_left hm ht]

end Boundaries
section Cancellation

variable [Fintype ι] [DecidableEq ι]

/-- Children of node i. The parent entry of the root is ignored. -/
def kids (p : ι → ι) (r i : ι) : Finset ι :=
  (univ.erase r).filter fun j => p j = i

/-- Interior boundary values occur once with each sign. For this
identity neither an ordering nor an acyclicity assumption is needed. -/
theorem flux_sum (p : ι → ι) (r : ι) (b : ι → ℝ) :
    ∑ i, (b i - ∑ j ∈ kids p r i, b j) = b r := by
  rw [sum_sub_distrib]
  unfold kids
  rw [sum_fiberwise, ← sum_erase_add _ b (mem_univ r)]
  ring

/-- Telescope the regional and link inequalities on an arbitrary
finite family of nested circles, with the same orientation on both
boundary fields. -/
theorem telescope (p : ι → ι) (r : ι) (a b cost err : ι → ℝ)
    (hr : a r = 0)
    (h : ∀ i, a i - (∑ j ∈ kids p r i, a j) + cost i ≤
                  b i - (∑ j ∈ kids p r i, b j) + err i) :
    ∑ i, cost i ≤ b r + ∑ i, err i := by
  have u := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib, sum_add_distrib, flux_sum, flux_sum, hr, zero_add] at u
  exact u

/-- A link with no remaining fractional choices gives the same type
of inequality as a region with holes. -/
theorem link_to_region {a₁ a₂ cost err b₁ b₂ M₁ M₂ : ℝ}
    (hb : 0 ≤ b₂) (hm : M₂ ≤ M₁)
    (h : a₁ - a₂ + cost ≤ (b₁-b₂)*M₁ + err) :
    a₁ - a₂ + cost ≤ b₁*M₁ - b₂*M₂ + err :=
  h.trans (add_le_add_right (link_charge hb hm) _)

/-- Formal reduction for all nodes and for separate maximizing tests.
The assumptions include the analytic boundary estimate at each node
and a pointwise error estimate for the integral rounding. -/
theorem separated_maxima (p : ι → ι) (r : ι) (a b m cost err : ι → ℝ)
    {n lx ly ux uy bx by0 ex ey R : ℝ}
    (ar : a r = 0) (br : b r = Real.log n) (mr : m r = 1)
    (reg : ∀ i, a i - (∑ j ∈ kids p r i, a j) + cost i ≤
           b i*m i - (∑ j ∈ kids p r i, b j*m j) + err i)
    (signs : bx - by0 = (∑ i, cost i) + ex - ey)
    (he : ex - ey ≤ R)
    (hx : 2 * lx ≤ ux + bx) (hy : 2 * ly ≤ uy - by0) :
    lx + ly ≤ (ux + uy + Real.log n + (∑ i, err i) + R)/2 := by
  have t := telescope p r a (fun i => b i*m i) cost err ar reg
  simp only [br, mr, mul_one] at t
  linarith

end Cancellation

/-- Opposite moment rounding of consecutive bracketed transfers. -/
theorem choose_moment {s a b K : ℝ} (h : |s| ≤ K)
    (ha : -K ≤ a) (ha' : a ≤ 0) (hb : 0 ≤ b) (hb' : b ≤ K) :
    ∃ e, (e = a ∨ e = b) ∧ |s + e| ≤ K := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rcases le_total s 0 with hs|hs
  · refine ⟨b, Or.inr rfl, abs_le.mpr ?_⟩
    constructor <;> linarith
  · refine ⟨a, Or.inl rfl, abs_le.mpr ?_⟩
    constructor <;> linarith

/-- Three vertically separated groups in one thin horizontal box.
They have three different memberships in the two concentric disks. -/
theorem vertical_groups :
    (3/100:ℝ)^2 + (10001/10000:ℝ)^2 < (1001/1000:ℝ)^2 ∧
    (1001/1000:ℝ)^2 < (3/100:ℝ)^2 + (3/2:ℝ)^2 ∧
    (3/100:ℝ)^2 + (3/2:ℝ)^2 < 2^2 ∧
    (2:ℝ)^2 < (3/100:ℝ)^2 + (39999/20000:ℝ)^2 ∧
    (39999/20000:ℝ) < 2 := by norm_num

section IntegerSteps

/-- A legal unit step always exists in a positive integral range. -/
theorem step_choice (q N : ℤ) (hn : 1 ≤ N) (hq : 0 ≤ q) (hc : q ≤ N) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ 0 ≤ q + e ∧ q + e ≤ N := by
  by_cases he : q = 0
  · exact ⟨1, Or.inl rfl, by omega, by omega⟩
  exact ⟨-1, Or.inr rfl, by omega, by omega⟩

/-- The signed count along a shell that starts at q and adds its odd
bins in increasing order. The parity and every intermediate value are
certified simultaneously. -/
def path (q e : ℤ) (j : ℕ) : ℤ := q + (j % 2 : ℕ) * e

theorem path_range (q e N : ℤ) (hq : 0 ≤ q) (hc : q ≤ N)
    (he : 0 ≤ q+e) (hf : q+e ≤ N) (j : ℕ) :
    0 ≤ path q e j ∧ path q e j ≤ N := by
  unfold path
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · simpa [h] using And.intro hq hc
  simpa [h] using And.intro he hf

theorem path_step (q e : ℤ) (he : e = 1 ∨ e = -1) (j : ℕ) :
    path q e (j+1) - path q e j = 1 ∨ path q e (j+1) - path q e j = -1 := by
  unfold path
  rcases he with he|he <;> rw [he] <;> simp only [mul_one, mul_neg] <;> omega

theorem weighted_shell (s : Finset ℕ) (len : ℕ → ℝ) (hl : ∀ j ∈ s, 0 ≤ len j)
    (q e N : ℤ) (hq : 0 ≤ q) (hc : q ≤ N) (he : 0 ≤ q+e) (hf : q+e ≤ N) :
    0 ≤ (∑ j ∈ s, (path q e j : ℝ)*len j) ∧
    (∑ j ∈ s, (path q e j : ℝ)*len j) ≤ (N : ℝ) * ∑ j ∈ s, len j := by
  constructor
  · apply sum_nonneg
    intro i hi
    exact mul_nonneg (by exact_mod_cast (path_range q e N hq hc he hf i).1) (hl i hi)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (path_range q e N hq hc he hf i).2)
    (hl i hi)

/-- Opposite-side exclusion gives a separation dichotomy for the
centers of two right gaps in the same layer. -/
theorem gap_separation {u v s r K U : ℝ} (h : v-U*r ≤ s) (h' : s ≤ v)
    (hole : ¬(u ≤ s ∧ s ≤ u+K*r)) : v-u ≤ U*r ∨ K*r < v-u := by
  by_cases hl : u ≤ s
  · have hr : ¬s ≤ u+K*r := fun hr => hole ⟨hl,hr⟩
    exact Or.inr (by linarith)
  exact Or.inl (by linarith)

/-- The two subintervals in the packing proof are disjoint even if
the later center is just outside the earlier missing interval. -/
theorem gaps_disjoint {u v r s K : ℝ} (hk : 0 < K) (hs : 0 ≤ s)
    (h : 2*s ≤ r) (hole : ¬(u ≤ v ∧ v ≤ u+K*r)) :
    v + K*s/2 < u + K*r/4 ∨ u + K*r/2 < v + K*s/4 := by
  by_cases hl : u ≤ v
  · have hr : ¬v ≤ u+K*r := fun hh => hole ⟨hl,hh⟩
    have hr' : 0 ≤ r := by linarith
    exact Or.inr (by linarith [mul_nonneg hk.le hr', mul_nonneg hk.le hs])
  exact Or.inl (by linarith [mul_le_mul_of_nonneg_left h hk.le])

/-- The bracketed horizontal gain is the variance of the endpoints. -/
theorem interpolation_variance (s u v t l : ℝ)
    (hc : l*s + (1-l)*v = u) :
    l*(t-s)^2 + (1-l)*(t-v)^2 - (t-u)^2 = (u-s)*(v-u) := by
  rw [← hc]
  ring

end IntegerSteps

/-- Conditional conversion to an amplitude bound on separate test points.
The two polynomial values are nonnegative reals, allowing a zero at either
point. Nothing here postulates a polynomial signing. -/
theorem amplitude_bound {x y n a b dx dy e : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (fx : x ≤ Real.exp a) (fy : y ≤ Real.exp b)
    (tx : 2*a ≤ 1 + dx) (ty : 2*b ≤ 1 - dy)
    (osc : dx - dy ≤ Real.log n + e) :
    x*y ≤ Real.exp (1 + (Real.log n + e)/2) := by
  have ax : 0 ≤ Real.exp a := hx.trans fx
  apply (mul_le_mul fx fy hy ax).trans
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- The ratio of sufficient bounded-shot factors is the fourth power. -/
theorem measurement_rescaling {K B : ℝ} (hk : 0 ≤ K) (hb : K ≤ B) :
    (K^2)^2 ≤ B^4 := by
  rw [← pow_mul]
  exact pow_le_pow_left₀ hk hb 4

end
end PQSP.Circles
