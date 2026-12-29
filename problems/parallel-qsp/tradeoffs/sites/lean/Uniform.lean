import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# A transfer bound independent of the number of slots

The inputs are the two ordered profiles, a signed difference D and an
initial solution u of the equal-profile-scale problem. Given the solution's
cost, range and size bounds, the last theorem gives a second pair of
zero-sum integer transfers for a nearby smaller scale c. This file proves
the rounding and the correction. The production of the initial solution
and the reduction from polynomials are separate analytical arguments.
-/

open Finset
namespace ManySites.Transfer
noncomputable section

variable {k : ℕ}

/-- A size-m set of largest entries, with ties resolved arbitrarily. -/
theorem top_set (f : Fin k → ℝ) (m : ℕ) (hm : m ≤ k) :
    ∃ S : Finset (Fin k), S.card = m ∧
      ∀ i ∈ S, ∀ j ∉ S, f j ≤ f i := by
  have hne : (univ.powersetCard m : Finset (Finset (Fin k))).Nonempty := by
    apply powersetCard_nonempty.mpr
    simpa using hm
  obtain ⟨S, hS, hmax⟩ := exists_max_image _ (fun s => ∑ i ∈ s, f i) hne
  have hcard := (mem_powersetCard.mp hS).2
  refine ⟨S, hcard, ?_⟩
  intro i hi j hj
  have hrem : j ∉ S.erase i := fun h => hj (mem_erase.mp h).2
  have hT : insert j (S.erase i) ∈ univ.powersetCard m := by
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _, ?_⟩
    rw [card_insert_of_not_mem hrem, card_erase_of_mem hi, ← hcard]
    exact Nat.sub_add_cancel (card_pos.mpr ⟨i, hi⟩)
  have h := hmax _ hT
  rw [sum_insert hrem, ← add_sum_erase S f hi] at h
  exact le_of_add_le_add_right h

/-- Put the rounding errors in a common unit interval. -/
theorem cut_error (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (S : Finset (Fin k)) (ht : ∀ i ∈ S, ∀ j ∉ S, f j ≤ f i) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      ∀ i, r-1 ≤ f i - (if i ∈ S then 1 else 0) ∧
           f i - (if i ∈ S then 1 else 0) ≤ r := by
  by_cases hS : S.Nonempty
  · obtain ⟨a, ha, hmin⟩ := exists_min_image S f hS
    refine ⟨f a, (hf a).1, (hf a).2, ?_⟩
    intro i
    by_cases hi : i ∈ S
    · rw [if_pos hi]
      exact ⟨sub_le_sub_right (hmin i hi) _, by linarith [(hf i).2, (hf a).1]⟩
    · rw [if_neg hi, sub_zero]
      exact ⟨by linarith [(hf a).2,(hf i).1], ht a ha i hi⟩
  · refine ⟨1,zero_le_one,le_rfl,?_⟩
    intro i
    have hi : i ∉ S := fun h => hS ⟨i,h⟩
    rw [if_neg hi, sub_zero, sub_self]
    exact hf i

/-- A zero-mean error vector supported on a unit interval costs at most k/4. -/
theorem positive_mass (e : Fin k → ℝ) (he : ∑ i, e i = 0)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hrange : ∀ i, r-1 ≤ e i ∧ e i ≤ r) :
    ∑ i, max (e i) 0 ≤ (k : ℝ) / 4 := by
  have step (i : Fin k) : max (e i) 0 ≤ r * (e i + (1-r)) := by
    apply max_le
    · nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr (hrange i).2)]
    · exact mul_nonneg hr (by linarith [(hrange i).1])
  apply le_trans (sum_le_sum fun i _ => step i)
  rw [← mul_sum, sum_add_distrib, he, zero_add, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg (r-1/2))]

/-- Largest-remainder rounding with conservation, entry and total error bounds. -/
theorem round_zero_sum (A : Fin k → ℝ) (hA : ∑ i, A i = 0) :
    ∃ z : Fin k → ℤ, ∑ i, z i = 0 ∧
      (∀ i, |A i - z i| ≤ 1) ∧
      (∑ i, max (A i - z i) 0) ≤ (k : ℝ) / 4 := by
  let f := fun i => A i - (⌊A i⌋ : ℝ)
  have hf (i : Fin k) : 0 ≤ f i ∧ f i ≤ 1 := by
    dsimp only [f]
    exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (A i)]⟩
  let t : ℤ := -(∑ i, ⌊A i⌋)
  have hsum : (∑ i, f i) = (t : ℝ) := by
    dsimp only [f,t]
    rw [sum_sub_distrib,hA,zero_sub,Int.cast_neg,Int.cast_sum]
  have ht : 0 ≤ t := by
    apply (Int.cast_nonneg (R:=ℝ)).mp
    rw [← hsum]
    exact sum_nonneg fun i _ => (hf i).1
  have hmk : t.toNat ≤ k := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ht, ← hsum]
    have hle := sum_le_sum (s:=univ) fun i _ => (hf i).2
    simpa using hle
  obtain ⟨S,hcard,hS⟩ := top_set f _ hmk
  obtain ⟨r,hr,hr',hb⟩ := cut_error f hf S hS
  let z : Fin k → ℤ := fun i => ⌊A i⌋ + if i ∈ S then 1 else 0
  have hz : ∑ i, z i = 0 := by
    dsimp only [z]
    rw [sum_add_distrib, sum_ite_mem univ S (fun _ => (1 : ℤ)), univ_inter,
      sum_const, nsmul_eq_mul, mul_one, hcard, Int.toNat_of_nonneg ht]
    exact add_neg_cancel _
  let e := fun i => A i - (z i : ℝ)
  have hzero : ∑ i, e i = 0 := by
    dsimp only [e]
    rw [sum_sub_distrib,hA,← Int.cast_sum,hz,Int.cast_zero,sub_zero]
  have hbounds (i : Fin k) : r-1 ≤ e i ∧ e i ≤ r := by
    have h := hb i
    dsimp only [e,z]
    rw [Int.cast_add,← sub_sub]
    by_cases hmem : i ∈ S <;> simpa [f,hmem] using h
  refine ⟨z,hz,?_,positive_mass e hzero r hr hr' hbounds⟩
  intro i
  change |e i| ≤ 1
  rw [abs_le]
  have h := hbounds i
  constructor <;> linarith


/-- Align the two lists by a zero-sum real change at no greater cost than
the larger of their two sums. -/
theorem real_alignment (hk : 0 < k) (U V : Fin k → ℝ)
    (hU : ∀ i, 0 ≤ U i ∧ U i ≤ 1) (hV : ∀ i, 0 ≤ V i ∧ V i ≤ 1) :
    ∃ R : Fin k → ℝ, ∑ i, R i = 0 ∧ (∀ i, |R i| ≤ 2) ∧
      (∑ i, max (R i + U i) (V i)) = max (∑ i, U i) (∑ i, V i) := by
  have kp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let t : ℝ := ((∑ i,U i) - ∑ i,V i) / k
  have ht : (k : ℝ)*t = (∑ i,U i) - ∑ i,V i :=
    mul_div_cancel₀ _ kp.ne'
  have hsum (X : Fin k → ℝ) (hX : ∀ i, 0 ≤ X i ∧ X i ≤ 1) :
      0 ≤ ∑ i, X i ∧ ∑ i, X i ≤ (k : ℝ) := by
    constructor
    · exact sum_nonneg fun i _ => (hX i).1
    · have h := sum_le_sum (s:=univ) fun i _ => (hX i).2
      simpa using h
  have hlow : -1 ≤ t := by
    by_contra! hn
    linarith [hsum U hU,hsum V hV,mul_lt_mul_of_pos_left hn kp]
  have hhigh : t ≤ 1 := by
    by_contra! hn
    linarith [hsum U hU,hsum V hV,mul_lt_mul_of_pos_left hn kp]
  refine ⟨fun i => V i - U i + t, ?_, ?_, ?_⟩
  · rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,ht]
    ring
  · intro i
    change |V i - U i + t| ≤ 2
    rw [abs_le]
    constructor <;> linarith [hU i,hV i]
  · by_cases h : 0 ≤ t
    · have hh (i : Fin k) : max (V i - U i + t + U i) (V i) = V i + t := by
        rw [max_eq_left (by linarith)]
        ring
      simp_rw [hh]
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        ht,max_eq_left (by linarith [mul_nonneg kp.le h])]
      ring
    · have hh (i : Fin k) : max (V i - U i + t + U i) (V i) = V i :=
        max_eq_right (by linarith)
      simp_rw [hh]
      have hn : t ≤ 0 := by linarith
      have hm := mul_nonpos_of_nonneg_of_nonpos kp.le hn
      exact (max_eq_right (by linarith)).symm

/-- Interpolate one maximum, charging only the positive part of the rounding error. -/
theorem shifted_max (r w u v δ e : ℝ) (hu : 0 ≤ u)
    (hd : 0 ≤ δ) (hd' : 24 * δ ≤ 1) :
    max ((1-24*δ)*r + (24*δ)*w + δ*e + (1-δ)*u) v ≤
      (1-24*δ)*max (r+u) v + (24*δ)*max (w+u) v + δ*max e 0 := by
  have h₁ := sub_nonneg.mpr hd'
  have h₂ : 0 ≤ 24*δ := by positivity
  apply max_le
  · calc
      _ ≤ (1-24*δ)*(r+u) + (24*δ)*(w+u) + δ*e := by
        linarith only [mul_nonneg hd hu]
      _ ≤ _ := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h₁)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) h₂))
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hd)
  · calc
      v = (1-24*δ)*v + (24*δ)*v + δ*0 := by ring
      _ ≤ _ := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) h₁)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) h₂))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hd)

/-- It is enough to pay k/4 for the rounding errors under h ≥ 2k/9. -/
theorem absorb {n h B δ : ℝ}
    (hn : 0 ≤ n) (hn' : 2*n ≤ 9*h)
    (hb : 13*h/8 ≤ B) (hd : 0 ≤ δ) :
    (1-24*δ)*B + (24*δ)*(3*h/2) + δ*(n/4) ≤ (1-δ)*B := by
  have help : n/4+36*h ≤ 23*B := by linarith
  linarith only [mul_le_mul_of_nonneg_left help hd]


/-- Correct a Hall solution by a uniformly bounded pair of integer transfers.
The ordered profiles U and V may already have been permuted. -/
theorem correct_nearby_scale (hk : 0 < k)
    (D U V : Fin k → ℝ) (u : Fin k → ℤ) (s c h B : ℝ)
    (hD : ∑ i,D i = 0) (hu : ∑ i,u i = 0)
    (hu' : ∀ i, |u i| ≤ 12)
    (hU : ∀ i, 0 ≤ U i ∧ U i ≤ 1) (hV : ∀ i, 0 ≤ V i ∧ V i ≤ 1)
    (hU' : ∑ i,U i ≤ 3*h/2) (hV' : ∑ i,V i ≤ 3*h/2)
    (hn : 2*(k : ℝ) ≤ 9*h) (hb : 13*h/8 ≤ B)
    (hc : 23/24 ≤ c) (hc' : c ≤ 1)
    (hR : ∀ i, |D i + s * u i| ≤ 2)
    (hcost : (∑ i, max (D i + s * u i + U i) (V i)) ≤ B) :
    ∃ ξ v : Fin k → ℤ, ∑ i, ξ i = 0 ∧ ∑ i, v i = 0 ∧
      (∀ i, |ξ i| ≤ 97 ∧ |v i| ≤ 109) ∧
      (∑ i, max (D i - (1+s-c) * ξ i + s * v i + c*U i) (V i)) ≤ c*B := by
  obtain ⟨W, hw, hw', hwcost⟩ := real_alignment hk U V hU hV
  let R : Fin k → ℝ := fun i => D i + s * u i
  have hr : ∑ i, R i = 0 := by
    dsimp only [R]
    rw [sum_add_distrib, ← mul_sum, hD, ← Int.cast_sum, hu, Int.cast_zero]
    ring
  let A : Fin k → ℝ := fun i => 24 * (R i - W i)
  have ha : ∑ i,A i = 0 := by
    dsimp only [A]
    rw [← mul_sum, sum_sub_distrib, hr, hw]
    ring
  obtain ⟨ξ,hξ,hξ',herr⟩ := round_zero_sum A ha
  let v : Fin k → ℤ := fun i => u i + ξ i
  have hv : ∑ i,v i = 0 := by
    dsimp only [v]
    rw [sum_add_distrib,hu,hξ,add_zero]
  refine ⟨ξ,v,hξ,hv,?_,?_⟩
  · intro i
    have hi := abs_le.mp (hξ' i)
    have hl : |(ξ i : ℝ)| ≤ 97 := by
      have hh : |R i| ≤ 2 := hR i
      dsimp only [A] at hi
      rw [abs_le]
      constructor <;> linarith only [hi, abs_le.mp hh,abs_le.mp (hw' i)]
    have hzi : |ξ i| ≤ 97 := by exact_mod_cast hl
    refine ⟨hzi, ?_⟩
    exact (abs_add_le _ _).trans (show |u i| + |ξ i| ≤ 109 by linarith [hu' i])
  · let δ := 1-c
    have hd : 0 ≤ δ := sub_nonneg.mpr hc'
    have hd' : 24*δ ≤ 1 := by dsimp only [δ]; linarith
    have h1 := sub_nonneg.mpr hd'
    have h2 : 0 ≤ 24*δ := by positivity
    have line (i : Fin k) :
        max (D i - (1+s-c) * ξ i + s * v i + c*U i) (V i) ≤
        (1-24*δ)*max (R i+U i) (V i)+(24*δ)*max (W i+U i) (V i)
          +δ*max (A i-ξ i) 0 := by
      have eq : D i - (1+s-c) * ξ i + s * v i + c*U i =
          (1-24*δ)*R i + (24*δ)*W i + δ*(A i-ξ i)+(1-δ)*U i := by
        dsimp only [v,A,R,δ]
        rw [Int.cast_add]
        ring
      rw [eq]
      exact shifted_max _ _ _ _ _ _ (hU i).1 hd hd'
    apply le_trans (sum_le_sum fun i _ => line i)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    have hwle := hwcost.le.trans (max_le hU' hV')
    have bound := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hcost h1)
        (mul_le_mul_of_nonneg_left hwle h2))
      (mul_le_mul_of_nonneg_left herr hd)
    apply le_trans bound
    have hfinal := absorb (Nat.cast_nonneg k) hn hb hd
    rwa [show 1-δ = c by dsimp only [δ]; ring] at hfinal

#print axioms top_set
#print axioms cut_error
#print axioms positive_mass
#print axioms round_zero_sum
#print axioms real_alignment
#print axioms shifted_max
#print axioms absorb
#print axioms correct_nearby_scale

/-- Two periodic distance tests at opposite phases imply a lower bound
regardless of the permutations and integer transfers. Here U and V
are already permuted and the phase identity is the input. -/
theorem opposite_tests (s : ℝ) (R U V : Fin k → ℝ) (f g : ℝ → ℝ)
    (hR : ∑ i,R i = 0)
    (hlip : ∀ x y, f x - f y ≤ |x-y|)
    (hopposite : ∀ i, f (R i + U i) = s/2 - g (U i)) :
    (k : ℝ)*s/4 + ((∑ i,(U i - g (U i))) + (∑ i,(V i - f (V i))))/2 ≤
      ∑ i, max (R i + U i) (V i) := by
  have line (i : Fin k) :
      s/2 + (U i - g (U i)) + (V i - f (V i)) + R i ≤
        2 * max (R i + U i) (V i) := by
    have h := hlip (R i+U i) (V i)
    rw [hopposite i] at h
    rcases le_total (V i) (R i+U i) with hle|hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
      rw [max_eq_left hle]
      linarith only [h]
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
      rw [max_eq_right hle]
      linarith only [h]
  have h := sum_le_sum (s:=univ) fun i _ => line i
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,hR,← mul_sum] at h
  linarith only [h]

/-- The mean of the two displaced quadratic terms in the lower example. -/
theorem two_heights (w ε x : ℝ) :
    let Q := fun t : ℝ => (1+3*(4/7:ℝ))*t - 2*t^2 - 2*(4/7:ℝ)^2
    (4/7:ℝ)/4 +
      (Q (19/28+(w+ε)*x) + Q (19/28+(w-ε)*x))/2 =
        23/56 - 2*(w^2+ε^2)*x^2 := by
  dsimp only
  ring

#print axioms opposite_tests
#print axioms two_heights

end
end ManySites.Transfer
