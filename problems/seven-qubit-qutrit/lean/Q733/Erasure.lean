import Q733.Tomography
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

/-! Incidence and spin bounds after erasing two sites.
The spin overlaps, incidence estimates and identities are explicit inputs.
The finite graph counts use arbitrary sets of two-element subsets of Fin 7. -/
namespace Q733.Erasure
noncomputable section
open Finset
set_option maxHeartbeats 900000
abbrev Site := Fin 7
abbrev PairSet := Finset (Finset Site)

/-- The six distinct entries of the spin overlap matrix are nonnegative. -/
theorem response (a b c A B C D E F p v u : ℝ)
    (tr : a+b+c = 0) (unit : a^2+b^2+c^2 = 1)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hd : 0 ≤ D) (he : 0 ≤ E) (hf : 0 ≤ F)
    (mass : A+B+C+2*(D+E+F) = 2*v)
    (parseval : u = 4*(p+a^2*A+b^2*B+c^2*C+2*(a*b*D+a*c*E+b*c*F))) :
    4*(p-v) ≤ u := by
  have f := (Q733.Tomography.eigenvalue_bounds a b c tr unit).2.1
  have d := (Q733.Tomography.eigenvalue_bounds c a b (by linarith) (by linarith)).2.1
  have e := (Q733.Tomography.eigenvalue_bounds b a c (by linarith) (by linarith)).2.1
  linarith only [parseval,mass,ha,hb,hc,mul_nonneg (sq_nonneg a) ha,
    mul_nonneg (sq_nonneg b) hb,mul_nonneg (sq_nonneg c) hc,
    mul_le_mul_of_nonneg_right f hf,mul_le_mul_of_nonneg_right d hd,
    mul_le_mul_of_nonneg_right e he]

def incident (E : PairSet) (i : Site) : PairSet := E.filter fun e => i ∈ e

theorem handshake (E : PairSet) (pairs : ∀ e ∈ E, e.card = 2) :
    ∑ i, (incident E i).card = 2*E.card := by
  calc
    _ = ∑ i : Site, ∑ e ∈ E, if i ∈ e then 1 else 0 := by
      simp [incident, ← sum_filter]
    _ = ∑ e ∈ E, ∑ i : Site, if i ∈ e then 1 else 0 := Finset.sum_comm
    _ = ∑ _e ∈ E, 2 := by
      refine sum_congr rfl fun e he => ?_
      simp [← sum_filter,pairs e he]
    _ = _ := by simp [mul_comm]

theorem count (E : PairSet) (pairs : ∀ e ∈ E, e.card = 2) (d : ℕ)
    (degree : ∀ i, (incident E i).card ≤ d) :
    2*E.card ≤ 7*d := by
  rw [← handshake E pairs]
  have h : ∑ i, (incident E i).card ≤ ∑ _i : Site, d :=
    sum_le_sum (fun i _ => degree i)
  simpa using h

/-- At most ten of the 21 erased pairs can be below or at the threshold.
Only four-edge subsets in any one star are needed in the budget. -/
theorem weak_pairs (E : PairSet) (pairs : ∀ e ∈ E, e.card = 2)
    (u p b : Finset Site → ℝ)
    (low : ∀ e ∈ E, u e ≤ 1/14)
    (bound : ∀ e ∈ E, 4*(p e - b e) ≤ u e)
    (budget : ∀ i, ∀ F ⊆ incident E i, F.card = 4 →
      ∑ e ∈ F, (b e - p e + 1) < 3928458/1000000) :
    (∀ i, (incident E i).card ≤ 3) ∧ E.card ≤ 10 := by
  have degree (i : Site) : (incident E i).card ≤ 3 := by
    by_contra! h
    obtain ⟨F,sub,card⟩ := Finset.exists_subset_card_eq (show 4 ≤ (incident E i).card by omega)
    have q : ∑ _e ∈ F, (55/56 : ℝ) ≤ ∑ e ∈ F, (b e - p e + 1) := by
      refine sum_le_sum fun e he => ?_
      have t : e ∈ E := (mem_filter.mp (sub he)).1
      linarith only [low e t,bound e t]
    simp only [sum_const,card,nsmul_eq_mul,Nat.cast_ofNat] at q
    linarith only [q,budget i F sub card]
  have t := count E pairs 3 degree
  exact ⟨degree,by omega⟩

theorem two_neighbors (E : PairSet) (pairs : ∀ e ∈ E, e.card = 2)
    (degree : ∀ i, (incident E i).card ≤ 2) : 14 ≤ 21-E.card := by
  have t := count E pairs 2 degree
  omega

theorem common_plane (A S₀ S₁ u : ℝ)
    (mass : A+4*(S₀+S₁) ≤ 1) (h : 0 ≤ S₀) (c : u = 3*S₀/2)
    (small : 2*A < 1411/1000) (four : 4*(1-u) ≤ 3+A-3*u+3*S₁) : False := by
  linarith

theorem seven_cycle (s D L : ℝ) (energy : s = 9/5)
    (separations : 7*s ≤ D+4*D+9*D)
    (parallelogram : L = 4*s-D) (deficit : 7-L < 64/100) : False := by
  linarith

theorem two_cycles (s t w d₃ d₄ : ℝ) (energy : s = 9/5)
    (triangle : 3-d₃ = t+w) (schwarz : w ≤ 3*t)
    (square : 4-d₄ ≤ 2*(s-t)+w/2)
    (nonneg : 0 ≤ d₃) (deficit : d₃+d₄ < 64/100) : False := by
  linarith

/-- A linear combination on two lists of moments bounded by one.
The common constant has already been collected. -/
theorem linked {α β : Type} (P : Finset α) (Q : Finset β)
    (p x : α → ℝ) (q y : β → ℝ) (c : ℝ)
    (hx : ∀ i ∈ P, |x i| ≤ 1) (hy : ∀ i ∈ Q, |y i| ≤ 1)
    (forms : 0 ≤ c + ∑ i ∈ P, p i*x i + ∑ i ∈ Q, q i*y i)
    (margin : c + ∑ i ∈ P, |p i| + ∑ i ∈ Q, |q i| < 0) : False := by
  have est {ι : Type} (S : Finset ι) (a b : ι → ℝ)
      (h : ∀ i ∈ S, |b i| ≤ 1) : ∑ i ∈ S, a i*b i ≤ ∑ i ∈ S, |a i| := by
    refine sum_le_sum fun i hi => ?_
    have e := mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg (a i))
    calc
      _ ≤ |a i*b i| := le_abs_self _
      _ = |a i| * |b i| := abs_mul _ _
      _ ≤ _ := by simpa using e
  linarith only [forms,margin,est P p x hx,est Q q y hy]

end
end Q733.Erasure
