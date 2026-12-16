import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite residue implications, eigenvalue algebra and the telescoping
prefix calculation for relative tunneling energies. The analytic estimates
for the lattice measures and spectral limits are separate inputs. -/

namespace CenterCycle

variable {G I : Type*} [AddCommGroup G]

/-- The oriented residue difference on a plaquette is closed. -/
theorem plaquette_sum (a b c d : G) :
    (b-a)+(c-b)-(c-d)-(d-a)=0 := by abel

/-- Summing a strip with vanishing horizontal ends gives a common residue. -/
theorem equal_vertical {x y a b : G}
    (h : x-y=a-b) (ha : a=0) (hb : b=0) : x=y := by
  rw [ha,hb,sub_self] at h
  exact sub_eq_zero.mp h

/-- Concatenating two successive lists of visits. -/
theorem adjacent_visits (a b c : G) : (b-a)+(c-b)=c-a := by abel

/-- A nonzero total requires a nonzero component. -/
theorem first_change (J : Finset I) (f : I → G)
    (h : (∑ i ∈ J, f i) ≠ 0) : ∃ i ∈ J, f i ≠ 0 := by
  classical
  by_contra bad
  apply h
  apply Finset.sum_eq_zero
  intro i hi
  exact Classical.byContradiction (fun hn => bad ⟨i,hi,hn⟩)

/-- A nonadjacent total consists of a nonadjacent change or two changes.
This works also for nonprime cyclic groups. -/
theorem two_changes (J : Finset I) (f : I → G) (g : G)
    (h0 : (∑ i ∈ J, f i) ≠ 0)
    (h1 : (∑ i ∈ J, f i) ≠ g)
    (h2 : (∑ i ∈ J, f i) ≠ -g) :
    (∃ i ∈ J, f i ≠ 0 ∧ f i ≠ g ∧ f i ≠ -g) ∨
       ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ f i ≠ 0 ∧ f j ≠ 0 := by
  classical
  obtain ⟨i,hi,fi⟩ := first_change J f h0
  by_cases h : ∃ j ∈ J, j ≠ i ∧ f j ≠ 0
  · obtain ⟨j,hj,ji,fj⟩ := h
    exact Or.inr ⟨i,hi,j,hj,Ne.symm ji,fi,fj⟩
  · have hs : (∑ j ∈ J, f j) = f i := by
      apply Finset.sum_eq_single_of_mem i hi
      intro j hj hji
      exact Classical.byContradiction (fun hn => h ⟨j,hj,hji,hn⟩)
    rw [hs] at h1 h2
    exact Or.inl ⟨i,hi,fi,h1,h2⟩

/-- The two buffers can affect at most four small fractions. -/
theorem buffers {M γ x : ℝ} (hm : 0<M) (hg : 4*γ<1)
    (hx : x ≤ 4*γ*M) : x<M := by
  have h := mul_lt_mul_of_pos_right hg hm
  linarith

/-- Strict surplus of the two-step price for a nonadjacent displacement. -/
theorem price {q k d : ℝ} (hk : 2≤k) (hq : k≤q-2)
    (hd : 0<d) :
    (q-1)*d < k*(q-k)*d := by
  apply mul_lt_mul_of_pos_right _ hd
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hq)]

/-- Two connected components and a target cost leave a strict margin. -/
theorem entropy_margin {d Δ ε θ : ℝ} (hΔ : 0<Δ) (he : 12*ε<Δ)
    (ht : 8*θ<Δ) :
    2*θ-(d+Δ-3*ε) < θ-d-Δ/2 := by linarith

/-- Correlation differences retain their common observation weight. -/
theorem common_weight (b r t δ₁ δ₂ : ℝ) :
    (b*r+δ₁)-(b*r*t+δ₂)=b*r*(1-t)+(δ₁-δ₂) := by ring

/-- The mode-zero subtraction leaves the two equal neighbor entries. -/
theorem subtract_mode (x y a h k : ℝ) :
    (x+2*y*a+h)-(x+2*y+k)=2*y*(a-1)+(h-k) := by ring

/-- Elimination of the unknown neighboring coefficient from two modes. -/
theorem solve_neighbor {x y a b d f h k : ℝ}
    (ha : a=x+y*d+h) (hb : b=x+y*f+k) :
    (a-x)*f-(b-x)*d=h*f-k*d := by rw [ha,hb]; ring

/-- A row-stochastic step preserves the sum of prefix coefficients. -/
theorem prefix_sum {J : Type*} (A : Finset I) (B : Finset J)
    (p : I → ℝ) (K : I → J → ℝ)
    (row : ∀ i ∈ A, ∑ j ∈ B, K i j = 1) :
    (∑ i ∈ A, ∑ j ∈ B, p i*K i j) = ∑ i ∈ A, p i := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_sum, row i hi, mul_one]

/-- The two-sided scalar time sum. -/
theorem time_sum {a t : ℝ} (h : a*(1-t)=t) :
    (1+2*a)*(1-t)=1+t := by linarith

/-- Scaled block comparison for the leading response to a bounded field. -/
theorem mixed_block {g x y : ℝ} :
    g*(2*x*y) ≤ 6*x^2+g^2*y^2/6 := by
  nlinarith [sq_nonneg (6*x-g*y)]

#print axioms plaquette_sum
#print axioms equal_vertical
#print axioms adjacent_visits
#print axioms first_change
#print axioms two_changes
#print axioms buffers
#print axioms price
#print axioms entropy_margin
#print axioms common_weight
#print axioms subtract_mode
#print axioms solve_neighbor
#print axioms prefix_sum
#print axioms time_sum
#print axioms mixed_block

end CenterCycle
