import Pressure
import Mathlib.Data.Real.Sqrt

/-!
# Cartesian roots on the unit interval

A complex root is specified by its real and imaginary coordinates.
The scale is the larger squared endpoint distance. This file checks
the normalized identities in both orientations and assembles the
product estimate for every finite list, including repeated roots.
-/

noncomputable section
open Finset Real
namespace Alignment

def distanceSq (a b x : ℝ) : ℝ := (x-a)^2+b^2

def high (a b : ℝ) : ℝ := max (distanceSq a b 0) (distanceSq a b 1)

def low (a b : ℝ) : ℝ := min (distanceSq a b 0) (distanceSq a b 1)

def edge (a b : ℝ) : ℝ := √(low a b / high a b)

def modulus (a b x : ℝ) : ℝ := √(distanceSq a b x / high a b)

def beta (a b : ℝ) : ℝ := density (edge a b) (1/high a b)

def leftVote (T a b : ℝ) : ℝ :=
  if distanceSq a b 0 ≤ distanceSq a b 1 then clip T (edge a b) else 0

def rightVote (T a b : ℝ) : ℝ :=
  if distanceSq a b 1 ≤ distanceSq a b 0 then clip T (edge a b) else 0

def endpointMass (n : ℕ) (T : ℝ) (a b : ℕ → ℝ) : ℝ :=
  min (∑ i ∈ range n, leftVote T (a i) (b i)) (∑ i ∈ range n, rightVote T (a i) (b i))

theorem dist_nonneg (a b x : ℝ) : 0 ≤ distanceSq a b x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem high_pos (a b : ℝ) : 0 < high a b := by
  have p := le_max_left (distanceSq a b 0) (distanceSq a b 1)
  have q := le_max_right (distanceSq a b 0) (distanceSq a b 1)
  unfold high distanceSq at *
  linarith only [p,q,sq_nonneg (a-1/2),sq_nonneg b]

theorem edge_sq (a b : ℝ) : edge a b ^ 2 = low a b / high a b :=
  sq_sqrt (div_nonneg (le_min (dist_nonneg _ _ _) (dist_nonneg _ _ _)) (high_pos a b).le)

theorem edge_le (a b : ℝ) : edge a b ≤ 1 :=
  sqrt_le_one.mpr ((div_le_one (high_pos a b)).mpr
    ((min_le_left _ _).trans (le_max_left _ _)))

theorem tie_clip {T : ℝ} (hT : 1 ≤ T) {a b : ℝ}
    (h : distanceSq a b 0 = distanceSq a b 1) : clip T (edge a b) = 0 := by
  have e : low a b = high a b := by unfold low high; rw [h,min_self,max_self]
  have u : exp (-T) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  unfold clip edge
  rw [e,div_self (high_pos a b).ne',sqrt_one,max_eq_left u,log_one,neg_zero]

theorem edge_slope (a b : ℝ) : (1-edge a b)^2 ≤ 1/high a b := by
  have hp := high_pos a b
  have h : (high a b + low a b - 1)^2 ≤ 4 * low a b * high a b := by
    unfold high low
    rcases le_total (distanceSq a b 0) (distanceSq a b 1) with x|x
    · rw [max_eq_right x,min_eq_left x]
      unfold distanceSq
      linarith only [sq_nonneg b]
    · rw [max_eq_left x,min_eq_right x]
      unfold distanceSq
      linarith only [sq_nonneg b]
  have e : 1+edge a b^2-1/high a b = (high a b+low a b-1)/high a b := by
    rw [edge_sq]
    field_simp
  have v : (1+edge a b^2-1/high a b)^2 ≤ (2*edge a b)^2 := by
    rw [e,div_pow,mul_pow,edge_sq]
    apply (div_le_iff₀ (pow_pos hp 2)).mpr
    refine h.trans_eq ?_
    field_simp
    ring
  have u := le_of_sq_le_sq v (mul_nonneg (by norm_num) (sqrt_nonneg _))
  linarith only [u]

theorem interpolation (a b x : ℝ) :
    modulus a b x ^ 2 = (1-x)*(distanceSq a b 0/high a b) +
      x*(distanceSq a b 1/high a b) - (1/high a b)*x*(1-x) := by
  have hp := high_pos a b
  unfold modulus
  rw [sq_sqrt (div_nonneg (dist_nonneg _ _ _) hp.le)]
  field_simp
  unfold distanceSq
  ring

theorem left_metric (a b : ℝ) (h : distanceSq a b 0 ≤ distanceSq a b 1) :
    distanceSq a b 0/high a b = edge a b^2 ∧ distanceSq a b 1/high a b = 1 := by
  have w : distanceSq a b 1 = high a b := (max_eq_right h).symm
  constructor
  · rw [edge_sq,low,min_eq_left h]
  · rw [w,div_self (high_pos a b).ne']

theorem right_metric (a b : ℝ) (h : distanceSq a b 1 ≤ distanceSq a b 0) :
    distanceSq a b 1/high a b = edge a b^2 ∧ distanceSq a b 0/high a b = 1 := by
  have w : distanceSq a b 0 = high a b := (max_eq_left h).symm
  constructor
  · rw [edge_sq,low,min_eq_right h]
  · rw [w,div_self (high_pos a b).ne']

theorem left_input (a b T r : ℝ) :
    Endpoint T r (edge a b) (1/high a b) (modulus a b r) (leftVote T a b) := by
  refine ⟨sqrt_nonneg _,edge_le a b,edge_slope a b,sqrt_nonneg _,?_⟩
  unfold leftVote
  split
  next h =>
    obtain ⟨u,v⟩ := left_metric a b h
    refine Or.inl ⟨rfl,?_⟩
    rw [interpolation,u,v]
    ring
  next h =>
    obtain ⟨u,v⟩ := right_metric a b (le_of_not_ge h)
    refine Or.inr ⟨rfl,?_⟩
    rw [interpolation,u,v]
    ring

theorem right_input (a b T r : ℝ) :
    Endpoint T r (edge a b) (1/high a b) (modulus a b (1-r)) (rightVote T a b) := by
  refine ⟨sqrt_nonneg _,edge_le a b,edge_slope a b,sqrt_nonneg _,?_⟩
  unfold rightVote
  split
  next h =>
    obtain ⟨u,v⟩ := right_metric a b h
    refine Or.inl ⟨rfl,?_⟩
    rw [interpolation,u,v]
    ring
  next h =>
    obtain ⟨u,v⟩ := left_metric a b (le_of_not_ge h)
    refine Or.inr ⟨rfl,?_⟩
    rw [interpolation,u,v]
    ring

/-- Multiplicative form of the pointwise decay inequality. -/
theorem pointwise (n : ℕ) (a b : ℕ → ℝ) {x T : ℝ} (hT : 1 ≤ T)
    (hx : 0 ≤ x) (h1 : x ≤ 1) :
    let r := min x (1-x)
    (∏ i ∈ range n, modulus (a i) (b i) x) ≤
      exp (-((∑ i ∈ range n, beta (a i) (b i))*r)/4 - endpointMass n T a b*taper T r) := by
  dsimp only
  rcases le_total x (1-x) with h|h
  · rw [min_eq_left h]
    exact finite_decay hT hx (by linarith only [h])
      (fun i => edge (a i) (b i)) (fun i => 1/high (a i) (b i))
      (fun i => modulus (a i) (b i) x) (fun i => leftVote T (a i) (b i))
      (fun i _ => left_input _ _ _ _) (min_le_left _ _)
  · rw [min_eq_right h]
    refine finite_decay hT (sub_nonneg.mpr h1) (by linarith only [h])
      (fun i => edge (a i) (b i)) (fun i => 1/high (a i) (b i))
      (fun i => modulus (a i) (b i) x) (fun i => rightVote T (a i) (b i))
      ?_ (min_le_right _ _)
    intro i _
    simpa only [sub_sub_cancel] using right_input (a i) (b i) T (1-x)

end Alignment
