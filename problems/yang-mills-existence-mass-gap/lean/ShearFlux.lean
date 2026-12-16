import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
Four-dimensional test-tensor identities for the translation flux.
The pointwise data x,g,h stand for position, the gradient of a cutoff,
and its symmetric Hessian. Only the algebra of the first jets is checked.
No field existence or Ward identities are postulated.
-/
noncomputable section
namespace ShearFlux

abbrev I := Fin 4
abbrev Vec := I → ℂ
abbrev Mat := I → I → ℂ

def Skew (R : Mat) : Prop := ∀ i j, R i j = -R j i

def tri (x : Vec) (R : Mat) (k i j : I) : ℂ :=
  x k * R i j + x i * R j k + x j * R k i

def δ (i j : I) : ℂ := if i = j then 1 else 0

/-- Compactly supported test coefficient for the curl. -/
def K (x g : Vec) (R : Mat) (i j : I) : ℂ :=
  (∑ k, g k * tri x R k i j) / 2

/-- Its row divergence, expanded by the product rule. -/
def divK (x g : Vec) (h R : Mat) (j : I) : ℂ :=
  (∑ i, ∑ k, (h i k * tri x R k i j + g k * tri (δ i) R k i j)) / 2

theorem skewK (x g : Vec) (R : Mat) (hs : Skew R) : Skew (K x g R) := by
  intro i j
  unfold K
  rw [← neg_div, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold tri
  rw [hs i j, hs j k, hs k i]
  ring

theorem tri_flip (x : Vec) (R : Mat) (hs : Skew R) (i j k : I) :
    tri x R i k j = -tri x R k i j := by
  unfold tri
  rw [hs k j, hs j i, hs i k]
  ring

theorem hessian (x : Vec) (h R : Mat) (hh : ∀ i k, h i k = h k i)
    (hs : Skew R) (j : I) :
    ∑ i, ∑ k, h i k * tri x R k i j = 0 := by
  have hneg : (∑ i, ∑ k, h i k * tri x R k i j) =
      -(∑ i, ∑ k, h i k * tri x R k i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hh k i, tri_flip x R hs i j k, mul_neg]
  linear_combination hneg / 2

theorem divergence (x g : Vec) (h R : Mat) (hh : ∀ i k, h i k = h k i)
    (hs : Skew R) (j : I) :
    divK x g h R j = -(∑ i, g i * R i j) := by
  unfold divK
  simp only [Finset.sum_add_distrib, hessian x h R hh hs j, zero_add]
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  simp [tri, δ, Finset.sum_add_distrib, hs j k]
  ring

/-- A derivative D of the column of the shifted tensor is tested only
through its curl. -/
theorem curl (K₀ D : Mat) (hs : Skew K₀) :
    (∑ i, ∑ j, K₀ i j * D i j) =
    (∑ i, ∑ j, K₀ i j * (D i j - D j i)) / 2 := by
  have hswap : (∑ i, ∑ j, K₀ i j * D j i) = -(∑ i, ∑ j, K₀ i j * D i j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i, neg_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, hswap]
  ring

def tr (T : Mat) : ℂ := ∑ i, T i i

def shift (T : Mat) (i j : I) : ℂ := T i j - δ i j * tr T / 3

def area (a b : I) (i j : I) : ℂ := δ i a * δ j b - δ i b * δ j a

theorem skewArea (a b : I) : Skew (area a b) := by
  intro i j
  unfold area
  ring

theorem recover (T : Mat) (j b : I) :
    shift T j b - δ j b * tr (shift T) = T j b := by
  have hd : tr (shift T) = tr T - 4 * (tr T / 3) := by
    simp [shift, δ, tr, Finset.sum_sub_distrib]
  rw [hd]
  unfold shift
  ring

theorem flux (x g : Vec) (h T : Mat) (hh : ∀ i k, h i k = h k i)
    (symm : ∀ i j, T i j = T j i) (b : I) :
    -(∑ a, ∑ j, divK x g h (area a b) j * shift T j a) =
      ∑ i, g i * T i b := by
  have he (a j : I) :
      divK x g h (area a b) j = -(g a * δ j b - g b * δ j a) := by
    rw [divergence x g h _ hh (skewArea a b)]
    simp [area, δ, mul_sub, Finset.sum_sub_distrib, mul_ite, ite_mul]
  have hc (a : I) :
      ∑ j, divK x g h (area a b) j * shift T j a =
      -(g a * shift T b a - g b * shift T a a) := by
    simp only [he]
    simp [δ, sub_mul, neg_mul, Finset.sum_sub_distrib, mul_ite, ite_mul]
  simp only [hc, Finset.sum_neg_distrib, neg_neg, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum]
  have hrecover (i : I) : T i b = shift T b i - δ i b * tr (shift T) := by
    rw [symm i b, ← recover T b i]
    have : δ b i = δ i b := by simp [δ, eq_comm]
    rw [this]
  conv_rhs => arg 2; ext i; rw [hrecover i]
  simp [mul_sub, Finset.sum_sub_distrib, δ, mul_ite, ite_mul, tr]

/-- The scalar sector has a shifted tensor proportional to p ⊗ p.
The momenta are complex Euclidean, allowing Wick-rotated null momenta. -/
theorem scalar (p : Vec) (u v : ℂ) (i j a : I)
    (hv : v = u * ∑ k, p k * p k) :
    let T : Mat := fun k l => u * p k * p l - δ k l * v
    p i * shift T j a - p j * shift T i a = 0 := by
  intro T
  have ht : tr T = -3 * v := by
    simp only [tr, T, δ, if_true, one_mul, Finset.sum_sub_distrib, mul_assoc]
    rw [← Finset.mul_sum, ← hv]
    simp
    ring
  simp only [shift, ht]
  unfold T
  ring

#print axioms skewK
#print axioms tri_flip
#print axioms hessian
#print axioms divergence
#print axioms curl
#print axioms skewArea
#print axioms recover
#print axioms flux
#print axioms scalar

end ShearFlux

