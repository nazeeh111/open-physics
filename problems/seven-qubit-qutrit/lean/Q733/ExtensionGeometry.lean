import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Intersections in the four-dimensional parent and estimates of the lost mass
from the two outcome probability vectors of a Pauli measurement. -/
namespace Q733.ExtensionGeometry
open Module
noncomputable section
set_option maxHeartbeats 850000

abbrev Plane := Submodule ℂ (Fin 4 → ℂ)

theorem hit (S : Plane) (hs : 3 ≤ finrank ℂ S) (a b : Fin 4) :
    ∃ x ∈ S, x ≠ 0 ∧ x a = 0 ∧ x b = 0 := by
  let f : S →ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun x => (x.val a,x.val b)
      map_add' := by intro x y; rfl
      map_smul' := by intro t x; rfl }
  have h : LinearMap.ker f ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa using (show 2 < finrank ℂ S from hs)
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  change (x.val a,x.val b) = ((0,0) : ℂ × ℂ) at hx
  exact ⟨x.val,x.property,fun h => hn (Subtype.ext h),
    congrArg Prod.fst hx,congrArg Prod.snd hx⟩

def value (a b c d : ℝ) (x : Fin 4 → ℂ) :=
  a * Complex.normSq (x 0) + b * Complex.normSq (x 1) +
  c * Complex.normSq (x 2) + d * Complex.normSq (x 3)

def amount (x : Fin 4 → ℂ) :=
  Complex.normSq (x 0) + Complex.normSq (x 1) +
  Complex.normSq (x 2) + Complex.normSq (x 3)

lemma positive {x : Fin 4 → ℂ} (hx : x ≠ 0) : 0 < amount x := by
  have h : ∃ i : Fin 4, x i ≠ 0 := by
    by_contra! ko
    exact hx (funext ko)
  obtain ⟨i,hi⟩ := h
  have p := Complex.normSq_pos.mpr hi
  unfold amount
  fin_cases i <;> linarith! only [p, Complex.normSq_nonneg (x 0),
    Complex.normSq_nonneg (x 1),Complex.normSq_nonneg (x 2),Complex.normSq_nonneg (x 3)]

theorem separation (S : Plane) (hs : 3 ≤ finrank ℂ S) (a b c d : ℝ)
    (hab : b ≤ a) (hcd : d ≤ c) :
    (∃ x ∈ S, x ≠ 0 ∧ b * amount x ≤ value a b c d x) ∧
    (∃ x ∈ S, x ≠ 0 ∧ value a b c d x ≤ c * amount x) := by
  constructor
  · obtain ⟨x,hx,h,ha,hb⟩ := hit S hs 2 3
    refine ⟨x,hx,h,?_⟩
    simp only [amount,value,ha,hb,map_zero,mul_zero,add_zero]
    linarith only [mul_le_mul_of_nonneg_right hab (Complex.normSq_nonneg (x 0))]
  · obtain ⟨x,hx,h,ha,hb⟩ := hit S hs 0 1
    refine ⟨x,hx,h,?_⟩
    simp only [amount,value,ha,hb,map_zero,mul_zero,zero_add]
    linarith only [mul_le_mul_of_nonneg_right hcd (Complex.normSq_nonneg (x 3))]

theorem no_scalar (S : Plane) (hs : 3 ≤ finrank ℂ S) (a b c d z : ℝ)
    (hab : b ≤ a) (hcd : d ≤ c) (hbc : c < b)
    (h : ∀ x ∈ S, value a b c d x = z * amount x) : False := by
  obtain ⟨⟨x,hx,xz,p⟩,⟨y,hy,yz,q⟩⟩ := separation S hs a b c d hab hcd
  rw [h x hx] at p
  rw [h y hy] at q
  have p' := le_of_mul_le_mul_right p (positive xz)
  have q' := le_of_mul_le_mul_right q (positive yz)
  exact (not_le_of_gt hbc) (p'.trans q')

lemma affinity (a b c d : ℝ) (ha : a^2 + b^2 = 1) (hc : c^2 + d^2 = 1) :
    (a*c+b*d)^2 + (a^2-c^2)^2 ≤ 1 := by
  have h : (a*d+b*c)^2 ≤ 1 := by
    linarith only [sq_nonneg (a*c-b*d),congrArg₂ (· * ·) ha hc]
  have e : a^2-c^2 = (a*d-b*c)*(a*d+b*c) := by
    linarith only [congrArg (fun t => t*c^2) ha,congrArg (fun t => t*a^2) hc]
  rw [e,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (a*d-b*c)),
    congrArg₂ (· * ·) ha hc]

lemma two_directions (a b c d x y : ℝ) (ha : a^2+b^2 = 1) (hc : c^2+d^2 = 1)
    (hx : x^2+y^2 = 1) (nonneg : 0 ≤ a*c+b*d) :
    (a*x+b*y)^2 + (c*x+d*y)^2 ≤ 1+(a*c+b*d) := by
  let u := a*x+b*y
  let v := c*x+d*y
  let p := a*u+c*v
  let q := b*u+d*v
  have small : (u^2+v^2)^2 ≤ p^2+q^2 := by
    have he : u^2+v^2 = x*p+y*q := by dsimp [p,q,u,v]; ring
    rw [he]
    linarith only [sq_nonneg (x*q-y*p),congrArg (fun t => t*(p^2+q^2)) hx]
  have big : p^2+q^2 ≤ (1+(a*c+b*d))*(u^2+v^2) := by
    dsimp only [p,q]
    linarith only [mul_nonneg nonneg (sq_nonneg (u-v)),
      congrArg (fun t => t*u^2) ha,congrArg (fun t => t*v^2) hc]
  change u^2+v^2 ≤ _
  by_contra! h
  have pos : 0 < u^2+v^2 := by linarith
  linarith only [small,big,mul_lt_mul_of_pos_right h pos]

theorem loss (a b c d x y δ : ℝ) (ha : a^2+b^2 = 1) (hc : c^2+d^2 = 1)
    (hx : x^2+y^2 = 1) (nonneg : 0 ≤ a*c+b*d)
    (gap : 651/1000 < a^2-c^2)
    (overlap : 3*(1-δ) ≤ 1+(a*x+b*y)^2+(c*x+d*y)^2) :
    803/10000 < δ := by
  have s := two_directions a b c d x y ha hc hx nonneg
  have e := affinity a b c d ha hc
  have g : (651/1000:ℝ)^2 < (a^2-c^2)^2 := by nlinarith only [gap]
  by_contra! h
  have t : (7591/10000:ℝ) ≤ a*c+b*d := by linarith
  nlinarith only [t,e,g]

end
end Q733.ExtensionGeometry
