import Cloning.Address
import Mathlib.Tactic.FieldSimp

/-!
# Two assigned address directions

This file treats the common second moment and the projected sum of
squares, the Walsh mean, interpolation, kernel tests, and scalar consequences
of the bound. The hypotheses at the matrix stage are explicit.
-/

namespace Cloning.Directions
noncomputable section

open scoped RealInnerProductSpace
open Cloning.PrivateLabel

variable {I J K D E : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def combine (w : D → ℝ) (x : D → E) := ∑ a, w a • x a

theorem combine_inner (w : D → ℝ) (x : D → E) :
    ‖combine w x‖^2 = ∑ a, ∑ b, (w a*w b) * ⟪x a,x b⟫ := by
  unfold combine
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]

theorem combine_moment (w : K → D → ℝ) (x : D → E) (G : D → D → ℝ)
    (mom : ∀ a b, ∑ k, w k a * w k b = G a b) :
    ∑ k, ‖combine (w k) x‖^2 = pairForm G x x := by
  simp only [combine_inner, pairForm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, mom]

theorem map_combine (P : E →ₗ[ℝ] E) (w : D → ℝ) (x : D → E) :
    P (combine w x) = combine w (P ∘ x) := by
  simp [combine]

theorem signs (v : J → E) (c : J → ℝ)
    (hc : ∀ j, c j ^ 2 = 1) (ho : ∀ j k, j ≠ k → ⟪v j,v k⟫ = 0) :
    ‖combine c v‖^2 = ∑ j, ‖v j‖^2 := by
  classical
  rw [combine_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [← sq, hc, one_mul, real_inner_self_eq_norm_sq]
  · intro k _ hk
    rw [ho j k (Ne.symm hk), mul_zero]
  · exact fun h => (h (Finset.mem_univ j)).elim

def translated (c : J → ℝ) (w : D → ℝ) (x : J → D → E) :=
  combine c (fun j => combine w (x j))

/-- The right terms can be redistributed among shifts differently at
each label provided that their second moment is the same. -/
theorem projected_energy (P : Partition I E) (w : I → K → D → ℝ)
    (c : I → K → J → ℝ) (y : J → D → E) (G : D → D → ℝ)
    (mom : ∀ i a b, ∑ k, w i k a * w i k b = G a b)
    (hc : ∀ i k j, c i k j ^ 2 = 1)
    (ho : ∀ i k j r, j ≠ r →
      ⟪P.op i (combine (w i k) (y j)),P.op i (combine (w i k) (y r))⟫ = 0) :
    ∑ i, ∑ k, ‖P.op i (translated (c i k) (w i k) y)‖^2 =
      ∑ j, pairForm G (y j) (y j) := by
  have one (i : I) (k : K) :
      ‖P.op i (translated (c i k) (w i k) y)‖^2 =
        ∑ j, ‖combine (w i k) (P.op i ∘ y j)‖^2 := by
    unfold translated
    rw [map_combine]
    change ‖combine (c i k) (fun j => P.op i (combine (w i k) (y j)))‖^2 = _
    rw [signs _ _ (hc i k) (ho i k)]
    simp only [map_combine]
  have part (i : I) :
      ∑ k, ∑ j, ‖combine (w i k) (P.op i ∘ y j)‖^2 =
        ∑ j, pairForm G (P.op i ∘ y j) (P.op i ∘ y j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      combine_moment (w i) (P.op i ∘ y j) G (mom i)
  simp_rw [one, part]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => partition_form P G (y j)

theorem square_identity (P : Partition I E) (i : I) (x v : E)
    (h : P.op i x = x) :
    ‖x-P.op i v‖^2 = (‖x‖^2-2*⟪x,v⟫)+‖P.op i v‖^2 := by
  rw [norm_sub_sq_real, ← P.self, h]

theorem common_bound (P : Partition I E) (w : I → K → D → ℝ)
    (c : I → K → J → ℝ) (y : J → D → E) (G : D → D → ℝ) (x : I → K → E)
    (mom : ∀ i a b, ∑ k, w i k a * w i k b = G a b)
    (hc : ∀ i k j, c i k j ^ 2 = 1)
    (ho : ∀ i k j r, j ≠ r →
      ⟪P.op i (combine (w i k) (y j)),P.op i (combine (w i k) (y r))⟫ = 0)
    (hx : ∀ i k, P.op i (x i k) = x i k) :
    0 ≤ (∑ i, ∑ k, (‖x i k‖^2-2*⟪x i k,translated (c i k) (w i k) y⟫))
      + ∑ j, pairForm G (y j) (y j) := by
  rw [← projected_energy P w c y G mom hc ho, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [← square_identity P i _ _ (hx i k)]
  exact sq_nonneg _

/-- Pair the same signs on two possibly different rows. -/
theorem common_signs (c : J → ℝ) (x y : D → J → E)
    (hc : ∀ j, c j ^ 2 = 1)
    (ho : ∀ j k, j ≠ k → ∑ l, ⟪x l j,y l k⟫ = 0) :
    ∑ l, ⟪combine (fun j => c j/2) (x l),combine (fun j => c j/2) (y l)⟫ =
      ∑ j, (1:ℝ)/4 * ∑ l, ⟪x l j,y l j⟫ := by
  classical
  simp only [combine, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single j]
  · rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    nlinarith [hc j]
  · intro k _ hk
    rw [← Finset.mul_sum, ← Finset.mul_sum, ho k j hk, mul_zero, mul_zero]
  · exact fun h => (h (Finset.mem_univ j)).elim

abbrev Slot := Fin 4

def mix (h l : Slot) : Slot := ⟨(h.val ^^^ l.val) % 4, Nat.mod_lt _ (by decide)⟩

def rawSign (i j : Slot) : ℤ := if i=0 ∨ j=0 ∨ i=j then 1 else -1

def character (i j : Slot) : ℝ := rawSign i j

theorem mix_twice : ∀ h l : Slot, mix (mix h l) l = h := by decide

theorem character_sq (i j : Slot) : character i j ^ 2 = 1 := by
  have h : ∀ a b : Slot, rawSign a b ^ 2 = 1 := by decide
  unfold character
  exact_mod_cast h i j

theorem character_prod (h l j : Slot) :
    character h j * character l j = character (mix h l) j := by
  have u : ∀ a b c : Slot, rawSign a c * rawSign b c = rawSign (mix a b) c := by
    decide
  unfold character
  exact_mod_cast u h l j

def translation (l : Slot) : Slot ≃ Slot :=
  ⟨(mix · l), (mix · l), (mix_twice · l), (mix_twice · l)⟩

/-- The fixed left sign in the Walsh change of variables is included
in each row. The two remaining signs depend on the slot and column. -/
def walsh (x : Slot → Slot → E) (h l : Slot) :=
  combine (fun j => character h j * character l j / 2) (x l)

theorem walsh_reindex (x : Slot → Slot → E) (h l : Slot) :
    walsh x (mix h l) l = combine (fun j => character h j/2) (x l) := by
  simp only [walsh, character_prod, mix_twice]

theorem walsh_cost (x y : Slot → Slot → E) (L : Slot → ℝ)
    (ho : ∀ j k, j ≠ k → ∑ l, ⟪x l j,y l k⟫ = 0) :
    (∑ h, ∑ l, L (mix h l) * ⟪walsh x h l,walsh y h l⟫) =
      (∑ h, L h) * (∑ j, (1:ℝ)/4 * ∑ l, ⟪x l j,y l j⟫) := by
  calc
    _ = ∑ l, ∑ h, L h * ⟪combine (fun j => character h j/2) (x l),
          combine (fun j => character h j/2) (y l)⟫ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      symm
      refine Fintype.sum_equiv (translation l) _ _ fun h => ?_
      change _ = L (mix (mix h l) l) * ⟪walsh x (mix h l) l,walsh y (mix h l) l⟫
      rw [mix_twice, walsh_reindex, walsh_reindex]
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.mul_sum, common_signs (character h) x y (character_sq h) ho]

/-- The column-shifted coefficient table can be replaced by its mean. -/
theorem walsh_mean (x y : Slot → Slot → E) (L : Slot → ℝ)
    (ho : ∀ j k, j ≠ k → ∑ l, ⟪x l j,y l k⟫ = 0) :
    (∑ h, ∑ l, L (mix h l) * ⟪walsh x h l,walsh y h l⟫) =
      (∑ h, ∑ l, ((∑ i, L i)/4) * ⟪walsh x h l,walsh y h l⟫) := by
  rw [walsh_cost x y L ho, walsh_cost x y (fun _ => (∑ i, L i)/4) ho]
  simp only [Finset.sum_const, Finset.card_univ, Slot, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem signed_average (x y a : ℝ) (ha : a^2 = 1) :
    ((x+a*y)^2+(x-a*y)^2)/2 = x^2+y^2 := by
  nlinarith [show a^2*y^2=y^2 by rw [ha, one_mul]]

theorem common_rectangle (a b c d : ℝ) :
    (a+b)*(c+d)/2+(a-b)*(c-d)/2 = a*c+b*d := by ring

/-- At a symmetric contact the two coordinates are (1,0) and (1,t/2). -/
theorem separation {t x y : ℝ} (ht : 0 < t) (h : x+y=0)
    (h' : y*(t/2)=0) : x=0 ∧ y=0 := by
  have hy := (mul_eq_zero.mp h').resolve_right (by positivity)
  exact ⟨by linarith,hy⟩

omit [InnerProductSpace ℝ E] in
theorem deletion_estimate {f : E → ℝ} {x r : E} {d δ : ℝ}
    (hδ : 0 ≤ δ) (hrep : f x = f r) (h : δ*‖r‖^2 ≤ f r)
    (hd : d ≤ ‖r‖^2) : δ*d ≤ f x :=
  le_trans (mul_le_mul_of_nonneg_left hd hδ) (hrep.symm ▸ h)

theorem quartic_controls {a b c d e u : ℝ}
    (ha : 0 ≤ a) (he : 0 ≤ e) (hu : 0 ≤ u) (hv : u ≤ 1)
    (hp : 0 ≤ -13*a+48*b-36*c+16*d-3*e)
    (hq : 0 ≤ 13*a-64*b+120*c-64*d+13*e)
    (hr : 0 ≤ -3*a+16*b-36*c+48*d-13*e) :
    0 ≤ a*(4*u-1)*(4*u-2)*(4*u-3)*(4*u-4)/24
       - b*4*u*(4*u-2)*(4*u-3)*(4*u-4)/6
       + c*4*u*(4*u-1)*(4*u-3)*(4*u-4)/4
       - d*4*u*(4*u-1)*(4*u-2)*(4*u-4)/6
       + e*4*u*(4*u-1)*(4*u-2)*(4*u-3)/24 := by
  have h₀ : 0 ≤ 1-u := sub_nonneg.mpr hv
  have h : 0 ≤ (1-u)^4*a +
        u*(1-u)^3*(-13*a+48*b-36*c+16*d-3*e)/3 +
        u^2*(1-u)^2*(13*a-64*b+120*c-64*d+13*e)/3 +
        u^3*(1-u)*(-3*a+16*b-36*c+48*d-13*e)/3 + u^4*e := by
    positivity
  convert h using 1
  ring

theorem lift_gap {R Q t m : ℝ} (ht : 0 < t) (hu : t ≤ 39/100)
    (hm : 0 ≤ m) (hr : 0 ≤ R)
    (h : m/10^6/2 ≤ t*(Q-R)) : m/10^6 ≤ Q := by
  have h₀ : 0 ≤ t*R := mul_nonneg ht.le hr
  apply le_of_mul_le_mul_left _ ht
  nlinarith [mul_le_mul_of_nonneg_right hu hm]

theorem orthogonal_price {N r k t : ℝ} (ht : t ≠ 0)
    (hN : N=(4+2*t^2)*k) (hr : r=(1+2*t)*k) :
    N/t-2*r-((2-t-t^2)/(4*t))*(8*k)=0 := by
  rw [hN,hr]
  field_simp
  ring

theorem uniform_parameters {s : ℝ} (hs : Cloning.Root s) :
    19/50 ≤ 2/s ∧ 2/s ≤ 39/100 ∧
      (2-2/s-(2/s)^2)/(4*(2/s))=4/(s-1) := by
  have h₁ := hs.lo
  have h₂ := hs.hi
  have h₃ := hs.zero
  unfold Cloning.poly at h₃
  have hp : 0 < s := by linarith
  have hp' : 0 < s-1 := by linarith
  refine ⟨(le_div_iff₀ hp).2 (by linarith), (div_le_iff₀ hp).2 (by linarith), ?_⟩
  field_simp
  linarith only [congrArg (fun x : ℝ => s^2*x) h₃]

end
end Cloning.Directions
