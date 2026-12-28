import Cloning.Increments

/-!
# Keeping projected squares in the two-copy cloning comparison

The inequalities here are conditional on the signed moment identities,
the five moment bounds and the integer expansions in the paper. The finite
expansion and the reduction from the physical channels are checked separately.
-/

namespace Cloning.Retained
noncomputable section
open scoped RealInnerProductSpace
open Cloning.Projection

section Squares
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I : Type*} [Fintype I]

/-- Replacing an old column by a difference removes a nonnegative cost. -/
theorem projected (u v : E) :
    2 * ⟪u,v⟫ - ‖v‖^2 ≤ ‖u‖^2 := by
  have h := sq_nonneg ‖u - v‖
  rw [norm_sub_sq_real] at h
  linarith

theorem projectedSum (u v : I → E) :
    ∑ i, (2 * ⟪u i,v i⟫ - ‖v i‖^2) ≤ ∑ i, ‖u i‖^2 :=
  Finset.sum_le_sum fun i _ => projected (u i) (v i)

/-- If the old residual includes R and the displayed columns, a lower
bound on R may use the retained part of the columns as well. -/
theorem keep {p R T Z : ℝ} (u v : I → E)
    (h₀ : p + 4 * (R + ∑ i, ‖u i‖^2) / 10^8 ≤ T)
    (h₁ : Z ≤ R + ∑ i, (2 * ⟪u i,v i⟫ - ‖v i‖^2)) :
    p + 4 * Z / 10^8 ≤ T := by
  linarith only [h₀, h₁, projectedSum u v]

end Squares

/-- The trial is allowed to be the unknown limiting score. -/
theorem atValue {I : Type*} [Fintype I] (c m f : I → ℝ) (p : ℝ)
    (hf : ∀ i, f i = p * m i) : ∑ i, c i * (f i - p * m i) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [hf i, sub_self, mul_zero]

theorem tangent {a b h z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : 0 < h) (hz : z^2 ≤ a*b/4) :
    z ≤ (h*a+b/h)/4 := by
  have hx : 0 ≤ h*a+b/h := by positivity
  have he : h*a*(b/h) = a*b := by field_simp; ring
  apply le_of_not_gt
  intro hbad
  have hlt := mul_pos (sub_pos.mpr hbad)
      (show 0 < z+(h*a+b/h)/4 by linarith only [hbad,hx])
  nlinarith only [hlt,hz,he,sq_nonneg (h*a-b/h)]

def fee (h : ℝ) (f : Five) (a b : ℝ) : ℝ :=
  f.aa*a + f.ab*((h*a+b/h)/4) + f.ae*(a/4) + f.bb*b + f.bm*(b/2)

def total (h : ℝ) (f : Five) (a b : ℝ) : ℝ :=
  f.d₀*a + f.d₁*b - fee h f a b

def earlier (h a b : ℝ) : ℝ :=
  (derivativeData.d₀*a + derivativeData.d₁*b + fee h derivativeData a b) / 10^60

/-- The signed residual at one of the two trial levels. -/
theorem signed {I : Type*} [Fintype I] (c m w : I → ℝ)
    {a b h : ℝ} (f : Five) (hw : ∀ i, |m i| ≤ w i)
    (hs : ∑ i, |c i| * w i ≤ fee h f a b) :
    total h f a b ≤ f.d₀*a + f.d₁*b + ∑ i, c i*m i := by
  have h₁ : ∑ i, -(c i*m i) ≤ ∑ i, |c i| * w i := by
    apply Finset.sum_le_sum
    intro i _
    refine (neg_le_abs (c i*m i)).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _)
  rw [Finset.sum_neg_distrib] at h₁
  unfold total
  linarith only [h₁,hs]

/-- Affinity before taking absolute values is all that is needed. -/
theorem interpolate {I : Type*} [Fintype I] (c u m : I → ℝ) (p q t : ℝ) :
    ∑ i, (c i + ((1-t)*p+t*q)*u i)*m i =
    (1-t)*(∑ i, (c i+p*u i)*m i) + t*(∑ i, (c i+q*u i)*m i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def net (h D : ℝ) (f : Five) (a b : ℝ) : ℝ :=
  earlier h a b - 4 * total h f a b / D / 10^8

/-- The two mass values suffice for every fixed trial level. -/
theorem twoMasses {h D a b p : ℝ} (f : Five)
    (ha : 7/32 ≤ a) (hab : a ≤ b) (hm : a+b=1/2)
    (h₀ : net h D f (7/32) (9/32) < p)
    (h₁ : net h D f (1/4) (1/4) < p) :
    net h D f a b < p := by
  let x := net h D f 1 0
  let y := net h D f 0 1
  have he (u v : ℝ) : net h D f u v = x*u+y*v := by
    dsimp [x,y,net,earlier,total,fee]
    ring
  rw [he] at h₀ h₁ ⊢
  apply lt_of_le_of_lt (band ha hab hm x y)
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 32), max_lt_iff]
  constructor <;> linarith only [h₀,h₁]

theorem segment {l r x y t : ℝ} (hl : l < x) (hr : r < y)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1-t)*l+t*r < (1-t)*x+t*y := by
  rcases lt_or_eq_of_le ht with h | h
  · exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr hu)) (mul_lt_mul_of_pos_left hr h)
  · subst t
    simpa using hl

/-- An actual affine combination is controlled by the four corners. -/
theorem four {a b p q h D t Z : ℝ} (f g : Five)
    (ha : 7/32 ≤ a) (hab : a ≤ b) (hm : a+b=1/2)
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (h₀ : net h D f (7/32) (9/32) < p) (h₁ : net h D f (1/4) (1/4) < p)
    (h₂ : net h D g (7/32) (9/32) < q) (h₃ : net h D g (1/4) (1/4) < q)
    (hz : ((1-t)*total h f a b+t*total h g a b)/D ≤ Z) :
    earlier h a b - 4 * Z / 10^8 < (1-t)*p+t*q := by
  have H := segment (twoMasses f ha hab hm h₀ h₁)
                     (twoMasses g ha hab hm h₂ h₃) ht hu
  have ht' : earlier h a b -
      4 * (((1-t)*total h f a b+t*total h g a b)/D) / 10^8 =
      (1-t)*net h D f a b+t*net h D g a b := by
    unfold net
    ring
  rw [← ht'] at H
  exact lt_of_le_of_lt
    (sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 4))
      (by norm_num : (0:ℝ) ≤ 10^8)) _) H

theorem located {p q z : ℝ} (h : p < q) (hl : p ≤ z) (hr : z ≤ q) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (1-t)*p+t*q := by
  have hp := sub_pos.mpr h
  refine ⟨(z-p)/(q-p),div_nonneg (sub_nonneg.mpr hl) hp.le, ?_, ?_⟩
  · exact (div_le_one hp).mpr (by linarith only [hr])
  · field_simp
    ring

/- Tables at the two trial values. Every entry uses the same denominator. -/
def denominator : ℝ := 5184000000000000000000000000000000000000000
def threshold : ℝ := 57488966817958473/100000000000000000
def trial : ℝ := 2874448683/1250000000
def tangentPoint : ℝ := 1

def first : Five :=
  ⟨73943688382399901155092502733412111360000000,
   77194296324330023814976031253880504320000000,
   1152790506582286970457641478416532480000000,
   7121179252720184349286939426795008000000000,
   1622450481942541973701212699056640000000000,
   529927092778401619074487382505984000000000,
   1035124422103635112641189110022144000000000⟩

def last : Five :=
  ⟨74830165914901350788489858639805711360000000,
   76966696887779368149765200631129784320000000,
   1298353378719818480904651275390315520000000,
   7928288766348416714880452793010176000000000,
   3595612739712699448175765804126208000000000,
   279467394603725908291478376213504000000000,
   2296024150236674293309299558303744000000000⟩

theorem parameters : 0 < denominator ∧ 0 < tangentPoint ∧
    4 * threshold < trial ∧ trial = Increments.center := by
  norm_num [denominator, tangentPoint, threshold, trial, Increments.center, trialValue]

set_option maxHeartbeats 900000 in
theorem numbers :
    net tangentPoint denominator first (7/32) (9/32) < 4 * threshold ∧
    net tangentPoint denominator first (1/4) (1/4) < 4 * threshold ∧
    net tangentPoint denominator last (7/32) (9/32) < trial ∧
    net tangentPoint denominator last (1/4) (1/4) < trial := by
  norm_num [net, earlier, total, fee, derivativeData, tangentPoint,
    denominator, first, last, threshold, trial]

theorem improvement : 684/10^10 < Increments.point/4 - threshold := by
  have h := Increments.rounded.1
  unfold threshold
  linarith only [h]

theorem startingBand {p : ℝ} (h : p/4 ≤ Increments.point/4) : p ≤ trial := by
  have hh := Increments.rounded.2
  unfold trial
  linarith only [h,hh]

theorem strict {a b p Z : ℝ} (ha : 7/32 ≤ a) (hab : a ≤ b) (hm : a+b=1/2)
    (hp : p ≤ trial)
    (h₀ : p + 4 * Z / 10^8 ≤ earlier tangentPoint a b)
    (h₁ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → p = (1-t)*(4*threshold)+t*trial →
        ((1-t)*total tangentPoint first a b+t*total tangentPoint last a b) /
          denominator ≤ Z) :
    p/4 < threshold := by
  apply lt_of_not_ge
  intro h
  obtain ⟨t,ht,hu,he⟩ :=
    located parameters.2.2.1 (by linarith only [h] : 4*threshold ≤ p) hp
  obtain ⟨h₂,h₃,h₄,h₅⟩ := numbers
  have hh := four first last ha hab hm ht hu h₂ h₃ h₄ h₅ (h₁ t ht hu he)
  rw [← he] at hh
  linarith only [hh,h₀]

def atRow {I : Type*} [Fintype I] (f : Five) (a b : ℝ) (c m : I → ℝ) : ℝ :=
  f.d₀*a + f.d₁*b + ∑ i, c i*m i

/-- Use the two signed coefficient lists on one common list of moments.
The last hypothesis is the input from the word expansion. -/
theorem assembled {I K V : Type*} [Fintype I] [Fintype K]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : K → V) (c d m w : I → ℝ) {a b p R : ℝ}
    (ha : 7/32 ≤ a) (hab : a ≤ b) (hm : a+b=1/2)
    (hp : p/4 ≤ Increments.point/4)
    (hw : ∀ i, |m i| ≤ w i)
    (hc : ∑ i, |c i| * w i ≤ fee tangentPoint first a b)
    (hd : ∑ i, |d i| * w i ≤ fee tangentPoint last a b)
    (h₀ : p + 4 * (R + ∑ i, ‖u i‖^2) / 10^8 ≤ earlier tangentPoint a b)
    (h₁ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → p = (1-t)*(4*threshold)+t*trial →
        ((1-t)*atRow first a b c m+t*atRow last a b d m) / denominator ≤
          R + ∑ i, (2 * ⟪u i,v i⟫ - ‖v i‖^2)) :
    p/4 < threshold := by
  apply strict ha hab hm (startingBand hp) (keep u v h₀ (le_refl _))
  intro t ht hu he
  have h₂ : total tangentPoint first a b ≤ atRow first a b c m :=
    signed c m w first hw hc
  have h₃ : total tangentPoint last a b ≤ atRow last a b d m :=
    signed d m w last hw hd
  apply le_trans _ (h₁ t ht hu he)
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hu))
      (mul_le_mul_of_nonneg_left h₃ ht)) parameters.1.le

end
end Cloning.Retained
