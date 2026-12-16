import Q733.Transfer
import Mathlib.Tactic.Linarith

/-! Basic trace and positivity facts for rectangular encoders. All
normalizations here are unscaled: the projector has trace k. -/

namespace Q733.Binary
noncomputable section
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 1400000

variable {k : ℕ}
abbrev Frame (k : ℕ) := Matrix Ket (Fin k) ℂ
abbrev Square (k : ℕ) := Matrix (Fin k) (Fin k) ℂ

def proj (V : Frame k) : Op := V * Vᴴ
def cut (V : Frame k) (A : Op) : Square k := Vᴴ * A * V
def mean (V : Frame k) (A : Op) : ℝ := (trace (cut V A)).re

def detected (V : Frame k) (p : Label) : Prop :=
  ∃ z : ℂ, cut V (W p) = z • (1 : Square k)

def alpha (V : Frame k) (p : Label) : ℝ :=
  Complex.normSq (trace (cut V (W p)))

def beta (V : Frame k) (p : Label) : ℝ :=
  let C := cut V (W p)
  (trace (C * Cᴴ)).re

lemma re_sum {ι : Type} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum Complex.reAddGroupHom f s

lemma mean_sum {ι : Type} (V : Frame k) (s : Finset ι) (f : ι → Op) :
    mean V (∑ i ∈ s, f i) = ∑ i ∈ s, mean V (f i) := by
  simp only [mean,cut,Matrix.mul_sum,Matrix.sum_mul,trace_sum,re_sum]

lemma mean_add (V : Frame k) (X Y : Op) :
    mean V (X+Y) = mean V X + mean V Y := by
  simp only [mean,cut,Matrix.mul_add,Matrix.add_mul,trace_add,Complex.add_re]

lemma mean_sub (V : Frame k) (X Y : Op) :
    mean V (X-Y) = mean V X - mean V Y := by
  simp only [mean,cut,Matrix.mul_sub,Matrix.sub_mul,trace_sub,Complex.sub_re]

lemma mean_smul (V : Frame k) (r : ℕ) (X : Op) :
    mean V ((r:ℂ) • X) = (r:ℝ)*mean V X := by
  simp [mean,cut,Matrix.mul_smul,Matrix.smul_mul,Complex.mul_re]

lemma trace_norm {m n : Type} [Fintype m] [Fintype n] (X : Matrix m n ℂ) :
    0 ≤ (trace (X*Xᴴ)).re := by
  simp only [trace,diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    re_sum,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma coeff_trace (A : Op) (p : Label) : coeff A p = trace ((W p)ᴴ * A) := by
  rw [adj]
  simp only [trace, diag_apply,Matrix.mul_apply,Matrix.transpose_apply,entry,ite_mul,
    zero_mul,Finset.sum_ite_eq',mem_univ,if_true,coeff]

lemma coeff_proj (V : Frame k) (p : Label) :
    coeff (proj V) p = star (trace (cut V (W p))) := by
  rw [coeff_trace,proj,← Matrix.mul_assoc,trace_mul_comm,← trace_conjTranspose]
  simp only [cut,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

lemma mean_weighted (V : Frame k) (p : Label) (w : ℕ) :
    mean V (((w:ℂ)*coeff (proj V) p) • W p) = (w:ℝ)*alpha V p := by
  rw [coeff_proj,mean]
  simp only [cut,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]
  rw [mul_assoc, mul_comm (star _),Complex.star_def,Complex.mul_conj]
  simp [alpha,cut,Complex.mul_re]

lemma sandwich (V U : Frame k) (p : Label) :
    cut V (sand p (proj U)) = (Vᴴ * W p * U) * (Vᴴ * W p * U)ᴴ := by
  change Vᴴ * (W p * (U*Uᴴ) * (W p)ᴴ) * V = _
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma mean_sand (V : Frame k) (p : Label) :
    mean V (sand p (proj V)) = beta V p := by
  rw [mean,sandwich]
  rfl

lemma shadow (V : Frame k) : spinMap (proj V) = proj (W omega * (Vᴴ)ᵀ) := by
  change W omega * (V * Vᴴ)ᵀ * (W omega)ᴴ = _
  simp only [proj,Matrix.transpose_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have h : ((Vᴴ)ᵀ)ᴴ = Vᵀ := by ext i j; simp
  rw [h]

lemma shadow_pos (V : Frame k) (p : Label) :
    0 ≤ mean V (sand p (spinMap (proj V))) := by
  rw [shadow,mean,sandwich]
  exact trace_norm _

lemma shadow_id (V : Frame k) : 0 ≤ mean V (spinMap (proj V)) := by
  have h := shadow_pos V 0
  change 0 ≤ mean V (W 0 * spinMap (proj V) * (W 0)ᴴ) at h
  simpa only [W_zero,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one] using h

variable {V : Frame k}

lemma mean_proj (hV : Vᴴ * V = 1) : mean V (proj V) = k := by
  have h : cut V (proj V) = 1 := by
    rw [cut,proj,← Matrix.mul_assoc,hV,Matrix.one_mul,hV]
  simp [mean,h]

lemma alpha_zero (hV : Vᴴ * V = 1) : alpha V 0 = (k:ℝ)*k := by
  simp [alpha,cut,W_zero,hV]

lemma beta_bound (hV : Vᴴ * V = 1) (p : Label) : beta V p ≤ k := by
  let Q := (1:Op) - proj V
  have hq : Qᴴ = Q := by simp [Q,proj]
  have sq : Q*Q = Q := by
    have pp : proj V * proj V = proj V := by
      unfold proj
      rw [Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,hV,Matrix.one_mul]
    unfold Q
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,pp,Matrix.mul_one,sub_self,sub_zero]
  have hk : 0 ≤ mean V (sand p Q) := by
    have hh : (Vᴴ * W p * Q) * (Vᴴ * W p * Q)ᴴ = cut V (sand p Q) := by
      rw [Matrix.conjTranspose_mul,hq,← Matrix.mul_assoc,Matrix.mul_assoc (Vᴴ * W p) Q Q,sq]
      change _ = Vᴴ * (W p * Q * (W p)ᴴ) * V
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [mean,← hh]
    exact trace_norm _
  have hu : sand p 1 = 1 := by
    change W p * 1 * (W p)ᴴ = _
    rw [Matrix.mul_one,unitary]
  have hm : mean V 1 = (k:ℝ) := by simp [mean,cut,hV]
  rw [show Q = 1 - proj V from rfl,map_sub,hu,mean_sub,hm,mean_sand] at hk
  exact sub_nonneg.mp hk

lemma scalar_mass (h : detected V p) : alpha V p = (k:ℝ)*beta V p := by
  obtain ⟨z,hz⟩ := h
  unfold alpha beta
  rw [hz]
  simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,trace_smul,trace_one,
    Fintype.card_fin,smul_eq_mul,Complex.normSq_mul,Complex.normSq_natCast]
  simp [Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.normSq_apply]
  ring

lemma beta_pos (V : Frame k) (p : Label) : 0 ≤ beta V p := trace_norm _

end
end Q733.Binary
