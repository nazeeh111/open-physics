import CQC.Fisher

/-! From a centered quadratic comparison to a distance comparison. The
variables of the real inner product space are amplitudes. An outcome maps
an amplitude S to a vector whose squared norm is its probability. -/

noncomputable section
namespace CQC.RootMetric
open Finset
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem diff (s t : E) : ⟪s+t,s-t⟫_ℝ = ‖s‖^2-‖t‖^2 := by
  rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm s t]
  ring

theorem chord_step (s t : E) :
    (‖s‖-‖t‖)^2 ≤ ⟪s+t,s-t⟫_ℝ ^ 2 / ‖s+t‖^2 := by
  by_cases h : s+t = 0
  · have ht : s = -t := eq_neg_of_add_eq_zero_left h
    simp [ht]
  rw [diff, le_div_iff₀ (pow_pos (norm_pos_iff.mpr h) 2)]
  have hn := pow_le_pow_left₀ (norm_nonneg (s+t)) (norm_add_le s t) 2
  calc
    _ ≤ (‖s‖-‖t‖)^2 * (‖s‖+‖t‖)^2 :=
      mul_le_mul_of_nonneg_left hn (sq_nonneg _)
    _ = _ := by ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- For Hermitian matrices with their real Hilbert--Schmidt structure,
the outcome maps are S ↦ S qᵢ and the representatives are S ↦ S ∘ Qᵢ. -/
structure Readout (ι E F : Type*) [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  out : ι → E →ₗ[ℝ] F
  rep : ι → E → E
  pair : ∀ i s t, ⟪rep i s,t⟫_ℝ = ⟪out i s,out i t⟫_ℝ
  complete : ∀ s t, ∑ i, ⟪out i s,out i t⟫_ℝ = ⟪s,t⟫_ℝ

namespace Readout
variable (Q : Readout ι E F) (R : Readout κ E F)

def squared (s t : E) : ℝ := ∑ i, (‖Q.out i s‖-‖Q.out i t‖)^2

def speed (s t : E) : ℝ :=
  ∑ i, ⟪Q.out i s,Q.out i t⟫_ℝ ^ 2 / ‖Q.out i s‖^2

def charge (s : E) (f : ι → ℝ) : ℝ :=
  ∑ i, ‖Q.out i s‖^2 * (f i)^2

def mean (s : E) (f : ι → ℝ) : ℝ :=
  ∑ i, ‖Q.out i s‖^2 * f i

def vector (s : E) (f : ι → ℝ) : E := ∑ i, f i • Q.rep i s

/-- The dual form of the contraction. The qutrit Gram certificate,
including the identification with the matrix coordinates, is external. -/
def Certificate (a b : ℝ) : Prop :=
  ∀ (s : E) (f : ι → ℝ) (g : κ → ℝ), Q.mean s f = 0 → R.mean s g = 0 →
    ‖Q.vector s f + R.vector s g‖^2 ≤ Q.charge s f/a + R.charge s g/b

theorem chord_le_speed (s t : E) :
    Q.squared s t ≤ Q.speed (s+t) (s-t) := by
  unfold squared speed
  simp only [map_add, map_sub]
  exact sum_le_sum fun i _ => chord_step _ _

theorem score {s t : E} (ho : ⟪s,t⟫_ℝ = 0) {a : ℝ} (ha : 0 < a) :
    ∃ f, Q.mean s f = 0 ∧ Q.charge s f/a = a*Q.speed s t ∧
      ⟪Q.vector s f,t⟫_ℝ = a*Q.speed s t := by
  let f := fun i => a * ⟪Q.out i s,Q.out i t⟫_ℝ / ‖Q.out i s‖^2
  refine ⟨f, ?_, ?_, ?_⟩
  · unfold mean
    calc
      _ = ∑ i, a * ⟪Q.out i s,Q.out i t⟫_ℝ := by
        refine sum_congr rfl fun i _ => ?_
        dsimp [f]
        by_cases h : Q.out i s = 0
        · simp [h]
        field_simp [(norm_ne_zero_iff.mpr h)]
      _ = 0 := by rw [← mul_sum, Q.complete, ho, mul_zero]
  · rw [charge, speed, sum_div, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    dsimp [f]
    by_cases h : Q.out i s = 0
    · simp [h]
    field_simp [ha.ne', norm_ne_zero_iff.mpr h]
    ring
  · rw [vector, sum_inner, speed, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, Q.pair]
    dsimp [f]
    ring

theorem tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : Q.Certificate R a b)
    {s t : E} (ho : ⟪s,t⟫_ℝ = 0) :
    a*Q.speed s t + b*R.speed s t ≤ ‖t‖^2 := by
  obtain ⟨f,hf,hq,hv⟩ := Q.score ho ha
  obtain ⟨g,hg,hr,hw⟩ := R.score ho hb
  have h := hc s f g hf hg
  rw [hq,hr] at h
  have hd := sq_nonneg ‖Q.vector s f + R.vector s g - t‖
  rw [norm_sub_sq_real,inner_add_left,hv,hw] at hd
  linarith

theorem chord {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : Q.Certificate R a b)
    {s t : E} (he : ‖s‖ = ‖t‖) :
    a*Q.squared s t + b*R.squared s t ≤ ‖s-t‖^2 := by
  have ho : ⟪s+t,s-t⟫_ℝ = 0 := by rw [diff,he,sub_self]
  exact (add_le_add (mul_le_mul_of_nonneg_left (Q.chord_le_speed s t) ha.le)
    (mul_le_mul_of_nonneg_left (R.chord_le_speed s t) hb.le)).trans
      (Q.tangent R ha hb hc ho)

end Readout

/-- The two Gram comparisons give the bound for the arithmetic and
geometric means in proportions 5 to 3. V,W are the individual variances.
I,J are the corresponding skew informations. -/
theorem from_grams {V W I J c m f h d e : ℝ}
    (hd : 1 < d) (he : 1 ≤ 3*(d-1)*(e-1))
    (h₀ : f+h = 15*c+9*m)
    (h₁ : ∀ t : ℝ, 0 ≤ 8*t^2*V+24*W+2*t*f)
    (h₂ : 0 ≤ 9*I+9*J-2*h) :
    V+W-3/8*(I+J)+(5*c+3*m)/4 ≤ d*V+e*W := by
  have hbis := h₁ (-3*(d-1))
  have ht : 0 < d-1 := sub_pos.mpr hd
  have hp := mul_le_mul_of_nonneg_right he (show 0 ≤ W by
    have t := h₁ 0
    linarith)
  apply le_of_mul_le_mul_left _ ht
  have hi := mul_le_mul_of_nonneg_left h₂ ht.le
  have hh := congrArg (fun u : ℝ => (d-1)*u) h₀
  dsimp only at hh
  linarith only [hp, hi, hh, hbis]


/-- Scaling the covariance comparison and adding the certified
nonnegative terms for k = 19. The skew term for the sum may be
discarded. The inputs I,J are the separate skew informations. -/
theorem small_skew {r q I J c m : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hI : I ≤ r / 200) (hJ : J ≤ q / 200)
    (hc : 2*(7/10)*(c+2*m) ≤
      11/10*((7/10)^2*r+q) + 199/10*((7/10)^2*I+J)) :
    2/3*(c+2*m) ≤ 4/7*((7/10)^2*r+q) := by
  linarith only [hr,hq,hI,hJ,hc]

/-- Consequence in nats, with separate hypotheses for the crossed
entropy comparison, the variational test and the covariance bound. -/
theorem small_skew_gap {G r q c m E : ℝ} (hq : 0 ≤ q) (hrq : r ≤ 2*q)
    (hc : 2/3*(c+2*m) ≤ 4/7*((7/10)^2*r+q))
    (hE : 2*(5/6*r+1/2*q) -
      ((5/6)^2*r + (1/2)^2*q + 5/6*1/2*(2/3*(c+2*m))) ≤ E)
    (hG : E - r - 107/500*q ≤ 2*G) :
    q / 250 ≤ G := by
  linarith only [hq,hrq,hc,hE,hG]

end CQC.RootMetric
