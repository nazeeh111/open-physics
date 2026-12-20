import CQC.TailTrace
import CQC.TailGibbs

/-! The two endpoint interpolations and entropy bound for a spectrum
with a prescribed mass off its first two entries. -/

noncomputable section
namespace CQC.Tail
open Finset CQC.Entropy

def charge (e : ℝ) := min (57/20*e) (12/5*e + 9/500)

def line (a b e : ℝ) := (1-e)*a + e*b

structure Endpoints (a b c : ℝ) : Prop where
  zero : a ≤ c
  four : line a b (1/25) + 57/500 ≤ c
  seven : line a b (7/100) + 93/500 ≤ c

theorem small {a b c e : ℝ} (hs : Endpoints a b c) (h : 0 ≤ e)
    (h' : e ≤ 1/25) : line a b e + 57/20*e ≤ c := by
  have h₁ := mul_le_mul_of_nonneg_left hs.zero (sub_nonneg.mpr h')
  have h₂ := mul_le_mul_of_nonneg_left hs.four h
  unfold line at h₂ ⊢
  linarith only [h₁,h₂]

theorem large {a b c e : ℝ} (hs : Endpoints a b c) (h : 1/25 ≤ e)
    (h' : e ≤ 7/100) : line a b e + (12/5*e + 9/500) ≤ c := by
  have h₁ := mul_le_mul_of_nonneg_left hs.four (sub_nonneg.mpr h')
  have h₂ := mul_le_mul_of_nonneg_left hs.seven (sub_nonneg.mpr h)
  unfold line at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem interpolate {a b c e : ℝ} (hs : Endpoints a b c) (h : 0 ≤ e)
    (h' : e ≤ 7/100) : line a b e + charge e ≤ c := by
  rcases le_total e (1/25) with he|he
  · exact (add_le_add le_rfl (min_le_left _ _)).trans (small hs h he)
  · exact (add_le_add le_rfl (min_le_right _ _)).trans (large hs he h')

def first : Finset (Fin 6) := {0,1}

def mass (p : Fin 6 → ℝ) := ∑ i ∈ firstᶜ, p i

theorem mass_nonneg {p : Fin 6 → ℝ} (hp : ∀ i, 0 ≤ p i) : 0 ≤ mass p :=
  sum_nonneg fun i _ => hp i

theorem mass_eq {p : Fin 6 → ℝ} (hm : ∑ i, p i = 1) :
    mass p = 1-p 0-p 1 := by
  have h := mass_compl first hm
  rw [show (∑ i ∈ first, p i) = p 0+p 1 by simp [first]] at h
  unfold mass
  linarith only [h]

theorem pressure_first : pressure first (fun _ => 0) = 1 := by
  unfold pressure partition
  simp only [zero_mul,Real.exp_zero,sum_const,nsmul_eq_mul,mul_one]
  rw [show first.card = 2 by decide]
  norm_num [log2pos.ne']

theorem pressure_rest : pressure firstᶜ (fun _ => 0) = 2 := by
  unfold pressure partition
  simp only [zero_mul,Real.exp_zero,sum_const,nsmul_eq_mul,mul_one]
  rw [show firstᶜ.card = 4 by decide]
  norm_num
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num [mul_div_cancel_right₀ _ log2pos.ne']

theorem entropy_upper {p : Fin 6 → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hm : ∑ i, p i = 1) :
    bits p ≤ binary (mass p) + 1 + mass p := by
  have hs := entropy_groups first (p:=p) (fun _ => 0) hp hm
  simp only [pressure_first,pressure_rest,mul_zero,sum_const_zero,add_zero] at hs
  unfold mass
  linarith only [hs]

theorem low_entropy {e i s a : ℝ} (hs : s ≤ binary e + 1 + e)
    (hi : i ≤ 2*a) (ha : a ≤ 109/1000) (he : e ≤ 7/100) :
    s + i - a < 137/100 + binary e - charge e := by
  have h : charge e ≤ 12/5*e + 9/500 := min_le_right _ _
  linarith only [h,hs,hi,ha,he]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {p t : Fin 6 → ℝ} {i a d c : ℝ}

theorem score_bound (U V : OrthonormalBasis (Fin 6) ℂ E)
    (hp : ∀ j, 0 ≤ p j) (hm : ∑ j, p j = 1)
    (hp' : Antitone p) (ht : Antitone t) :
    bits p + ∑ j, born V U p j * t j ≤
      binary (mass p) + line (pressure first t) (pressure firstᶜ t) (mass p) :=
  (add_le_add (le_refl _) (trace_bound U V hp' ht)).trans (entropy_groups first t hp hm)

theorem spectral_profile (U V : OrthonormalBasis (Fin 6) ℂ E)
    (hp : ∀ j, 0 ≤ p j) (hm : ∑ j, p j = 1)
    (hp' : Antitone p) (ht : Antitone t) (he : mass p ≤ 7/100)
    (hpress : Endpoints (pressure first t) (pressure firstᶜ t) c)
    (hscore : i - a ≤ d + ∑ j, born V U p j * t j)
    (hbox : d + c < 137/100) :
    bits p + i - a < 137/100 + binary (mass p) - charge (mass p) := by
  have hb := score_bound U V hp hm hp' ht
  have hv := interpolate hpress (mass_nonneg hp) he
  linarith only [hb,hv,hscore,hbox]

theorem rank_two (U V : OrthonormalBasis (Fin 6) ℂ E)
    (hp : ∀ j, 0 ≤ p j) (hm : ∑ j, p j = 1)
    (hp' : Antitone p) (ht : Antitone t) (he : mass p = 0)
    (hscore : i - a ≤ d + ∑ j, born V U p j * t j)
    (hbox : d + pressure first t < 137/100) :
    bits p + i - a < 137/100 := by
  have hb := score_bound U V hp hm hp' ht
  rw [he,binary_zero] at hb
  unfold line at hb
  linarith only [hb,hbox,hscore]

end CQC.Tail
