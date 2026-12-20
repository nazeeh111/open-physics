import Q733.Tomography
import Q733.CutWeights
import Q733.Incident

/-! A physical direction and its split weight distribution.
The phase convention is X^a Z^b. Conjugation and squared moduli are
independent of the global phase of a Pauli matrix. -/

namespace Q733.Binary
noncomputable section
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
attribute [local irreducible] doubles symbols

def direction (V : Frame 3) (Z : Square 3) : Op := V * Z * Vᴴ
def response (X : Op) (i : Site) (a b : ℕ) : ℝ :=
  ∑ p, if cell p i = a ∧ wt p = a+b then Complex.normSq (coeff X p) else 0

def overlapReal (X Y : Op) : ℝ := (trace (Xᴴ * Y)).re

lemma overlap_smul (X : Op) (t : ℂ) (p : Label) :
    overlapReal X ((coeff X p * t) • W p) =
      t.re * Complex.normSq (coeff X p) := by
  have h : trace (Xᴴ * W p) = star (coeff X p) := by
    rw [coeff_trace, ← trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  rw [overlapReal,Matrix.mul_smul,trace_smul,h,smul_eq_mul,
    mul_comm (coeff X p),mul_assoc,Complex.star_def,Complex.mul_conj]
  simp [Complex.mul_re]

lemma overlap_expand (X : Op) (L : Op →ₗ[ℂ] Op) (r : Label → ℂ)
    (h : ∀ p, L (W p) = r p • W p) :
    128 * overlapReal X (L X) = ∑ p, (r p).re * Complex.normSq (coeff X p) := by
  have e : (128:ℂ) • L X = ∑ p, (coeff X p * r p) • W p := by
    rw [← map_smul, ← inverse X, map_sum]
    simp only [map_smul,h,smul_smul]
  have t : 128 * overlapReal X (L X) = overlapReal X ((128:ℂ) • L X) := by
    simp [overlapReal,Matrix.mul_smul,Complex.mul_re]
  rw [t,e]
  simp only [overlapReal,Matrix.mul_sum,trace_sum,re_sum]
  exact sum_congr rfl fun p _ => overlap_smul X (r p) p

lemma response_partition (i : Site) (X : Op) (r : ℕ → ℕ → ℂ)
    (h : ∀ p, wt p ≤ 2 → coeff X p = 0) :
    (∑ p, (r (cell p i) (wt p)).re * Complex.normSq (coeff X p)) =
      (r 0 3).re * response X i 0 3 + (r 0 4).re * response X i 0 4 +
      (r 0 5).re * response X i 0 5 + (r 0 6).re * response X i 0 6 +
      (r 1 3).re * response X i 1 2 + (r 1 4).re * response X i 1 3 +
      (r 1 5).re * response X i 1 4 + (r 1 6).re * response X i 1 5 +
      (r 1 7).re * response X i 1 6 := by
  simp only [response, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  have ht : wt p ≤ 6 + cell p i := by
    rw [wt,← Finset.sum_erase_add _ _ (mem_univ i)]
    have h' : ∑ j ∈ (univ.erase i), cell p j ≤ ∑ _j ∈ (univ.erase i), 1 :=
      sum_le_sum (fun j _ => by unfold cell; split <;> decide)
    have u : ∑ _j ∈ (univ.erase i), (1:ℕ) = 6 := by
      simp [Finset.card_erase_of_mem (mem_univ i),Site]
    exact Nat.add_le_add_right (h'.trans_eq u) _
  have he : cell p i ≤ 1 := by unfold cell; split <;> decide
  by_cases l : wt p ≤ 2
  · simp [h p l]
  have hl : 3 ≤ wt p := by omega
  generalize wt p = m at *
  generalize cell p i = a at *
  interval_cases a <;> interval_cases m <;> norm_num

theorem physical_response (i : Site) (X : Op) (L : Op →ₗ[ℂ] Op)
    (r : ℕ → ℕ → ℂ)
    (low : ∀ p, wt p ≤ 2 → coeff X p = 0)
    (eig : ∀ p, L (W p) = r (cell p i) (wt p) • W p) :
    128 * overlapReal X (L X) =
      (r 0 3).re * response X i 0 3 + (r 0 4).re * response X i 0 4 +
      (r 0 5).re * response X i 0 5 + (r 0 6).re * response X i 0 6 +
      (r 1 3).re * response X i 1 2 + (r 1 4).re * response X i 1 3 +
      (r 1 5).re * response X i 1 4 + (r 1 6).re * response X i 1 5 +
      (r 1 7).re * response X i 1 6 := by
  exact (overlap_expand X L (fun p => r (cell p i) (wt p)) eig).trans
    (response_partition i X r low)

variable {V : Frame 3} {Z : Square 3}

lemma direction_coeff (p : Label) :
    coeff (direction V Z) p = trace ((cut V (W p))ᴴ * Z) := by
  rw [coeff_trace,direction,← Matrix.mul_assoc (W p)ᴴ,trace_mul_comm]
  simp only [cut,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma detect_off (hv : Vᴴ * V = 1)
    (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p) (p : Label)
    (lo : wt p ≤ 2) : detected V p := by
  by_cases hz : wt p = 0
  · rw [(wt_zero p).mp hz]
    exact ⟨1, by simp [cut,W_zero,hv]⟩
  exact h p (by omega) lo

lemma direction_low (hv : Vᴴ * V = 1)
    (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p)
    (hz : trace Z = 0) (p : Label) (lo : wt p ≤ 2) :
    coeff (direction V Z) p = 0 := by
  obtain ⟨z,hp⟩ := detect_off hv h p lo
  rw [direction_coeff,hp]
  simp [Matrix.smul_mul,hz]

lemma direction_term (V : Frame 3) (Z : Square 3) (p : Label) :
    overlapReal (direction V Z) (sand p (direction V Z)) =
      (trace (Zᴴ * cut V (W p) * Z * (cut V (W p))ᴴ)).re := by
  change (trace ((V*Z*Vᴴ)ᴴ * (W p * (V*Z*Vᴴ) * (W p)ᴴ))).re = _
  simp only [cut,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [trace_mul_comm V]
  simp only [Matrix.mul_assoc]

def ordinary (V : Frame 3) (S : Finset Label) : ℝ :=
  (∑ p ∈ S, beta V p)/3

lemma direction_detected (S : Finset Label) (h : ∀ p ∈ S, detected V p)
    (hn : trace (Zᴴ * Z) = 1) :
    overlapReal (direction V Z) (conjugations S (direction V Z)) = ordinary V S := by
  have hterm (p : Label) (hp : p ∈ S) :
      overlapReal (direction V Z) (sand p (direction V Z)) = beta V p / 3 := by
    obtain ⟨z,he⟩ := h p hp
    rw [direction_term,beta,he]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
      trace_smul,hn,trace_one,Fintype.card_fin,smul_eq_mul]
    norm_num [Complex.mul_re,Complex.mul_im,Complex.star_def]
    ring
  simp only [conjugations,LinearMap.sum_apply,overlapReal,Matrix.mul_sum,
    trace_sum,re_sum,ordinary]
  refine (sum_congr rfl hterm).trans ?_
  simp only [div_eq_mul_inv,Finset.sum_mul]

lemma direction_self (hv : Vᴴ * V = 1) (hn : trace (Zᴴ * Z) = 1) :
    overlapReal (direction V Z) (direction V Z) = 1 := by
  have e := direction_term V Z 0
  have hi (A : Op) : sand 0 A = A := by
    change W 0 * A * (W 0)ᴴ = A
    simp [W_zero]
  simpa only [hi,cut,W_zero,Matrix.mul_one,hv,Matrix.conjTranspose_one,
    hn,Complex.one_re] using e

end
end Q733.Binary
