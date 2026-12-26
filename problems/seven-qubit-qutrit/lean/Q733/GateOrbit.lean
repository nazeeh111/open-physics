import Q733.Physical
import Mathlib.Tactic.NormNum

/-! Squared norm of the third tensor power of the code projector.
For a finite average it suffices to pick distinct entries representing
the classes. The finite case enumeration supplies the choice of entries. -/
namespace Q733.GateOrbit
noncomputable section
open Matrix Finset Q733.Binary
open scoped Matrix
set_option maxHeartbeats 1400000
abbrev Entry := Ket × Ket
def entryAt (V : Frame 3) (a : Entry) : ℂ := (proj V) a.1 a.2

theorem projector_mass (V : Frame 3) (hv : Vᴴ * V = 1) :
    ∑ x, Complex.normSq (entryAt V x) = 3 := by
  have p : proj V * (proj V)ᴴ = proj V := by
    simp only [proj, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hv, Matrix.one_mul]
  calc
    _ = (trace (proj V * (proj V)ᴴ)).re := by
      simp only [entryAt,Fintype.sum_prod_type,trace,diag_apply,re_sum,
        Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
        Complex.mul_conj,Complex.ofReal_re]
    _ = 3 := by rw [p,proj,trace_mul_comm,hv]; simp

variable {ι κ σ : Type*}

def cube (f : κ → ℂ) (x : κ × κ × κ) : ℂ := f x.1 * (f x.2.1 * f x.2.2)

theorem cube_mass [Fintype κ] (f : κ → ℂ)
    (hf : ∑ i, Complex.normSq (f i) = 3) :
    ∑ x, Complex.normSq (cube f x) = 27 := by
  simp only [cube,Fintype.sum_prod_type,Complex.normSq_mul,← Finset.mul_sum,
    ← Finset.sum_mul,hf]
  norm_num

theorem distinct [Fintype κ] (S : Finset ι) (rep : ι → κ)
    (hr : Function.Injective rep) (f : κ → ℂ) :
    ∑ i ∈ S, Complex.normSq (f (rep i)) ≤ ∑ y, Complex.normSq (f y) := by
  classical
  have a := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun y => Complex.normSq (f y))
    (Finset.subset_univ (S.image rep)) (fun y _ _ => Complex.normSq_nonneg _)
  rw [sum_image (fun _ _ _ _ h => hr h)] at a
  exact a

theorem average (T : Finset σ) (w : σ → ℝ)
    (pos : ∀ x ∈ T, 0 ≤ w x) (total : ∑ x ∈ T, w x = 1)
    (m : ℝ) (v : σ → ℂ) (h : ∑ x ∈ T, w x * (v x).re = m) :
    m^2 ≤ ∑ x ∈ T, w x * Complex.normSq (v x) := by
  have l (x : σ) (hx : x ∈ T) :
      2*m * (w x * (v x).re) - m^2 * w x ≤ w x * Complex.normSq (v x) := by
    have k : 2*m*(v x).re - m^2 ≤ Complex.normSq (v x) := by
      rw [Complex.normSq_apply]
      nlinarith only [sq_nonneg (m - (v x).re), sq_nonneg (v x).im]
    convert mul_le_mul_of_nonneg_left k (pos x hx) using 1
    ring
  have a := sum_le_sum l
  rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h, total] at a
  linarith only [a]

theorem orbit_bound (T : Finset σ) (w : σ → ℝ)
    (pos : ∀ x ∈ T, 0 ≤ w x) (total : ∑ x ∈ T, w x = 1)
    (V : σ → Frame 3) (iso : ∀ x ∈ T, (V x)ᴴ * V x = 1)
    (S : Finset ι) (rep : ι → Entry × Entry × Entry)
    (hr : Function.Injective rep) (m : ι → ℝ)
    (hs : ∀ i ∈ S, ∑ x ∈ T, w x * (cube (entryAt (V x)) (rep i)).re = m i) :
    ∑ i ∈ S, (m i)^2 ≤ 27 := by
  have a := Finset.sum_le_sum (fun i hi => average T w pos total (m i)
    (fun x => cube (entryAt (V x)) (rep i)) (hs i hi))
  rw [Finset.sum_comm] at a
  apply a.trans
  calc
    _ ≤ ∑ x ∈ T, w x * 27 := by
      apply sum_le_sum
      intro x hx
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (pos x hx)
      have p := distinct S rep hr (cube (entryAt (V x)))
      rw [cube_mass (entryAt (V x)) (projector_mass _ (iso x hx))] at p
      exact p
    _ = 27 := by rw [← Finset.sum_mul,total,one_mul]

end
end Q733.GateOrbit
