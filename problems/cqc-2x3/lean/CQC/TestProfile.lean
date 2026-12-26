import CQC.TestScale
import CQC.TestSlice

/-! The sampled remainder as a finite sum of binary tests. For each
fixed threshold the spectral resolution of the original pencil is
fixed. No eigenbasis is integrated as a function of the shift. -/
noncomputable section
namespace CQC.Testing
open Matrix Finset MeasureTheory CQC.Cover.Physical
open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def spectrum (X : Mat ι) : ι → ℝ :=
  if h : X.IsHermitian then h.eigenvalues else 0

theorem resolves_spec {X : Mat ι} (h : X.IsHermitian) :
    Resolves X h.eigenvectorUnitary (spectrum X) := by
  rw [spectrum,dif_pos h]
  exact canonical h

def test (C L : Mat ι) (t : ℝ) :=
  tracePlus (spectrum (L-t • C)) + tracePlus (spectrum (-L-t • C))

def cut (C L : Mat ι) (t s : ℝ) :=
  count (fun i => spectrum (L-t • C) i + -(t*s)) +
  count (fun i => spectrum (-L-t • C) i + -(t*s))

def sample (C L : Mat ι) (n : ℕ) (s : ℝ) :=
  ∑ k ∈ range n, weight n k * cut C L (mesh n (k+1)) s

def sumTests (C L : Mat ι) (n : ℕ) :=
  ∑ k ∈ range n, weight n k * (test C L (mesh n (k+1)) / mesh n (k+1))

theorem cut_integral (C L : Mat ι) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (cut C L t) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi 0, cut C L t s) = test C L t / t := by
  obtain ⟨hp,he⟩ := count_integral ht (spectrum (L-t • C))
  obtain ⟨hm,hf⟩ := count_integral ht (spectrum (-L-t • C))
  unfold IntegrableOn at hp hm
  refine ⟨hp.add hm,?_⟩
  unfold cut test
  rw [integral_add hp hm,he,hf,add_div]

theorem sample_integral (C L : Mat ι) (n : ℕ) :
    IntegrableOn (sample C L n) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi 0, sample C L n s) = sumTests C L n := by
  have hi (k : ℕ) (_ : k ∈ range n) :
      Integrable (fun s => weight n k * cut C L (mesh n (k+1)) s)
        (volume.restrict (Set.Ioi 0)) :=
    Integrable.const_mul (cut_integral C L (mesh_pos n k)).1 _
  refine ⟨integrable_finset_sum _ hi,?_⟩
  unfold sample sumTests
  rw [integral_finset_sum _ hi]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul,(cut_integral C L (mesh_pos n k)).2]

omit [Fintype ι] [DecidableEq ι] in
theorem pencil_hermitian {C L : Mat ι} (hc : C.IsHermitian) (hl : L.IsHermitian) (t : ℝ) :
    (L-t • C).IsHermitian := by
  rw [IsHermitian,conjTranspose_sub,conjTranspose_smul,star_trivial,hc.eq,hl.eq]

theorem sample_eq {C L : Mat ι} {U W : Frame ι} {d r : ι → ℝ}
    (h : Resolves C U d) (hd : ∀ i, 0 < d i) (hc : C.IsHermitian) (hl : L.IsHermitian)
    {s : ℝ} (hs : 0 ≤ s) (hw : Resolves (scaled U d L s) W r) (n : ℕ) :
    sample C L n s = ∑ i, stairs n |r i| := by
  have hw' : Resolves (scaled U d (-L) s) W (fun i => -r i) := by
    rw [show scaled U d (-L) s = -scaled U d L s from by
      rw [scaled,Matrix.mul_neg,Matrix.neg_mul]; rfl]
    exact neg_resolves hw
  rw [sample,sampled]
  refine sum_congr rfl fun k _ => congrArg (weight n k * ·) ?_
  let t := mesh n (k+1)
  exact congrArg₂ (· + ·)
    (scale_count h hd hs t (resolves_spec (pencil_hermitian hc hl t)) hw)
    (scale_count h hd hs t (resolves_spec (pencil_hermitian hc hl.neg t)) hw')

theorem sumTests_mono {κ : Type*} [Fintype κ] [DecidableEq κ] {C L : Mat ι} {D N : Mat κ}
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, test D N t ≤ test C L t) (n : ℕ) :
    sumTests D N n ≤ sumTests C L n := by
  exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (h _ ⟨mesh_pos _ _,mesh_lt hk⟩) (mesh_pos n k).le)
    (weight_nonneg hk)

end CQC.Testing
