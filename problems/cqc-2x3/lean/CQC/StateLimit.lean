import CQC.CoverCoordinates
import Mathlib.Topology.Instances.Matrix

/-! Entropy along sequences of finite density matrices. Compactness
of all spectral resolutions avoids choosing a continuous basis or
ordering eigenvalues. This includes multiple eigenvalues at zero. -/
noncomputable section
namespace CQC.Cover.Physical.Limits
open CQC.Entropy Matrix Filter Topology Finset
open scoped Matrix ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem column_norm (U : Frame ι) (j : ι) :
    ∑ i, Complex.normSq ((U : Mat ι) i j) = 1 := by
  have e := congrArg (fun N : Mat ι => N j j) (isometry U)
  simp only [Matrix.mul_apply,star_eq_conjTranspose,conjTranspose_apply,
    Matrix.one_apply_eq,Complex.star_def,← Complex.normSq_eq_conj_mul_self] at e
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_one] using e

theorem entry_le (U : Frame ι) (i j : ι) : ‖(U : Mat ι) i j‖ ≤ 1 := by
  have h : Complex.normSq ((U : Mat ι) i j) ≤ 1 := by
    rw [← column_norm U j]
    exact single_le_sum (f := fun k => Complex.normSq ((U : Mat ι) k j))
      (fun _ _ => Complex.normSq_nonneg _) (mem_univ i)
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith only [h,sq_nonneg (‖(U : Mat ι) i j‖-1)]

theorem compact_frames (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsCompact {U : Mat ι | star U * U = 1} := by
  let K : Set (ι → ι → ℂ) :=
    Set.univ.pi (fun _ => Set.univ.pi (fun _ => Metric.closedBall (0:ℂ) 1))
  have hk : IsCompact K :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hc : Continuous (fun A : ι → ι → ℂ => (Matrix.of A : Mat ι)) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  have hcl : IsClosed {U : Mat ι | star U * U = 1} :=
    isClosed_eq (continuous_id.star.mul continuous_id) continuous_const
  refine (hk.image hc).of_isClosed_subset hcl ?_
  intro U hu
  let W : Frame ι := ⟨U,mem_unitaryGroup_iff'.mpr hu⟩
  refine ⟨fun i j => U i j,?_,rfl⟩
  intro i _ j _
  rw [Metric.mem_closedBall,dist_zero_right]
  exact entry_le W i j

def rebuild (p : Mat ι × (ι → ℝ)) : Mat ι :=
  p.1 * diagR p.2 * star p.1

theorem continuous_rebuild : Continuous (rebuild (ι := ι)) := by
  have hd : Continuous (fun p : Mat ι × (ι → ℝ) => diagR p.2) :=
    (continuous_pi fun i => Complex.continuous_ofReal.comp
      ((continuous_apply i).comp continuous_snd)).matrix_diagonal
  exact (continuous_fst.mul hd).mul continuous_fst.star

theorem spectrum_box {M : Mat ι} {U : Frame ι} {d : ι → ℝ}
    (h : Resolves M U d) (hn : trace M = 1) (hd : ∀ i, 0 ≤ d i) :
    d ∈ Set.Icc (0 : ι → ℝ) (fun _ => 1) := by
  have ht : ∑ i, d i = 1 := by
    rw [← observed_spectrum h,observed_total,hn,Complex.one_re]
  refine ⟨hd,fun i => ?_⟩
  change d i ≤ 1
  rw [← ht]
  exact single_le_sum (f := d) (fun k _ => hd k) (mem_univ i)

theorem entropy_limit {M : Mat ι} (hm : M.IsHermitian) {N : ℕ → Mat ι}
    (hp : ∀ n, (N n).PosSemidef) (ht : ∀ n, trace (N n) = 1)
    (h : Tendsto N atTop (𝓝 M)) :
    Tendsto (fun n => vonNeumann (N n)) atTop (𝓝 (vonNeumann M)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let D := {U : Mat ι | star U * U = 1} ×ˢ Set.Icc (0 : ι → ℝ) (fun _ => 1)
  let F := {p : Mat ι × (ι → ℝ) | ε ≤ dist (bits p.2) (vonNeumann M)}
  have hc : IsCompact D := (compact_frames ι).prod isCompact_Icc
  have hf : IsClosed F :=
    isClosed_le continuous_const
      ((Boundary.bits_continuous.comp continuous_snd).dist continuous_const)
  have hkn : IsClosed (rebuild '' (D ∩ F)) :=
    ((hc.inter_right hf).image continuous_rebuild).isClosed
  have off : M ∉ rebuild '' (D ∩ F) := by
    rintro ⟨⟨U,d⟩,⟨⟨hu,_⟩,hd⟩,eq⟩
    let W : Frame ι := ⟨U,mem_unitaryGroup_iff'.mpr hu⟩
    have hr : Resolves M W d := by
      rw [← eq]
      exact coordinates_inFrame W (diagR d)
    change ε ≤ dist (bits d) (vonNeumann M) at hd
    rw [entropy_eq hm hr,dist_self] at hd
    exact (not_le_of_gt he) hd
  filter_upwards [h (hkn.isOpen_compl.mem_nhds off)] with n hn
  obtain ⟨U,d,hr,hd⟩ := state_spectrum (hp n)
  rw [entropy_eq (hp n).1 hr]
  refine lt_of_not_ge ?_
  intro he'
  apply hn
  refine ⟨((U : Mat ι),d),⟨⟨isometry U,spectrum_box hr (ht n) hd⟩,he'⟩,?_⟩
  change inFrame U (diagR d) = N n
  rw [← show coordinates U (N n) = diagR d from hr,inFrame_coordinates]

end CQC.Cover.Physical.Limits
