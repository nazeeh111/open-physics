import CQC.CoverState
import Mathlib.Analysis.Complex.Basic

/-! Spectral entropy along a continuous Hermitian family, without
a continuous choice of eigenvectors. Entries may vanish, eigenvalues
may coincide and the rank may change at either endpoint. -/
noncomputable section
namespace CQC.Lift
open CQC.Cover CQC.Cover.Physical CQC.Entropy Matrix
open scoped Matrix ComplexOrder

variable {ι X : Type*} [DecidableEq ι] [Fintype ι] [TopologicalSpace X]

abbrev Cage (ι : Type*) := ι → ι → ↥(Metric.closedBall (0:ℂ) 1)

def matrix (u : Cage ι) : Mat ι := fun i j => (u i j).val

theorem entry_bound (u : Frame ι) (i j : ι) : ‖(u : Mat ι) i j‖ ≤ 1 := by
  have id (z : ℂ) : star z * z = (↑(‖z‖^2) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h := congrArg (fun M : Mat ι => (M j j).re) (isometry u)
  simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply,
    id, Complex.re_sum,
    Complex.ofReal_re, one_apply_eq, Complex.one_re] at h
  have he : ‖(u : Mat ι) i j‖^2 ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun k => ‖(u : Mat ι) k j‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg ((u : Mat ι) i j)]

def pack (u : Frame ι) : Cage ι :=
  fun i j => ⟨(u : Mat ι) i j, by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entry_bound u i j⟩

omit [DecidableEq ι] [Fintype ι] in
theorem entry (i j : ι) : Continuous (fun u : Cage ι => matrix u i j) := by
  unfold matrix
  exact continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply i))

def changed (M : X → Mat ι) (p : X × Cage ι) : Mat ι :=
  star (matrix p.2) * M p.1 * matrix p.2

def values (M : X → Mat ι) (p : X × Cage ι) (i : ι) : ℝ :=
  (changed M p i i).re

omit [DecidableEq ι] in
theorem changed_cont {M : X → Mat ι} (hc : ∀ i j, Continuous (fun x => M x i j))
    (i j : ι) : Continuous (fun p => changed M p i j) := by
  simp only [changed, Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply]
  refine continuous_finset_sum _ fun k _ => Continuous.mul ?_ ((entry k j).comp continuous_snd)
  refine continuous_finset_sum _ fun l _ => Continuous.mul ?_ ((hc l k).comp continuous_fst)
  exact ((entry l i).comp continuous_snd).star

omit [DecidableEq ι] [Fintype ι] in
theorem closed_matrix (a b : X → Mat ι)
    (h : ∀ i j, IsClosed {x | a x i j = b x i j}) :
    IsClosed {x | a x = b x} := by
  have e : {x | a x = b x} = ⋂ i, ⋂ j, {x | a x i j = b x i j} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact Matrix.ext_iff.symm
  rw [e]
  exact isClosed_iInter fun i => isClosed_iInter (h i)

theorem spectral_continuous {M : X → Mat ι} (hc : ∀ i j, Continuous (fun x => M x i j))
    (hh : ∀ x, (M x).IsHermitian) : Continuous (fun x => vonNeumann (M x)) := by
  have hv : ∀ i, Continuous (fun p => values M p i) :=
    fun i => Complex.continuous_re.comp (changed_cont hc i i)
  let A : Set (X × Cage ι) := {p | star (matrix p.2) * matrix p.2 = 1}
  let B : Set (X × Cage ι) := {p | changed M p = diagR (values M p)}
  have ha : IsClosed A := by
    refine closed_matrix (fun p : X × Cage ι => star (matrix p.2) * matrix p.2)
      (fun _ => 1) ?_
    intro i j
    refine isClosed_eq ?_ continuous_const
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply]
    exact continuous_finset_sum _ fun k _ => (((entry k i).comp continuous_snd).star.mul
      ((entry k j).comp continuous_snd))
  have hb : IsClosed B := by
    refine closed_matrix (changed M) (fun p => diagR (values M p)) ?_
    intro i j
    refine isClosed_eq (changed_cont hc i j) ?_
    by_cases hij : i = j
    · subst j
      simp only [diagR, diagonal_apply_eq]
      exact Complex.continuous_ofReal.comp (hv i)
    · simp only [diagR, diagonal_apply_ne _ hij]
      exact continuous_const
  have ht : Continuous (fun p => bits (values M p)) :=
    Boundary.bits_continuous.comp (continuous_pi hv)
  rw [continuous_iff_isClosed]
  intro s hs
  let C := (A ∩ B) ∩ (fun p => bits (values M p)) ⁻¹' s
  have closed : IsClosed C := (ha.inter hb).inter (hs.preimage ht)
  have same : (fun x => vonNeumann (M x)) ⁻¹' s = Prod.fst '' C := by
    ext x
    constructor
    · intro h
      let U := (hh x).eigenvectorUnitary
      let l := (hh x).eigenvalues
      have he : changed M (x, pack U) = diagR l := canonical (hh x)
      have hl : values M (x, pack U) = l := by
        funext i
        simp only [values, he, diagR, diagonal_apply_eq, Complex.ofReal_re]
      refine ⟨(x, pack U), ⟨⟨isometry U, ?_⟩, ?_⟩, rfl⟩
      · change changed M (x, pack U) = diagR (values M (x, pack U))
        rw [he, hl]
      · change bits (values M (x, pack U)) ∈ s
        rw [hl, ← entropy_eq (hh x) (canonical (hh x))]
        exact h
    · rintro ⟨⟨x, u⟩, ⟨⟨hu, he⟩, h⟩, rfl⟩
      let U : Frame ι := ⟨matrix u, Matrix.mem_unitaryGroup_iff'.mpr hu⟩
      have hd : Resolves (M x) U (values M (x, u)) := he
      change vonNeumann (M x) ∈ s
      rw [entropy_eq (hh x) hd]
      exact h
  rw [same]
  letI : CompactSpace ↥(Metric.closedBall (0:ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact isClosedMap_fst_of_compactSpace C closed

end CQC.Lift
#print axioms CQC.Lift.entry_bound
#print axioms CQC.Lift.entry
#print axioms CQC.Lift.changed_cont
#print axioms CQC.Lift.closed_matrix
#print axioms CQC.Lift.spectral_continuous
