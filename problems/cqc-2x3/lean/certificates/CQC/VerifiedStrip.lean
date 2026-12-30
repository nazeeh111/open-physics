import CQC.ClosedSubcover
import CQC.ProofMatrix1275
import CQC.ProofDisk1275
import CQC.ProofMatrix1276
import CQC.ProofDisk1276
import CQC.ProofMatrix1277
import CQC.ProofDisk1277
import CQC.ProofMatrix1274
import CQC.ProofMatrix1288
import CQC.ProofDisk1274
import CQC.ProofDisk1278
import CQC.ProofDisk1279
import CQC.ProofDisk1280
import CQC.ProofDisk1281
import CQC.ProofDisk1288
import CQC.ProofDisk1289
import CQC.ProofDisk1290

noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Assembly
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem leaf1275 : Segment 1275 1276 :=
  Segment.pair (1275 : Address) Checked.matrix1275 Checked.disk1275

theorem leaf1276 : Segment 1276 1277 :=
  Segment.pair (1276 : Address) Checked.matrix1276 Checked.disk1276

theorem leaf1277 : Segment 1277 1278 :=
  Segment.pair (1277 : Address) Checked.matrix1277 Checked.disk1277

theorem block1275to1278 : Segment 1275 1278 :=
  (Segment.join leaf1275 (Segment.join leaf1276 leaf1277))

end CQC.Cover.Boxes.Recorded.Concrete.Assembly
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Assembly.block1275to1278
end

noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Assembly
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem rangeProof : Segment 1275 1278 :=
  block1275to1278

theorem remaining :
    passed = true ↔ ∀ i : Address, i.val < 1275 ∨ 1278 ≤ i.val → row i = true :=
  Segment.remaining rangeProof

end CQC.Cover.Boxes.Recorded.Concrete.Assembly
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Assembly.rangeProof
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Assembly.remaining
end

/-! A single closed rectangle, assembled in the two physical means.
The entry numbers also determine the exact residual set for the table. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Strip
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem ok72 : row 72 = true :=
  checked72

theorem ok1023 : row 1023 = true :=
  checked1023

theorem ok1272 : row 1272 = true :=
  First.row_ok

theorem ok1273 : row 1273 = true :=
  (Checked.verified_interval 1273 (by decide) (by decide))

theorem ok1275 : row 1275 = true :=
  Assembly.rangeProof 1275 (by decide) (by decide)

theorem ok1276 : row 1276 = true :=
  Assembly.rangeProof 1276 (by decide) (by decide)

theorem ok1277 : row 1277 = true :=
  Assembly.rangeProof 1277 (by decide) (by decide)

theorem ok1282 : row 1282 = true :=
  Next.row_ok

theorem ok1297 : row 1297 = true :=
  checked1297

theorem ok1298 : row 1298 = true :=
  checked1298

def known : Finset Address := {72,1023,1272,1273,1275,1276,1277,1282,1297,1298}

theorem successful : ∀ i ∈ known, row i = true := by
  intro i hi
  simp only [known, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok72
  · exact ok1023
  · exact ok1272
  · exact ok1273
  · exact ok1275
  · exact ok1276
  · exact ok1277
  · exact ok1282
  · exact ok1297
  · exact ok1298

theorem count : (unverified known).card = 1743 := by
  rw [residual_count]
  decide +kernel

theorem residual : passed = true ↔ ∀ i ∈ unverified known, row i = true :=
  residual_iff successful

theorem tile1275 : Band 0 4000000 26250000 27500000 :=
  Band.of_row 1275 ok1275

theorem tile1276 : Band 0 4000000 27500000 28750000 :=
  Band.of_row 1276 ok1276

theorem tile1277 : Band 0 4000000 28750000 30000000 :=
  Band.of_row 1277 ok1277

theorem rectangle : Band 0 4000000 26250000 30000000 :=
  (Band.above tile1275 (Band.above tile1276 tile1277))

variable {Q R : Setting} {M : Mat AB}

theorem classified (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ∈ Set.Icc (0) (1/25))
    (hz : largeMean Q R M ∈ Set.Icc (21/80) (3/10)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  have h₁ : smallMean Q R M ∈ Set.Icc (Geometry.coord 0) (Geometry.coord 4000000) := by
    norm_num [Geometry.coord] at hx ⊢
    exact hx
  have h₂ : largeMean Q R M ∈ Set.Icc (Geometry.coord 26250000) (Geometry.coord 30000000) := by
    norm_num [Geometry.coord] at hz ⊢
    exact hz
  exact rectangle.classified hp hs h₁ h₂

theorem relative (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ∈ Set.Icc (0) (1/25))
    (hz : largeMean Q R M ∈ Set.Icc (21/80) (3/10)) :
    Relative.regionalRate (1/400000000) Q R M /
        (1 + Relative.regionalRate (1/400000000) Q R M) * quantum M ≤ defect Q R M :=
  Relative.regional_bound Q R hs (by norm_num) (classified hp hs hx hz).1

theorem equality (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ∈ Set.Icc (0) (1/25))
    (hz : largeMean Q R M ∈ Set.Icc (21/80) (3/10))
    (hpos : 0 < smallMean Q R M) :
    defect Q R M = 0 ↔ M = productOfMarginals M := by
  have hz₀ := (mean_order Q R M).1.trans (mean_order Q R M).2
  have h : 0 < 1 - largeMean Q R M ^ 2 :=
    sub_pos.mpr ((pow_le_pow_left₀ hz₀ hz.2 2).trans_lt (by norm_num))
  apply Relative.product_of_rate hs _ (relative hp hs hx hz)
  unfold Relative.regionalRate
  positivity

end CQC.Cover.Boxes.Recorded.Concrete.Strip

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder
variable {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
  {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
  {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}

theorem closed_band
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hx : smallMean ⟨QA,QB⟩ ⟨RA,RB⟩ M ∈ Set.Icc (0) (1/25))
    (hz : largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M ∈ Set.Icc (21/80) (3/10)) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  support_bound hm (Concrete.Strip.classified (paired_frames ha hb) ⟨hm,ht⟩ hx hz).2.1

theorem from_residual
    (remaining : ∀ i ∈ Concrete.unverified Concrete.Strip.known, Concrete.row i = true)
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  from_table (Concrete.Strip.residual.mpr remaining) ha hb hm ht

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Strip.successful
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Strip.count
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Strip.residual
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Strip.rectangle
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Strip.classified
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Strip.relative
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Strip.equality
#print axioms CQC.Cover.Support.closed_band
#print axioms CQC.Cover.Support.from_residual
end

/-! Count the two sides separately. In particular a complete disk proof
alone does not certify the corresponding region. -/
namespace CQC.Cover.Boxes.Recorded.Concrete.Progress
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem components {i : Address} (h : row i = true) :
    MatrixExecution.run i = true ∧ RowChecks.disk directions i = true := by
  rwa [row,RowChecks.test,Bool.and_eq_true] at h

def matrixSet : Finset Address := Strip.known ∪ {1274,1288}

theorem matrixPass : ∀ i ∈ matrixSet, MatrixExecution.run i = true := by
  intro i hi
  rcases Finset.mem_union.mp hi with h | h
  · exact (components (Strip.successful i h)).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · exact Checked.matrix1274
  · exact Checked.matrix1288

def diskSet : Finset Address := Strip.known ∪ {1274,1278,1279,1280,1281,1288,1289,1290}

theorem diskPass : ∀ i ∈ diskSet, RowChecks.disk directions i = true := by
  intro i hi
  rcases Finset.mem_union.mp hi with h | h
  · exact (components (Strip.successful i h)).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Checked.disk1274
  · exact Checked.disk1278
  · exact Checked.disk1279
  · exact Checked.disk1280
  · exact Checked.disk1281
  · exact Checked.disk1288
  · exact Checked.disk1289
  · exact Checked.disk1290

def finished : Finset Address := matrixSet ∩ diskSet

theorem pairedPass : ∀ i ∈ finished, row i = true := by
  intro i hi
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hi
  rw [row,RowChecks.test,Bool.and_eq_true]
  exact ⟨matrixPass i a,diskPass i b⟩

theorem counts :
    (unverified matrixSet).card = 1741 ∧
    (unverified diskSet).card = 1735 ∧
    (unverified finished).card = 1741 := by
  simp only [residual_count]
  decide +kernel

theorem rows : passed = true ↔ ∀ i ∈ unverified finished, row i = true :=
  residual_iff pairedPass

theorem sides : passed = true ↔
    (∀ i ∈ unverified matrixSet, MatrixExecution.run i = true) ∧
    (∀ i ∈ unverified diskSet, RowChecks.disk directions i = true) := by
  rw [all_rows]
  refine ⟨fun h => ⟨fun i _ => (components (h i)).1,fun i _ => (components (h i)).2⟩,
    fun h i => ?_⟩
  rw [row,RowChecks.test,Bool.and_eq_true]
  constructor
  · by_cases hi : i ∈ matrixSet
    · exact matrixPass i hi
    exact h.1 i (Finset.mem_compl.mpr hi)
  by_cases hi : i ∈ diskSet
  · exact diskPass i hi
  exact h.2 i (Finset.mem_compl.mpr hi)

end CQC.Cover.Boxes.Recorded.Concrete.Progress

noncomputable section
namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem completed_address (i : Concrete.Address)
    (hi : i ∈ Concrete.Progress.finished)
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hc : (Index.entry i).Covers ⟨QA,QB⟩ ⟨RA,RB⟩ M) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  support_bound hm (Application.classified_at_row i (Concrete.Progress.pairedPass i hi)
    (paired_frames ha hb) ⟨hm,ht⟩ hc).2.1

theorem from_unfinished_tests
    (hmatrix : ∀ i ∈ Concrete.unverified Concrete.Progress.matrixSet,
      MatrixExecution.run i = true)
    (hdisk : ∀ i ∈ Concrete.unverified Concrete.Progress.diskSet,
      RowChecks.disk Concrete.directions i = true)
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  from_table (Concrete.Progress.sides.mpr ⟨hmatrix,hdisk⟩) ha hb hm ht

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Progress.matrixPass
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Progress.diskPass
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Progress.pairedPass
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Progress.counts
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Progress.rows
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Progress.sides
#print axioms CQC.Cover.Support.completed_address
#print axioms CQC.Cover.Support.from_unfinished_tests
end
