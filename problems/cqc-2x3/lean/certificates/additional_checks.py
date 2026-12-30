"""Keep the matrix and disk calculations that lie outside a closed band.

A list of addresses requests computations. The resulting declarations must
still prove the actual Booleans in Lean. A row is complete only when both
parts are proved for it.
"""
from cover_segments import NS, OLD
from interval_replay import WIDTH, bounds, decision, named
from record_replay import require


def selection(lo, hi, extra):
    bounds(lo, hi)
    require(type(extra) is dict and set(extra) == {"Matrix", "Disk"}, "two address lists")
    known = set(OLD) | set(range(lo, hi))
    result = {}
    for key in ("Matrix", "Disk"):
        group = extra[key]
        require(type(group) is list and len(group) <= 128 and
                all(type(i) is int and 0 <= i < WIDTH for i in group), "address range")
        require(sorted(set(group)) == group and not known.intersection(group),
                "supply sorted, distinct, additional addresses")
        result[key] = known | set(group)
    return result


def side(kind, indices):
    tag = kind.lower()
    target = "MatrixExecution.run" if tag == "matrix" else "RowChecks.disk directions"
    which = "1" if tag == "matrix" else "2"
    if indices:
        ids = "{" + ",".join(map(str, indices)) + "}"
        cases = " | ".join("rfl" for _ in indices)
        proofs = "\n".join(f"  · exact Checked.{tag}{i}" for i in indices)
        extra = f"""
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with {cases}
{proofs}"""
    else:
        ids = "∅"
        extra = "\n  simp at h"
    return f"""def {tag}Set : Finset Address := Strip.known ∪ {ids}

theorem {tag}Pass : ∀ i ∈ {tag}Set, {target} i = true := by
  intro i hi
  rcases Finset.mem_union.mp hi with h | h
  · exact (components (Strip.successful i h)).{which}{extra}
"""


def aggregate(lo, hi, extra, modules):
    checked = selection(lo, hi, extra)
    m, d = checked["Matrix"], checked["Disk"]
    imports = "".join(f"import CQC.{name}\n" for name in ["ClosedBand", *modules])
    return imports+f"""
/-! Count the two sides separately. In particular a complete disk proof
alone does not certify the corresponding region. -/
namespace {NS}.Progress
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem components {{i : Address}} (h : row i = true) :
    MatrixExecution.run i = true ∧ RowChecks.disk directions i = true := by
  rwa [row,RowChecks.test,Bool.and_eq_true] at h

{side("Matrix", extra["Matrix"])}
{side("Disk", extra["Disk"])}
def finished : Finset Address := matrixSet ∩ diskSet

theorem pairedPass : ∀ i ∈ finished, row i = true := by
  intro i hi
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hi
  rw [row,RowChecks.test,Bool.and_eq_true]
  exact ⟨matrixPass i a,diskPass i b⟩

theorem counts :
    (unverified matrixSet).card = {WIDTH-len(m)} ∧
    (unverified diskSet).card = {WIDTH-len(d)} ∧
    (unverified finished).card = {WIDTH-len(m & d)} := by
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

end {NS}.Progress

noncomputable section
namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem completed_address (i : Concrete.Address)
    (hi : i ∈ Concrete.Progress.finished)
    {{QA RA : Matrix.unitaryGroup (Fin 2) ℂ}}
    {{QB RB : Matrix.unitaryGroup (Fin 3) ℂ}}
    {{M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}}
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
    {{QA RA : Matrix.unitaryGroup (Fin 2) ℂ}}
    {{QB RB : Matrix.unitaryGroup (Fin 3) ℂ}}
    {{M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  from_table (Concrete.Progress.sides.mpr ⟨hmatrix,hdisk⟩) ha hb hm ht

end CQC.Cover.Support
#print axioms {NS}.Progress.matrixPass
#print axioms {NS}.Progress.diskPass
#print axioms {NS}.Progress.pairedPass
#print axioms {NS}.Progress.counts
#print axioms {NS}.Progress.rows
#print axioms {NS}.Progress.sides
#print axioms CQC.Cover.Support.completed_address
#print axioms CQC.Cover.Support.from_unfinished_tests
"""


def generate(rows, lo, hi, extra):
    selection(lo, hi, extra)
    modules = []
    for kind in ("Matrix", "Disk"):
        for i in extra[kind]:
            n = named(i, kind)
            yield n, decision(i, rows[i][0], kind)
            modules.append(n)
    yield "Progress", aggregate(lo, hi, extra, modules)
