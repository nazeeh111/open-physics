import CQC.JetBlock

/-! A real input from the first vertex of the first B01 rectangle,
forward trial. The signed matrix entries here are independently
read back by certificates/moment_sample.py. This statement covers
only these two five-dimensional matrices. -/
namespace CQC.Cover.MomentBlock.Sample
open CQC.Cover.Grid CQC.Cover.Elimination

def six (a b c d e f : ℤ) : Three ℤ :=
  ![![a,b,c],![b,d,e],![c,e,f]]

theorem six_symmetric (g : ℤ → ℝ) (a b c d e f : ℤ) :
    Symmetric (fun i k => g (six a b c d e f i k)) := by
  intro i k
  fin_cases i <;> fin_cases k <;> rfl

def raw : Data ℤ where
  h := 98720227615
  j := ![-15739996095,-19183404107,-39370730712]
  l := ![-483215055,11374868889,4790253916]
  U := six 860354382 1019814421 2138387820 1372413681 2627614567 5669984015
  V := six 17633576 (-151327061) (-13478401) (-393392657) (-469338454) 0

def enclosure := raw.map (fun a => I.rat a 100000000000)
noncomputable def trial := raw.map (fun a => (a:ℝ)/100000000000)

def order : Bool → Steps := fun _ =>
  [⟨4,fun _ _ => false⟩,⟨3,fun _ _ => false⟩,⟨2,fun _ _ => false⟩,
   ⟨0,fun _ _ => false⟩,⟨1,fun _ _ => false⟩]

set_option maxHeartbeats 2000000 in
theorem accepted : certifies enclosure order = true := by decide +kernel

theorem moments : trial.Moments := by
  apply verify (rational raw (by decide : (0:ℤ)<100000000000)) _ _ accepted
  · exact six_symmetric (fun a => (a:ℝ)/100000000000) 860354382 1019814421 2138387820
      1372413681 2627614567 5669984015
  exact six_symmetric (fun a => (a:ℝ)/100000000000) 17633576 (-151327061) (-13478401)
    (-393392657) (-469338454) 0

theorem altered :
    certifies { enclosure with U := fun i j =>
      if i = 0 ∧ j = 0 then I.point (-unit) else enclosure.U i j } order = false := by
  decide +kernel

end CQC.Cover.MomentBlock.Sample
