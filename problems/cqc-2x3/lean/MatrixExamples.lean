import CQC.JetMatrix

/-! Two-by-two regression tests for the matrix decision.
A failed strict pivot need not be evidence of a negative quadratic form. -/
namespace CQC.Cover.Grid.Examples

def step (i : Fin 2) : Elimination.Pivot (Fin 2) := ⟨i,fun _ _ => false⟩
def both : Schedule (Fin 2) := fun _ _ => [step 0,step 1]
def missing : Schedule (Fin 2) := fun _ _ => [step 0]
def table (a b : J) : Table (Fin 2) :=
  fun i j => if i ≠ j then b else if i = 0 then J.integer 1 else a

-- The second diagonal is 2+x on [-1,1].
def varying : J := ⟨⟨2*unit,unit,0,0,0,0,0,0,0,0⟩,I.point 0⟩
-- Every corner is positive for 1+2x², but the middle Bernstein control is negative.
def convex : J := ⟨⟨unit,0,0,0,2*unit,0,0,0,0,0⟩,I.point 0⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem positive : passes (table varying (J.integer 0)) both = true := by decide +kernel
theorem missing_index : passes (table varying (J.integer 0)) missing = false := by decide +kernel
theorem singular : passes (table (J.integer 0) (J.integer 0)) both = false := by decide +kernel
theorem indefinite : passes (table (J.integer 1) (J.integer 2)) both = false := by decide +kernel
theorem conservative_control : passes (table convex (J.integer 0)) both = false := by decide +kernel

-- The same polynomial after the two changes of variable x = (u ± 1)/2.
def child (left : Bool) : J :=
  ⟨⟨unit+unit/2,if left then -unit else unit,0,0,unit/2,0,0,0,0,0⟩,I.point 0⟩

theorem bisected : ∀ s, passes (table (child s) (J.integer 0)) both = true := by
  decide +kernel

theorem no_gap (w : Point) (hw : w.Inside) :
    ∃ (s : Bool) (v : Point), v.Inside ∧ (child s).poly.eval v = convex.poly.eval w := by
  have bounds := abs_le.mp hw.1
  rcases le_total w.x 0 with h|h
  · refine ⟨true,⟨2*w.x+1,w.y,w.z⟩,⟨?_,hw.2⟩,?_⟩
    · change |2*w.x+1| ≤ 1
      exact abs_le.mpr ⟨by linarith [bounds.1],by linarith⟩
    norm_num [child,convex,Quad.eval,Quad.linear,Quad.square,val,unit]
    ring
  refine ⟨false,⟨2*w.x-1,w.y,w.z⟩,⟨?_,hw.2⟩,?_⟩
  · change |2*w.x-1| ≤ 1
    exact abs_le.mpr ⟨by linarith,by linarith [bounds.2]⟩
  norm_num [child,convex,Quad.eval,Quad.linear,Quad.square,val,unit]
  ring

#print axioms positive
#print axioms missing_index
#print axioms singular
#print axioms indefinite
#print axioms conservative_control
#print axioms bisected
#print axioms no_gap

end CQC.Cover.Grid.Examples
