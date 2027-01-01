import CQC.RadialInventory
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory
set_option maxHeartbeats 8000000
set_option maxRecDepth 131072

noncomputable def sample : Search :=
  .fork ⟨22641509,23436320,25000000,27666666⟩ (.row 4) (.row 5)

theorem controls :
    sample.valid = true ∧ sample.check 4 = true ∧ sample.check 5 = true ∧
    (Search.row 4).unique 5 22641509 25000000 = false ∧
    (Search.row 4).unique 5 22641509 26333333 = true ∧
    (Search.fork ⟨22641510,23436320,25000000,27666666⟩ (.row 4) (.row 5)).valid = false ∧
    inside ⟨0,1,0,1⟩ 0 0 = true ∧ inside ⟨0,1,0,1⟩ 1 0 = false ∧
    inside ⟨0,1,0,1⟩ 0 1 = false ∧ inside ⟨0,0,0,0⟩ 0 0 = false := by
  decide +kernel

end CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory.controls
