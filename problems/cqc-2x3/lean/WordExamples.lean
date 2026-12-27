import CQC.MatrixWords

namespace CQC.Cover.Boxes.Enclose.Words

theorem row_order :
    keys 3 0x201120012 0 0 = [2,1,0] ∧
    keys 3 0x201120012 0 1 = [0,2,1] ∧
    keys 3 0x201120012 0 2 = [1,0,2] := by decide +kernel

theorem no_wrapping : keys 3 0x1f0 0 0 = [0,1] := by decide +kernel

theorem last_control : keys 2 0x101010101010101001 2 2 = [0,1] := by decide +kernel

theorem empty : keys 0 123 0 0 = [] := by decide +kernel

theorem leaf_count :
    count (.first (.leaf 1 2) (.second (.leaf 3 4) (.leaf 5 6))) = 3 := by decide +kernel

#print axioms length_le
#print axioms row_order
#print axioms no_wrapping
#print axioms last_control
#print axioms empty
#print axioms leaf_count
end CQC.Cover.Boxes.Enclose.Words
