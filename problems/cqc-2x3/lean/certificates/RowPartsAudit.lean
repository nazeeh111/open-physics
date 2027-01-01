import CQC.RowParts

namespace CQC.Cover.Boxes.Recorded.Concrete.Fragments
open Test

def trial : Test := .both (.both (.single true) (.single true)) (.single true)

theorem assembled : trial.checked [] :=
  Test.join trial [] (Test.join trial [false] rfl rfl) rfl

theorem one_failure : ¬(both (.single true) (.single false)).checked [] := by
  exact Bool.false_ne_true

theorem wrong_path : ¬trial.checked [true,false] := by
  exact Bool.false_ne_true

end CQC.Cover.Boxes.Recorded.Concrete.Fragments
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.assembled
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.one_failure
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.wrong_path
