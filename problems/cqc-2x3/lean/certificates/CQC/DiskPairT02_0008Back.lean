import CQC.SplitT02At0008Part00
import CQC.SplitT02At0008Part01
import CQC.SplitT02At0008Part02
import CQC.SplitT02At0008Part03
import CQC.SplitT02At0008Part04
import CQC.SplitT02At0008Part05
import CQC.SplitT02At0008Part06
import CQC.SplitT02At0008Part07
import CQC.SplitT02At0008Part08
import CQC.SplitT02At0008Part09
import CQC.SplitT02At0008Part10
import CQC.SplitT02At0008Part11
import CQC.SplitT02At0008Part12

set_option maxHeartbeats 900000000
set_option maxRecDepth 65536
namespace CQC.Cover.Boxes.Recorded.Sweep
open CQC.Cover.Grid CQC.Cover.Vertical CQC.Cover.Vertical.Arithmetic

open SubT02_0008

theorem directionT02_0008Back_ok : directionT02_0008Back.run rT02_0008 true = true :=
  recombine (lineJoin passed00 (lineJoin passed01 (lineJoin passed02 (lineJoin (lineJoin passed03 passed04) (lineJoin (lineJoin passed05 passed06) (lineJoin (firstJoin (lineJoin passed07 passed08) (lineJoin passed09 passed10)) (firstJoin passed11 passed12)))))))

#print axioms directionT02_0008Back_ok

end CQC.Cover.Boxes.Recorded.Sweep
