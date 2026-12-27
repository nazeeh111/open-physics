import CQC.TileTarget
import CQC.RectCompleteB01
import CQC.RectCompleteT01
import CQC.RectCompleteU01
import CQC.RectCompleteB02ToB05
import CQC.RectCompleteB06ToB10
import CQC.RectCompleteB11ToB16
import CQC.RectCompleteB17ToB22
import CQC.RectCompleteB23ToB28
import CQC.RectCompleteB29ToB34
import CQC.RectCompleteB35ToB40
import CQC.RectCompleteB41ToB44
import CQC.RectCompleteT02ToT07
import CQC.RectCompleteT08ToT09
import CQC.RectCompleteU02ToU07
import CQC.RectCompleteU08ToU13
import CQC.RectCompleteU14ToU19
import CQC.RectCompleteU20ToU24

/-! Each label is dispatched to the comparison proved for the very same
matrices and bands. The separate readback lemmas concern the pivot data. -/
noncomputable section
namespace CQC.Cover.Application
open CQC.Cover.Boxes CQC.Cover.Boxes.Fixed

theorem verified_atoms : AtomTests := by
  constructor
  · intro i
    cases i with
    | B01 => exact Fixed.B01.checked
    | B02 => exact Fixed.B02.checked
    | B03 => exact Fixed.B03.checked
    | B04 => exact Fixed.B04.checked
    | B05 => exact Fixed.B05.checked
    | B06 => exact Fixed.B06.checked
    | B07 => exact Fixed.B07.checked
    | B08 => exact Fixed.B08.checked
    | B09 => exact Fixed.B09.checked
    | B10 => exact Fixed.B10.checked
    | B11 => exact Fixed.B11.checked
    | B12 => exact Fixed.B12.checked
    | B13 => exact Fixed.B13.checked
    | B14 => exact Fixed.B14.checked
    | B15 => exact Fixed.B15.checked
    | B16 => exact Fixed.B16.checked
    | B17 => exact Fixed.B17.checked
    | B18 => exact Fixed.B18.checked
    | B19 => exact Fixed.B19.checked
    | B20 => exact Fixed.B20.checked
    | B21 => exact Fixed.B21.checked
    | B22 => exact Fixed.B22.checked
    | B23 => exact Fixed.B23.checked
    | B24 => exact Fixed.B24.checked
    | B25 => exact Fixed.B25.checked
    | B26 => exact Fixed.B26.checked
    | B27 => exact Fixed.B27.checked
    | B28 => exact Fixed.B28.checked
    | B29 => exact Fixed.B29.checked
    | B30 => exact Fixed.B30.checked
    | B31 => exact Fixed.B31.checked
    | B32 => exact Fixed.B32.checked
    | B33 => exact Fixed.B33.checked
    | B34 => exact Fixed.B34.checked
    | B35 => exact Fixed.B35.checked
    | B36 => exact Fixed.B36.checked
    | B37 => exact Fixed.B37.checked
    | B38 => exact Fixed.B38.checked
    | B39 => exact Fixed.B39.checked
    | B40 => exact Fixed.B40.checked
    | B41 => exact Fixed.B41.checked
    | B42 => exact Fixed.B42.checked
    | B43 => exact Fixed.B43.checked
    | B44 => exact Fixed.B44.checked
  · intro i
    cases i with
    | T01 => exact Fixed.T01.checked
    | T02 => exact Fixed.T02.checked
    | T03 => exact Fixed.T03.checked
    | T04 => exact Fixed.T04.checked
    | T05 => exact Fixed.T05.checked
    | T06 => exact Fixed.T06.checked
    | T07 => exact Fixed.T07.checked
    | T08 => exact Fixed.T08.checked
    | T09 => exact Fixed.T09.checked
    | U01 => exact Fixed.U01.checked
    | U02 => exact Fixed.U02.checked
    | U03 => exact Fixed.U03.checked
    | U04 => exact Fixed.U04.checked
    | U05 => exact Fixed.U05.checked
    | U06 => exact Fixed.U06.checked
    | U07 => exact Fixed.U07.checked
    | U08 => exact Fixed.U08.checked
    | U09 => exact Fixed.U09.checked
    | U10 => exact Fixed.U10.checked
    | U11 => exact Fixed.U11.checked
    | U12 => exact Fixed.U12.checked
    | U13 => exact Fixed.U13.checked
    | U14 => exact Fixed.U14.checked
    | U15 => exact Fixed.U15.checked
    | U16 => exact Fixed.U16.checked
    | U17 => exact Fixed.U17.checked
    | U18 => exact Fixed.U18.checked
    | U19 => exact Fixed.U19.checked
    | U20 => exact Fixed.U20.checked
    | U21 => exact Fixed.U21.checked
    | U22 => exact Fixed.U22.checked
    | U23 => exact Fixed.U23.checked
    | U24 => exact Fixed.U24.checked

end CQC.Cover.Application

#print axioms CQC.Cover.Application.verified_atoms
