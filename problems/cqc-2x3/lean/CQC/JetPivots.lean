import CQC.JetRatio
import CQC.MatrixCatalog

/-! The integer rescalings used by the interval matrices.
Each switch is matched to its actual real pivot in Lean. -/
namespace CQC.Cover.Boxes.Recorded.Scaling
open Fixed

def chart : Fin 10 → Switch := ![
  ⟨15000000,100000000,100000000⟩,
  ⟨16000000,100000000,100000000⟩,
  ⟨24000000,100000000,100000000⟩,
  ⟨22641509,106000000,99999950⟩,
  ⟨29000000,100000000,100000000⟩,
  ⟨48000000,100000000,100000000⟩,
  ⟨51000000,100000000,100000000⟩,
  ⟨64000000,100000000,100000000⟩,
  ⟨70000000,100000000,100000000⟩,
  ⟨87000000,100000000,100000000⟩]

def first : BoundedLabel → Switch
  | .B01 => chart 3
  | .B02 => chart 5
  | .B03 => chart 3
  | .B04 => chart 3
  | .B05 => chart 3
  | .B06 => chart 3
  | .B07 => chart 5
  | .B08 => chart 3
  | .B09 => chart 3
  | .B10 => chart 5
  | .B11 => chart 4
  | .B12 => chart 4
  | .B13 => chart 4
  | .B14 => chart 5
  | .B15 => chart 2
  | .B16 => chart 5
  | .B17 => chart 5
  | .B18 => chart 2
  | .B19 => chart 4
  | .B20 => chart 2
  | .B21 => chart 4
  | .B22 => chart 2
  | .B23 => chart 2
  | .B24 => chart 4
  | .B25 => chart 4
  | .B26 => chart 4
  | .B27 => chart 4
  | .B28 => chart 4
  | .B29 => chart 4
  | .B30 => chart 0
  | .B31 => chart 0
  | .B32 => chart 0
  | .B33 => chart 1
  | .B34 => chart 2
  | .B35 => chart 0
  | .B36 => chart 0
  | .B37 => chart 0
  | .B38 => chart 0
  | .B39 => chart 1
  | .B40 => chart 1
  | .B41 => chart 1
  | .B42 => chart 1
  | .B43 => chart 1
  | .B44 => chart 0

def second : BoundedLabel → Switch
  | .B01 => chart 3
  | .B02 => chart 5
  | .B03 => chart 3
  | .B04 => chart 3
  | .B05 => chart 3
  | .B06 => chart 3
  | .B07 => chart 5
  | .B08 => chart 3
  | .B09 => chart 3
  | .B10 => chart 5
  | .B11 => chart 6
  | .B12 => chart 6
  | .B13 => chart 6
  | .B14 => chart 5
  | .B15 => chart 8
  | .B16 => chart 5
  | .B17 => chart 5
  | .B18 => chart 8
  | .B19 => chart 6
  | .B20 => chart 8
  | .B21 => chart 6
  | .B22 => chart 8
  | .B23 => chart 8
  | .B24 => chart 6
  | .B25 => chart 6
  | .B26 => chart 6
  | .B27 => chart 6
  | .B28 => chart 6
  | .B29 => chart 6
  | .B30 => chart 7
  | .B31 => chart 7
  | .B32 => chart 7
  | .B33 => chart 9
  | .B34 => chart 8
  | .B35 => chart 7
  | .B36 => chart 7
  | .B37 => chart 7
  | .B38 => chart 7
  | .B39 => chart 9
  | .B40 => chart 9
  | .B41 => chart 9
  | .B42 => chart 9
  | .B43 => chart 9
  | .B44 => chart 7

def bOther : BoundedLabel → Entries
  | .B01 => B01.dData
  | .B02 => B02.dData
  | .B03 => B03.dData
  | .B04 => B04.dData
  | .B05 => B05.dData
  | .B06 => B06.dData
  | .B07 => B07.dData
  | .B08 => B08.dData
  | .B09 => B09.dData
  | .B10 => B10.dData
  | .B11 => B11.dData
  | .B12 => B12.dData
  | .B13 => B13.dData
  | .B14 => B14.dData
  | .B15 => B15.dData
  | .B16 => B16.dData
  | .B17 => B17.dData
  | .B18 => B18.dData
  | .B19 => B19.dData
  | .B20 => B20.dData
  | .B21 => B21.dData
  | .B22 => B22.dData
  | .B23 => B23.dData
  | .B24 => B24.dData
  | .B25 => B25.dData
  | .B26 => B26.dData
  | .B27 => B27.dData
  | .B28 => B28.dData
  | .B29 => B29.dData
  | .B30 => B30.dData
  | .B31 => B31.dData
  | .B32 => B32.dData
  | .B33 => B33.dData
  | .B34 => B34.dData
  | .B35 => B35.dData
  | .B36 => B36.dData
  | .B37 => B37.dData
  | .B38 => B38.dData
  | .B39 => B39.dData
  | .B40 => B40.dData
  | .B41 => B41.dData
  | .B42 => B42.dData
  | .B43 => B43.dData
  | .B44 => B44.dData

def freeSwitch : FreeLabel → Switch
  | .T01 => ⟨75000000,100000000,100000000⟩
  | .T02 => ⟨75000000,100000000,100000000⟩
  | .T03 => ⟨75000000,100000000,100000000⟩
  | .T04 => ⟨90000000,100000000,100000000⟩
  | .T05 => ⟨90000000,100000000,100000000⟩
  | .T06 => ⟨90000000,100000000,100000000⟩
  | .T07 => ⟨90000000,100000000,100000000⟩
  | .T08 => ⟨90000000,100000000,100000000⟩
  | .T09 => ⟨90000000,100000000,100000000⟩
  | .U01 => ⟨20000000,100000000,100000000⟩
  | .U02 => ⟨20000000,100000000,100000000⟩
  | .U03 => ⟨50000000,100000000,100000000⟩
  | .U04 => ⟨50000000,100000000,100000000⟩
  | .U05 => ⟨20000000,100000000,100000000⟩
  | .U06 => ⟨20000000,100000000,100000000⟩
  | .U07 => ⟨20000000,100000000,100000000⟩
  | .U08 => ⟨20000000,100000000,100000000⟩
  | .U09 => ⟨20000000,100000000,100000000⟩
  | .U10 => ⟨50000000,100000000,100000000⟩
  | .U11 => ⟨50000000,100000000,100000000⟩
  | .U12 => ⟨50000000,100000000,100000000⟩
  | .U13 => ⟨50000000,100000000,100000000⟩
  | .U14 => ⟨50000000,100000000,100000000⟩
  | .U15 => ⟨50000000,100000000,100000000⟩
  | .U16 => ⟨50000000,100000000,100000000⟩
  | .U17 => ⟨75000000,100000000,100000000⟩
  | .U18 => ⟨75000000,100000000,100000000⟩
  | .U19 => ⟨75000000,100000000,100000000⟩
  | .U20 => ⟨75000000,100000000,100000000⟩
  | .U21 => ⟨75000000,100000000,100000000⟩
  | .U22 => ⟨75000000,100000000,100000000⟩
  | .U23 => ⟨75000000,100000000,100000000⟩
  | .U24 => ⟨75000000,100000000,100000000⟩

theorem other_ok (i : BoundedLabel) : i.atom.D = decode (bOther i) := by cases i <;> rfl

theorem switch0 : (chart 0).Realizes rounded0 := by
  constructor
  · change 15000000/100000000 = ((15000000:ℕ):ℝ)/100000000
    norm_num
  · change (100000000/100000000)*(100000000/100000000) =
      (((100000000:ℕ):ℝ)/100000000)*(((100000000:ℕ):ℝ)/100000000)
    norm_num

theorem switch1 : (chart 1).Realizes rounded1 := by
  constructor
  · change 16000000/100000000 = ((16000000:ℕ):ℝ)/100000000
    norm_num
  · change (100000000/100000000)*(100000000/100000000) =
      (((100000000:ℕ):ℝ)/100000000)*(((100000000:ℕ):ℝ)/100000000)
    norm_num

theorem switch2 : (chart 2).Realizes rounded2 := by
  constructor
  · change 24000000/100000000 = ((24000000:ℕ):ℝ)/100000000
    norm_num
  · change (100000000/100000000)*(100000000/100000000) =
      (((100000000:ℕ):ℝ)/100000000)*(((100000000:ℕ):ℝ)/100000000)
    norm_num

theorem switch3 : (chart 3).Realizes rounded3 := by
  constructor
  · change 22641509/100000000 = ((22641509:ℕ):ℝ)/100000000
    norm_num
  · change (106000000/100000000)*(99999950/100000000) =
      (((106000000:ℕ):ℝ)/100000000)*(((99999950:ℕ):ℝ)/100000000)
    norm_num

theorem switch4 : (chart 4).Realizes rounded4 := by
  constructor
  · change 29000000/100000000 = ((29000000:ℕ):ℝ)/100000000
    norm_num
  · change (100000000/100000000)*(100000000/100000000) =
      (((100000000:ℕ):ℝ)/100000000)*(((100000000:ℕ):ℝ)/100000000)
    norm_num

theorem switch5 : (chart 5).Realizes rounded5 := by
  constructor
  · change 48000000/100000000 = ((48000000:ℕ):ℝ)/100000000
    norm_num
  · change (100000000/100000000)*(100000000/100000000) =
      (((100000000:ℕ):ℝ)/100000000)*(((100000000:ℕ):ℝ)/100000000)
    norm_num

theorem switch6 : (chart 6).Realizes rounded6 := by
  constructor
  · change 51000000/100000000 = ((51000000:ℕ):ℝ)/100000000
    norm_num
  · change (100000000/100000000)*(100000000/100000000) =
      (((100000000:ℕ):ℝ)/100000000)*(((100000000:ℕ):ℝ)/100000000)
    norm_num

theorem switch7 : (chart 7).Realizes rounded7 := by
  constructor
  · change 64000000/100000000 = ((64000000:ℕ):ℝ)/100000000
    norm_num
  · change (100000000/100000000)*(100000000/100000000) =
      (((100000000:ℕ):ℝ)/100000000)*(((100000000:ℕ):ℝ)/100000000)
    norm_num

theorem switch8 : (chart 8).Realizes rounded8 := by
  constructor
  · change 70000000/100000000 = ((70000000:ℕ):ℝ)/100000000
    norm_num
  · change (100000000/100000000)*(100000000/100000000) =
      (((100000000:ℕ):ℝ)/100000000)*(((100000000:ℕ):ℝ)/100000000)
    norm_num

theorem switch9 : (chart 9).Realizes rounded9 := by
  constructor
  · change 87000000/100000000 = ((87000000:ℕ):ℝ)/100000000
    norm_num
  · change (100000000/100000000)*(100000000/100000000) =
      (((100000000:ℕ):ℝ)/100000000)*(((100000000:ℕ):ℝ)/100000000)
    norm_num

theorem bare0 : (Switch.mk 20000000 100000000 100000000).Realizes exact0 := by
  constructor
  · change 20000000/100000000 = ((20000000:ℕ):ℝ)/100000000
    norm_num
  · change (1:ℝ) = (((100000000:ℕ):ℝ)/100000000)*(((100000000:ℕ):ℝ)/100000000)
    norm_num

theorem bare1 : (Switch.mk 50000000 100000000 100000000).Realizes exact1 := by
  constructor
  · change 50000000/100000000 = ((50000000:ℕ):ℝ)/100000000
    norm_num
  · change (1:ℝ) = (((100000000:ℕ):ℝ)/100000000)*(((100000000:ℕ):ℝ)/100000000)
    norm_num

theorem bare2 : (Switch.mk 75000000 100000000 100000000).Realizes exact2 := by
  constructor
  · change 75000000/100000000 = ((75000000:ℕ):ℝ)/100000000
    norm_num
  · change (1:ℝ) = (((100000000:ℕ):ℝ)/100000000)*(((100000000:ℕ):ℝ)/100000000)
    norm_num

theorem bare3 : (Switch.mk 90000000 100000000 100000000).Realizes exact3 := by
  constructor
  · change 90000000/100000000 = ((90000000:ℕ):ℝ)/100000000
    norm_num
  · change (1:ℝ) = (((100000000:ℕ):ℝ)/100000000)*(((100000000:ℕ):ℝ)/100000000)
    norm_num

theorem first_ok (i : BoundedLabel) : (first i).Realizes i.atom.p := by
  cases i
  · exact switch3
  · exact switch5
  · exact switch3
  · exact switch3
  · exact switch3
  · exact switch3
  · exact switch5
  · exact switch3
  · exact switch3
  · exact switch5
  · exact switch4
  · exact switch4
  · exact switch4
  · exact switch5
  · exact switch2
  · exact switch5
  · exact switch5
  · exact switch2
  · exact switch4
  · exact switch2
  · exact switch4
  · exact switch2
  · exact switch2
  · exact switch4
  · exact switch4
  · exact switch4
  · exact switch4
  · exact switch4
  · exact switch4
  · exact switch0
  · exact switch0
  · exact switch0
  · exact switch1
  · exact switch2
  · exact switch0
  · exact switch0
  · exact switch0
  · exact switch0
  · exact switch1
  · exact switch1
  · exact switch1
  · exact switch1
  · exact switch1
  · exact switch0

theorem second_ok (i : BoundedLabel) : (second i).Realizes i.atom.q := by
  cases i
  · exact switch3
  · exact switch5
  · exact switch3
  · exact switch3
  · exact switch3
  · exact switch3
  · exact switch5
  · exact switch3
  · exact switch3
  · exact switch5
  · exact switch6
  · exact switch6
  · exact switch6
  · exact switch5
  · exact switch8
  · exact switch5
  · exact switch5
  · exact switch8
  · exact switch6
  · exact switch8
  · exact switch6
  · exact switch8
  · exact switch8
  · exact switch6
  · exact switch6
  · exact switch6
  · exact switch6
  · exact switch6
  · exact switch6
  · exact switch7
  · exact switch7
  · exact switch7
  · exact switch9
  · exact switch8
  · exact switch7
  · exact switch7
  · exact switch7
  · exact switch7
  · exact switch9
  · exact switch9
  · exact switch9
  · exact switch9
  · exact switch9
  · exact switch7

theorem freeSwitch_ok (i : FreeLabel) : (freeSwitch i).Realizes i.atom.p := by
  cases i
  · exact bare2
  · exact bare2
  · exact bare2
  · exact bare3
  · exact bare3
  · exact bare3
  · exact bare3
  · exact bare3
  · exact bare3
  · exact bare0
  · exact bare0
  · exact bare1
  · exact bare1
  · exact bare0
  · exact bare0
  · exact bare0
  · exact bare0
  · exact bare0
  · exact bare1
  · exact bare1
  · exact bare1
  · exact bare1
  · exact bare1
  · exact bare1
  · exact bare1
  · exact bare2
  · exact bare2
  · exact bare2
  · exact bare2
  · exact bare2
  · exact bare2
  · exact bare2
  · exact bare2

end CQC.Cover.Boxes.Recorded.Scaling