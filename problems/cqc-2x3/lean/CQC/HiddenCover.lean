import CQC.HiddenCertData

/-! Each square of side 1/8 is checked by the Lean kernel. Joining the
64 results is independent of the tests at coarser scales. -/

namespace CQC.Hidden.Cert

theorem combine {k i j n : Nat}
    (a : check k (2*i) (2*j) (2*n+1) = true)
    (b : check k (2*i) (2*j+1) (2*n+1) = true)
    (c : check k (2*i+1) (2*j) (2*n+1) = true)
    (d : check k (2*i+1) (2*j+1) (2*n+1) = true) :
    check (k+1) i j n = true := by
  rw [check,a,b,c,d]
  simp

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

private theorem cell00 : check 4 0 0 7 = true := by decide +kernel

private theorem cell01 : check 4 0 1 7 = true := by decide +kernel

private theorem cell02 : check 4 0 2 7 = true := by decide +kernel

private theorem cell03 : check 4 0 3 7 = true := by decide +kernel

private theorem cell04 : check 4 0 4 7 = true := by decide +kernel

private theorem cell05 : check 4 0 5 7 = true := by decide +kernel

private theorem cell06 : check 4 0 6 7 = true := by decide +kernel

private theorem cell07 : check 4 0 7 7 = true := by decide +kernel

private theorem cell10 : check 4 1 0 7 = true := by decide +kernel

private theorem cell11 : check 4 1 1 7 = true := by decide +kernel

private theorem cell12 : check 4 1 2 7 = true := by decide +kernel

private theorem cell13 : check 4 1 3 7 = true := by decide +kernel

private theorem cell14 : check 4 1 4 7 = true := by decide +kernel

private theorem cell15 : check 4 1 5 7 = true := by decide +kernel

private theorem cell16 : check 4 1 6 7 = true := by decide +kernel

private theorem cell17 : check 4 1 7 7 = true := by decide +kernel

private theorem cell20 : check 4 2 0 7 = true := by decide +kernel

private theorem cell21 : check 4 2 1 7 = true := by decide +kernel

private theorem cell22 : check 4 2 2 7 = true := by decide +kernel

private theorem cell23 : check 4 2 3 7 = true := by decide +kernel

private theorem cell24 : check 4 2 4 7 = true := by decide +kernel

private theorem cell25 : check 4 2 5 7 = true := by decide +kernel

private theorem cell26 : check 4 2 6 7 = true := by decide +kernel

private theorem cell27 : check 4 2 7 7 = true := by decide +kernel

private theorem cell30 : check 4 3 0 7 = true := by decide +kernel

private theorem cell31 : check 4 3 1 7 = true := by decide +kernel

private theorem cell32 : check 4 3 2 7 = true := by decide +kernel

private theorem cell33 : check 4 3 3 7 = true := by decide +kernel

private theorem cell34 : check 4 3 4 7 = true := by decide +kernel

private theorem cell35 : check 4 3 5 7 = true := by decide +kernel

private theorem cell36 : check 4 3 6 7 = true := by decide +kernel

private theorem cell37 : check 4 3 7 7 = true := by decide +kernel

private theorem cell40 : check 4 4 0 7 = true := by decide +kernel

private theorem cell41 : check 4 4 1 7 = true := by decide +kernel

private theorem cell42 : check 4 4 2 7 = true := by decide +kernel

private theorem cell43 : check 4 4 3 7 = true := by decide +kernel

private theorem cell44 : check 4 4 4 7 = true := by decide +kernel

private theorem cell45 : check 4 4 5 7 = true := by decide +kernel

private theorem cell46 : check 4 4 6 7 = true := by decide +kernel

private theorem cell47 : check 4 4 7 7 = true := by decide +kernel

private theorem cell50 : check 4 5 0 7 = true := by decide +kernel

private theorem cell51 : check 4 5 1 7 = true := by decide +kernel

private theorem cell52 : check 4 5 2 7 = true := by decide +kernel

private theorem cell53 : check 4 5 3 7 = true := by decide +kernel

private theorem cell54 : check 4 5 4 7 = true := by decide +kernel

private theorem cell55 : check 4 5 5 7 = true := by decide +kernel

private theorem cell56 : check 4 5 6 7 = true := by decide +kernel

private theorem cell57 : check 4 5 7 7 = true := by decide +kernel

private theorem cell60 : check 4 6 0 7 = true := by decide +kernel

private theorem cell61 : check 4 6 1 7 = true := by decide +kernel

private theorem cell62 : check 4 6 2 7 = true := by decide +kernel

private theorem cell63 : check 4 6 3 7 = true := by decide +kernel

private theorem cell64 : check 4 6 4 7 = true := by decide +kernel

private theorem cell65 : check 4 6 5 7 = true := by decide +kernel

private theorem cell66 : check 4 6 6 7 = true := by decide +kernel

private theorem cell67 : check 4 6 7 7 = true := by decide +kernel

private theorem cell70 : check 4 7 0 7 = true := by decide +kernel

private theorem cell71 : check 4 7 1 7 = true := by decide +kernel

private theorem cell72 : check 4 7 2 7 = true := by decide +kernel

private theorem cell73 : check 4 7 3 7 = true := by decide +kernel

private theorem cell74 : check 4 7 4 7 = true := by decide +kernel

private theorem cell75 : check 4 7 5 7 = true := by decide +kernel

private theorem cell76 : check 4 7 6 7 = true := by decide +kernel

private theorem cell77 : check 4 7 7 7 = true := by decide +kernel

private theorem quarter00 : check 5 0 0 3 = true :=
  combine (k := 4) (i := 0) (j := 0) (n := 3) cell00 cell01 cell10 cell11

private theorem quarter01 : check 5 0 1 3 = true :=
  combine (k := 4) (i := 0) (j := 1) (n := 3) cell02 cell03 cell12 cell13

private theorem quarter02 : check 5 0 2 3 = true :=
  combine (k := 4) (i := 0) (j := 2) (n := 3) cell04 cell05 cell14 cell15

private theorem quarter03 : check 5 0 3 3 = true :=
  combine (k := 4) (i := 0) (j := 3) (n := 3) cell06 cell07 cell16 cell17

private theorem quarter10 : check 5 1 0 3 = true :=
  combine (k := 4) (i := 1) (j := 0) (n := 3) cell20 cell21 cell30 cell31

private theorem quarter11 : check 5 1 1 3 = true :=
  combine (k := 4) (i := 1) (j := 1) (n := 3) cell22 cell23 cell32 cell33

private theorem quarter12 : check 5 1 2 3 = true :=
  combine (k := 4) (i := 1) (j := 2) (n := 3) cell24 cell25 cell34 cell35

private theorem quarter13 : check 5 1 3 3 = true :=
  combine (k := 4) (i := 1) (j := 3) (n := 3) cell26 cell27 cell36 cell37

private theorem quarter20 : check 5 2 0 3 = true :=
  combine (k := 4) (i := 2) (j := 0) (n := 3) cell40 cell41 cell50 cell51

private theorem quarter21 : check 5 2 1 3 = true :=
  combine (k := 4) (i := 2) (j := 1) (n := 3) cell42 cell43 cell52 cell53

private theorem quarter22 : check 5 2 2 3 = true :=
  combine (k := 4) (i := 2) (j := 2) (n := 3) cell44 cell45 cell54 cell55

private theorem quarter23 : check 5 2 3 3 = true :=
  combine (k := 4) (i := 2) (j := 3) (n := 3) cell46 cell47 cell56 cell57

private theorem quarter30 : check 5 3 0 3 = true :=
  combine (k := 4) (i := 3) (j := 0) (n := 3) cell60 cell61 cell70 cell71

private theorem quarter31 : check 5 3 1 3 = true :=
  combine (k := 4) (i := 3) (j := 1) (n := 3) cell62 cell63 cell72 cell73

private theorem quarter32 : check 5 3 2 3 = true :=
  combine (k := 4) (i := 3) (j := 2) (n := 3) cell64 cell65 cell74 cell75

private theorem quarter33 : check 5 3 3 3 = true :=
  combine (k := 4) (i := 3) (j := 3) (n := 3) cell66 cell67 cell76 cell77

private theorem half00 : check 6 0 0 1 = true :=
  combine (k := 5) (i := 0) (j := 0) (n := 1) quarter00 quarter01 quarter10 quarter11

private theorem half01 : check 6 0 1 1 = true :=
  combine (k := 5) (i := 0) (j := 1) (n := 1) quarter02 quarter03 quarter12 quarter13

private theorem half10 : check 6 1 0 1 = true :=
  combine (k := 5) (i := 1) (j := 0) (n := 1) quarter20 quarter21 quarter30 quarter31

private theorem half11 : check 6 1 1 1 = true :=
  combine (k := 5) (i := 1) (j := 1) (n := 1) quarter22 quarter23 quarter32 quarter33

theorem complete : check 7 0 0 0 = true :=
  combine (k := 6) (i := 0) (j := 0) (n := 0) half00 half01 half10 half11

end CQC.Hidden.Cert
