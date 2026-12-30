import CQC.ClosedSubcover

/-! Geometry only. The premise in this file specifies the exact rows
that must be checked. The three joined rectangles overlap. In the top
one the subdivision changes on crossing z = 0.36875. -/
namespace CQC.Cover.Boxes.Recorded.Concrete.Combined
set_option maxRecDepth 65536
set_option maxHeartbeats 36000000

def selected : Finset Address :=
  {72,1023,1272,1273,1274,1275,1276,1277,1278,1279,
   1280,1281,1282,1288,1289,1290,1291,1297,1298,1306,1331}

def AllSelected : Prop := ∀ i ∈ selected, row i = true

theorem selected_size : selected.card = 21 := by decide +kernel

theorem rest_size : (unverified selected).card = 1732 := by
  rw [residual_count,selected_size]

theorem tile72 (h : AllSelected) : Band 26218159 26615565 27666666 28333333 :=
  Band.of_row 72 (h 72 (by decide))

theorem tile1023 (h : AllSelected) : Band 0 3642342 92810368 93184229 :=
  Band.of_row 1023 (h 1023 (by decide))

theorem tile1272 (h : AllSelected) : Band 0 1000000 36875000 37500000 :=
  Band.of_row 1272 (h 1272 (by decide))

theorem tile1273 (h : AllSelected) : Band 0 2000000 25000000 26250000 :=
  Band.of_row 1273 (h 1273 (by decide))

theorem tile1274 (h : AllSelected) : Band 0 2000000 36250000 36875000 :=
  Band.of_row 1274 (h 1274 (by decide))

theorem tile1275 (h : AllSelected) : Band 0 4000000 26250000 27500000 :=
  Band.of_row 1275 (h 1275 (by decide))

theorem tile1276 (h : AllSelected) : Band 0 4000000 27500000 28750000 :=
  Band.of_row 1276 (h 1276 (by decide))

theorem tile1277 (h : AllSelected) : Band 0 4000000 28750000 30000000 :=
  Band.of_row 1277 (h 1277 (by decide))

theorem tile1278 (h : AllSelected) : Band 0 4000000 30000000 31250000 :=
  Band.of_row 1278 (h 1278 (by decide))

theorem tile1279 (h : AllSelected) : Band 0 4000000 31250000 32500000 :=
  Band.of_row 1279 (h 1279 (by decide))

theorem tile1280 (h : AllSelected) : Band 0 4000000 32500000 35000000 :=
  Band.of_row 1280 (h 1280 (by decide))

theorem tile1281 (h : AllSelected) : Band 0 4000000 35000000 36250000 :=
  Band.of_row 1281 (h 1281 (by decide))

theorem tile1282 (h : AllSelected) : Band 0 4000000 37500000 40000000 :=
  Band.of_row 1282 (h 1282 (by decide))

theorem tile1288 (h : AllSelected) : Band 1000000 2000000 36875000 37500000 :=
  Band.of_row 1288 (h 1288 (by decide))

theorem tile1289 (h : AllSelected) : Band 2000000 4000000 25000000 26250000 :=
  Band.of_row 1289 (h 1289 (by decide))

theorem tile1290 (h : AllSelected) : Band 2000000 4000000 36250000 37500000 :=
  Band.of_row 1290 (h 1290 (by decide))

theorem tile1291 (h : AllSelected) : Band 4000000 8000000 25000000 26250000 :=
  Band.of_row 1291 (h 1291 (by decide))

theorem tile1297 (h : AllSelected) : Band 4000000 8000000 35000000 37500000 :=
  Band.of_row 1297 (h 1297 (by decide))

theorem tile1298 (h : AllSelected) : Band 4000000 8000000 37500000 40000000 :=
  Band.of_row 1298 (h 1298 (by decide))

theorem tile1306 (h : AllSelected) : Band 8000000 12000000 25000000 26250000 :=
  Band.of_row 1306 (h 1306 (by decide))

theorem tile1331 (h : AllSelected) : Band 12000000 16000000 25000000 26250000 :=
  Band.of_row 1331 (h 1331 (by decide))

/-- The lower strip extends to x = 0.16. -/
theorem bottom (h : AllSelected) : Band 0 16000000 25000000 26250000 :=
  ((tile1273 h).across (tile1289 h)).across
    ((tile1291 h).across ((tile1306 h).across (tile1331 h)))

/-- At z = 0.36875 the upper rectangle splits into two narrower ones. -/
theorem seam (h : AllSelected) : Band 0 4000000 36250000 37500000 :=
  ((tile1274 h).above ((tile1272 h).across (tile1288 h))).across (tile1290 h)

theorem topLeft (h : AllSelected) : Band 0 4000000 35000000 40000000 :=
  (tile1281 h).above ((seam h).above (tile1282 h))

/-- The full top strip extends to x = 0.08. -/
theorem top (h : AllSelected) : Band 0 8000000 35000000 40000000 :=
  (topLeft h).across ((tile1297 h).above (tile1298 h))

/-- For x at most 0.04 there is no gap from z = 0.25 to z = 0.40. -/
theorem side (h : AllSelected) : Band 0 4000000 25000000 40000000 := by
  have a := ((tile1273 h).across (tile1289 h)).above (tile1275 h)
  have b := (tile1276 h).above (tile1277 h)
  have c := ((tile1278 h).above (tile1279 h)).above (tile1280 h)
  exact (a.above b).above (c.above (topLeft h))

end CQC.Cover.Boxes.Recorded.Concrete.Combined
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.selected_size
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.rest_size
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile72
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile1023
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile1272
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile1273
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile1274
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile1275
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile1276
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile1277
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile1278
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile1279
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile1280
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile1281
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile1282
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile1288
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile1289
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile1290
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile1291
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile1297
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile1298
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile1306
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.tile1331
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.bottom
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.seam
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.topLeft
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.top
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.side
