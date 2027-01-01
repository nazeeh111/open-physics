import CQC.StripUnion

/-! The 80 consecutive addresses of U01 have a rectangular union.
All endpoints in Band are integers measured in units of 10⁻⁸.
The premise s is the exact finite verification, including both tests.
The geometry never infers a numerical test from membership or a count. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.FirstSector
open CQC.Cover.Physical CQC.Cover.Relative CQC.Cover.Rigidity CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 131072
set_option maxHeartbeats 250000000

theorem cover (s : Segment 1272 1352) : Band 0 16000000 25000000 50000000 := by
  have r1272 : Band 0 1000000 36875000 37500000 :=
    Band.of_row 1272 (s 1272 (by decide) (by decide))
  have r1273 : Band 0 2000000 25000000 26250000 :=
    Band.of_row 1273 (s 1273 (by decide) (by decide))
  have r1274 : Band 0 2000000 36250000 36875000 :=
    Band.of_row 1274 (s 1274 (by decide) (by decide))
  have r1275 : Band 0 4000000 26250000 27500000 :=
    Band.of_row 1275 (s 1275 (by decide) (by decide))
  have r1276 : Band 0 4000000 27500000 28750000 :=
    Band.of_row 1276 (s 1276 (by decide) (by decide))
  have r1277 : Band 0 4000000 28750000 30000000 :=
    Band.of_row 1277 (s 1277 (by decide) (by decide))
  have r1278 : Band 0 4000000 30000000 31250000 :=
    Band.of_row 1278 (s 1278 (by decide) (by decide))
  have r1279 : Band 0 4000000 31250000 32500000 :=
    Band.of_row 1279 (s 1279 (by decide) (by decide))
  have r1280 : Band 0 4000000 32500000 35000000 :=
    Band.of_row 1280 (s 1280 (by decide) (by decide))
  have r1281 : Band 0 4000000 35000000 36250000 :=
    Band.of_row 1281 (s 1281 (by decide) (by decide))
  have r1282 : Band 0 4000000 37500000 40000000 :=
    Band.of_row 1282 (s 1282 (by decide) (by decide))
  have r1283 : Band 0 4000000 40000000 42500000 :=
    Band.of_row 1283 (s 1283 (by decide) (by decide))
  have r1284 : Band 0 4000000 42500000 45000000 :=
    Band.of_row 1284 (s 1284 (by decide) (by decide))
  have r1285 : Band 0 4000000 45000000 47500000 :=
    Band.of_row 1285 (s 1285 (by decide) (by decide))
  have r1286 : Band 0 4000000 47500000 48750000 :=
    Band.of_row 1286 (s 1286 (by decide) (by decide))
  have r1287 : Band 0 4000000 48750000 50000000 :=
    Band.of_row 1287 (s 1287 (by decide) (by decide))
  have r1288 : Band 1000000 2000000 36875000 37500000 :=
    Band.of_row 1288 (s 1288 (by decide) (by decide))
  have r1289 : Band 2000000 4000000 25000000 26250000 :=
    Band.of_row 1289 (s 1289 (by decide) (by decide))
  have r1290 : Band 2000000 4000000 36250000 37500000 :=
    Band.of_row 1290 (s 1290 (by decide) (by decide))
  have r1291 : Band 4000000 8000000 25000000 26250000 :=
    Band.of_row 1291 (s 1291 (by decide) (by decide))
  have r1292 : Band 4000000 8000000 26250000 27500000 :=
    Band.of_row 1292 (s 1292 (by decide) (by decide))
  have r1293 : Band 4000000 8000000 27500000 28750000 :=
    Band.of_row 1293 (s 1293 (by decide) (by decide))
  have r1294 : Band 4000000 8000000 28750000 30000000 :=
    Band.of_row 1294 (s 1294 (by decide) (by decide))
  have r1295 : Band 4000000 8000000 30000000 32500000 :=
    Band.of_row 1295 (s 1295 (by decide) (by decide))
  have r1296 : Band 4000000 8000000 32500000 35000000 :=
    Band.of_row 1296 (s 1296 (by decide) (by decide))
  have r1297 : Band 4000000 8000000 35000000 37500000 :=
    Band.of_row 1297 (s 1297 (by decide) (by decide))
  have r1298 : Band 4000000 8000000 37500000 40000000 :=
    Band.of_row 1298 (s 1298 (by decide) (by decide))
  have r1299 : Band 4000000 8000000 40000000 42500000 :=
    Band.of_row 1299 (s 1299 (by decide) (by decide))
  have r1300 : Band 4000000 8000000 42500000 45000000 :=
    Band.of_row 1300 (s 1300 (by decide) (by decide))
  have r1301 : Band 4000000 8000000 45000000 47500000 :=
    Band.of_row 1301 (s 1301 (by decide) (by decide))
  have r1302 : Band 4000000 8000000 47500000 50000000 :=
    Band.of_row 1302 (s 1302 (by decide) (by decide))
  have r1303 : Band 8000000 10000000 46250000 47500000 :=
    Band.of_row 1303 (s 1303 (by decide) (by decide))
  have r1304 : Band 8000000 10000000 47500000 48750000 :=
    Band.of_row 1304 (s 1304 (by decide) (by decide))
  have r1305 : Band 8000000 10000000 48750000 50000000 :=
    Band.of_row 1305 (s 1305 (by decide) (by decide))
  have r1306 : Band 8000000 12000000 25000000 26250000 :=
    Band.of_row 1306 (s 1306 (by decide) (by decide))
  have r1307 : Band 8000000 12000000 26250000 27500000 :=
    Band.of_row 1307 (s 1307 (by decide) (by decide))
  have r1308 : Band 8000000 12000000 27500000 28750000 :=
    Band.of_row 1308 (s 1308 (by decide) (by decide))
  have r1309 : Band 8000000 12000000 28750000 30000000 :=
    Band.of_row 1309 (s 1309 (by decide) (by decide))
  have r1310 : Band 8000000 12000000 30000000 31250000 :=
    Band.of_row 1310 (s 1310 (by decide) (by decide))
  have r1311 : Band 8000000 12000000 31250000 32500000 :=
    Band.of_row 1311 (s 1311 (by decide) (by decide))
  have r1312 : Band 8000000 12000000 32500000 35000000 :=
    Band.of_row 1312 (s 1312 (by decide) (by decide))
  have r1313 : Band 8000000 12000000 35000000 37500000 :=
    Band.of_row 1313 (s 1313 (by decide) (by decide))
  have r1314 : Band 8000000 12000000 37500000 40000000 :=
    Band.of_row 1314 (s 1314 (by decide) (by decide))
  have r1315 : Band 8000000 12000000 40000000 42500000 :=
    Band.of_row 1315 (s 1315 (by decide) (by decide))
  have r1316 : Band 8000000 12000000 42500000 45000000 :=
    Band.of_row 1316 (s 1316 (by decide) (by decide))
  have r1317 : Band 8000000 12000000 45000000 46250000 :=
    Band.of_row 1317 (s 1317 (by decide) (by decide))
  have r1318 : Band 10000000 12000000 46250000 47500000 :=
    Band.of_row 1318 (s 1318 (by decide) (by decide))
  have r1319 : Band 10000000 12000000 47500000 48750000 :=
    Band.of_row 1319 (s 1319 (by decide) (by decide))
  have r1320 : Band 10000000 12000000 48750000 50000000 :=
    Band.of_row 1320 (s 1320 (by decide) (by decide))
  have r1321 : Band 12000000 14000000 30000000 31250000 :=
    Band.of_row 1321 (s 1321 (by decide) (by decide))
  have r1322 : Band 12000000 14000000 31250000 32500000 :=
    Band.of_row 1322 (s 1322 (by decide) (by decide))
  have r1323 : Band 12000000 14000000 32500000 33750000 :=
    Band.of_row 1323 (s 1323 (by decide) (by decide))
  have r1324 : Band 12000000 14000000 33750000 35000000 :=
    Band.of_row 1324 (s 1324 (by decide) (by decide))
  have r1325 : Band 12000000 14000000 42500000 43750000 :=
    Band.of_row 1325 (s 1325 (by decide) (by decide))
  have r1326 : Band 12000000 14000000 43750000 45000000 :=
    Band.of_row 1326 (s 1326 (by decide) (by decide))
  have r1327 : Band 12000000 14000000 45000000 46250000 :=
    Band.of_row 1327 (s 1327 (by decide) (by decide))
  have r1328 : Band 12000000 14000000 46250000 47500000 :=
    Band.of_row 1328 (s 1328 (by decide) (by decide))
  have r1329 : Band 12000000 14000000 47500000 48750000 :=
    Band.of_row 1329 (s 1329 (by decide) (by decide))
  have r1330 : Band 12000000 14000000 48750000 50000000 :=
    Band.of_row 1330 (s 1330 (by decide) (by decide))
  have r1331 : Band 12000000 16000000 25000000 26250000 :=
    Band.of_row 1331 (s 1331 (by decide) (by decide))
  have r1332 : Band 12000000 16000000 26250000 27500000 :=
    Band.of_row 1332 (s 1332 (by decide) (by decide))
  have r1333 : Band 12000000 16000000 27500000 28750000 :=
    Band.of_row 1333 (s 1333 (by decide) (by decide))
  have r1334 : Band 12000000 16000000 28750000 30000000 :=
    Band.of_row 1334 (s 1334 (by decide) (by decide))
  have r1335 : Band 12000000 16000000 35000000 36250000 :=
    Band.of_row 1335 (s 1335 (by decide) (by decide))
  have r1336 : Band 12000000 16000000 36250000 37500000 :=
    Band.of_row 1336 (s 1336 (by decide) (by decide))
  have r1337 : Band 12000000 16000000 37500000 40000000 :=
    Band.of_row 1337 (s 1337 (by decide) (by decide))
  have r1338 : Band 12000000 16000000 40000000 41250000 :=
    Band.of_row 1338 (s 1338 (by decide) (by decide))
  have r1339 : Band 12000000 16000000 41250000 42500000 :=
    Band.of_row 1339 (s 1339 (by decide) (by decide))
  have r1340 : Band 14000000 16000000 30000000 31250000 :=
    Band.of_row 1340 (s 1340 (by decide) (by decide))
  have r1341 : Band 14000000 16000000 31250000 32500000 :=
    Band.of_row 1341 (s 1341 (by decide) (by decide))
  have r1342 : Band 14000000 16000000 32500000 33750000 :=
    Band.of_row 1342 (s 1342 (by decide) (by decide))
  have r1343 : Band 14000000 16000000 33750000 35000000 :=
    Band.of_row 1343 (s 1343 (by decide) (by decide))
  have r1344 : Band 14000000 16000000 42500000 43750000 :=
    Band.of_row 1344 (s 1344 (by decide) (by decide))
  have r1345 : Band 14000000 16000000 43750000 45000000 :=
    Band.of_row 1345 (s 1345 (by decide) (by decide))
  have r1346 : Band 14000000 16000000 45000000 46250000 :=
    Band.of_row 1346 (s 1346 (by decide) (by decide))
  have r1347 : Band 14000000 16000000 46250000 47500000 :=
    Band.of_row 1347 (s 1347 (by decide) (by decide))
  have r1348 : Band 14000000 16000000 47500000 48125000 :=
    Band.of_row 1348 (s 1348 (by decide) (by decide))
  have r1349 : Band 14000000 16000000 48125000 48750000 :=
    Band.of_row 1349 (s 1349 (by decide) (by decide))
  have r1350 : Band 14000000 16000000 48750000 49375000 :=
    Band.of_row 1350 (s 1350 (by decide) (by decide))
  have r1351 : Band 14000000 16000000 49375000 50000000 :=
    Band.of_row 1351 (s 1351 (by decide) (by decide))
  have join1 : Band 2000000 8000000 25000000 26250000 := r1289.across r1291
  have join2 : Band 0 8000000 25000000 26250000 := r1273.across join1
  have join3 : Band 0 8000000 26250000 27500000 := r1275.across r1292
  have join4 : Band 0 8000000 25000000 27500000 := join2.above join3
  have join5 : Band 0 8000000 27500000 28750000 := r1276.across r1293
  have join6 : Band 0 8000000 28750000 30000000 := r1277.across r1294
  have join7 : Band 0 8000000 27500000 30000000 := join5.above join6
  have join8 : Band 0 8000000 25000000 30000000 := join4.above join7
  have join9 : Band 0 4000000 30000000 32500000 := r1278.above r1279
  have join10 : Band 0 8000000 30000000 32500000 := join9.across r1295
  have join11 : Band 0 8000000 32500000 35000000 := r1280.across r1296
  have join12 : Band 0 8000000 30000000 35000000 := join10.above join11
  have join13 : Band 0 2000000 36875000 37500000 := r1272.across r1288
  have join14 : Band 0 2000000 36250000 37500000 := r1274.above join13
  have join15 : Band 0 4000000 36250000 37500000 := join14.across r1290
  have join16 : Band 0 4000000 35000000 37500000 := r1281.above join15
  have join17 : Band 0 8000000 35000000 37500000 := join16.across r1297
  have join18 : Band 0 8000000 30000000 37500000 := join12.above join17
  have join19 : Band 0 8000000 25000000 37500000 := join8.above join18
  have join20 : Band 8000000 12000000 26250000 28750000 := r1307.above r1308
  have join21 : Band 8000000 12000000 25000000 28750000 := r1306.above join20
  have join22 : Band 12000000 16000000 26250000 28750000 := r1332.above r1333
  have join23 : Band 12000000 16000000 25000000 28750000 := r1331.above join22
  have join24 : Band 8000000 16000000 25000000 28750000 := join21.across join23
  have join25 : Band 8000000 16000000 28750000 30000000 := r1309.across r1334
  have join26 : Band 12000000 16000000 30000000 31250000 := r1321.across r1340
  have join27 : Band 8000000 16000000 30000000 31250000 := r1310.across join26
  have join28 : Band 8000000 16000000 28750000 31250000 := join25.above join27
  have join29 : Band 8000000 16000000 25000000 31250000 := join24.above join28
  have join30 : Band 12000000 16000000 31250000 32500000 := r1322.across r1341
  have join31 : Band 8000000 16000000 31250000 32500000 := r1311.across join30
  have join32 : Band 12000000 14000000 32500000 35000000 := r1323.above r1324
  have join33 : Band 8000000 14000000 32500000 35000000 := r1312.across join32
  have join34 : Band 14000000 16000000 32500000 35000000 := r1342.above r1343
  have join35 : Band 8000000 16000000 32500000 35000000 := join33.across join34
  have join36 : Band 12000000 16000000 35000000 37500000 := r1335.above r1336
  have join37 : Band 8000000 16000000 35000000 37500000 := r1313.across join36
  have join38 : Band 8000000 16000000 32500000 37500000 := join35.above join37
  have join39 : Band 8000000 16000000 31250000 37500000 := join31.above join38
  have join40 : Band 8000000 16000000 25000000 37500000 := join29.above join39
  have join41 : Band 0 16000000 25000000 37500000 := join19.across join40
  have join42 : Band 0 4000000 40000000 45000000 := r1283.above r1284
  have join43 : Band 0 4000000 37500000 45000000 := r1282.above join42
  have join44 : Band 4000000 8000000 40000000 45000000 := r1299.above r1300
  have join45 : Band 4000000 8000000 37500000 45000000 := r1298.above join44
  have join46 : Band 0 8000000 37500000 45000000 := join43.across join45
  have join47 : Band 0 8000000 45000000 47500000 := r1285.across r1301
  have join48 : Band 0 4000000 47500000 50000000 := r1286.above r1287
  have join49 : Band 0 8000000 47500000 50000000 := join48.across r1302
  have join50 : Band 0 8000000 45000000 50000000 := join47.above join49
  have join51 : Band 0 8000000 37500000 50000000 := join46.above join50
  have join52 : Band 8000000 12000000 37500000 42500000 := r1314.above r1315
  have join53 : Band 8000000 12000000 42500000 46250000 := r1316.above r1317
  have join54 : Band 8000000 12000000 37500000 46250000 := join52.above join53
  have join55 : Band 8000000 10000000 47500000 50000000 := r1304.above r1305
  have join56 : Band 8000000 10000000 46250000 50000000 := r1303.above join55
  have join57 : Band 10000000 12000000 47500000 50000000 := r1319.above r1320
  have join58 : Band 10000000 12000000 46250000 50000000 := r1318.above join57
  have join59 : Band 8000000 12000000 46250000 50000000 := join56.across join58
  have join60 : Band 8000000 12000000 37500000 50000000 := join54.above join59
  have join61 : Band 0 12000000 37500000 50000000 := join51.across join60
  have join62 : Band 12000000 16000000 37500000 41250000 := r1337.above r1338
  have join63 : Band 12000000 16000000 42500000 43750000 := r1325.across r1344
  have join64 : Band 12000000 16000000 41250000 43750000 := r1339.above join63
  have join65 : Band 12000000 16000000 37500000 43750000 := join62.above join64
  have join66 : Band 12000000 16000000 43750000 45000000 := r1326.across r1345
  have join67 : Band 12000000 16000000 45000000 46250000 := r1327.across r1346
  have join68 : Band 12000000 16000000 43750000 46250000 := join66.above join67
  have join69 : Band 12000000 16000000 37500000 46250000 := join65.above join68
  have join70 : Band 12000000 16000000 46250000 47500000 := r1328.across r1347
  have join71 : Band 14000000 16000000 47500000 48750000 := r1348.above r1349
  have join72 : Band 12000000 16000000 47500000 48750000 := r1329.across join71
  have join73 : Band 12000000 16000000 46250000 48750000 := join70.above join72
  have join74 : Band 14000000 16000000 48750000 50000000 := r1350.above r1351
  have join75 : Band 12000000 16000000 48750000 50000000 := r1330.across join74
  have join76 : Band 12000000 16000000 46250000 50000000 := join73.above join75
  have join77 : Band 12000000 16000000 37500000 50000000 := join69.above join76
  have join78 : Band 0 16000000 37500000 50000000 := join61.across join77
  have join79 : Band 0 16000000 25000000 50000000 := join41.above join78
  exact join79

variable {Q R : Setting} {M : Mat AB}

theorem quantitative (s : Segment 1272 1352) (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ≤ 4/25)
    (hz : largeMean Q R M ∈ Set.Icc (1/4) (1/2)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤ quantum M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  apply (cover s).classified hp hs
  · norm_num [Geometry.coord] at hx ⊢
    exact ⟨(mean_order Q R M).1,hx⟩
  norm_num [Geometry.coord] at hz ⊢
  exact hz

theorem product (s : Segment 1272 1352) (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ≤ 4/25)
    (hz : largeMean Q R M ∈ Set.Icc (1/4) (1/2)) :
    1/6400000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M := by
  rw [show (1:ℝ)/6400000000 = 1/400000000 * (1/16) by norm_num]
  exact product_at hs (by norm_num) (quantitative s hp hs hx hz).1
    (Combined.weight (Bloch.mean_bound hp.1 hs) hz.1)

theorem relative (s : Segment 1272 1352) (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ≤ 4/25)
    (hz : largeMean Q R M ∈ Set.Icc (1/4) (1/2)) :
    let t := 1/400000000 * (smallMean Q R M)^2 * (1-(1/2:ℝ)^2)
    t / (1+t) * quantum M ≤ defect Q R M :=
  CQC.Cover.Relative.uniform hs (by norm_num : (0:ℝ) ≤ 1/400000000)
    (mean_order Q R M).1 (by norm_num : (1:ℝ)/2 ≤ 1)
    le_rfl hz.2 (quantitative s hp hs hx hz).1

end CQC.Cover.Boxes.Recorded.Concrete.FirstSector
#print axioms CQC.Cover.Boxes.Recorded.Concrete.FirstSector.cover
#print axioms CQC.Cover.Boxes.Recorded.Concrete.FirstSector.quantitative
#print axioms CQC.Cover.Boxes.Recorded.Concrete.FirstSector.product
#print axioms CQC.Cover.Boxes.Recorded.Concrete.FirstSector.relative
