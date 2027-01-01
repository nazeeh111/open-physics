import CQC.RowIntervals

/-! Exact geometric consequences of the 327-address list. This module
works entirely with the rectangle endpoints. Membership of a point in
the union is independent of the two arithmetic predicates on an address.
The public aggregate supplies those predicates in a separate build. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Reach
set_option maxRecDepth 131072
set_option maxHeartbeats 250000000

noncomputable def ids : List Address := [0,8,72,992,1022,1023,1272,1273,1274,1275,1276,1277,1278,1279,1280,1281,1282,1283,1284,1285,1286,1287,1288,1289,1290,1291,1292,1293,1294,1295,1296,1297,1298,1299,1300,1301,1302,1303,1304,1305,1306,1307,1308,1309,1310,1311,1312,1313,1314,1315,1316,1317,1318,1319,1320,1321,1322,1323,1324,1325,1326,1327,1328,1329,1330,1331,1332,1333,1334,1335,1336,1337,1338,1339,1340,1341,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371,1372,1373,1374,1375,1376,1377,1378,1379,1380,1381,1382,1383,1384,1385,1386,1387,1388,1389,1390,1391,1392,1393,1394,1395,1396,1397,1398,1399,1400,1401,1402,1403,1404,1405,1406,1407,1408,1409,1410,1411,1412,1413,1414,1415,1416,1417,1418,1419,1420,1421,1422,1423,1424,1425,1426,1427,1428,1429,1430,1431,1432,1433,1434,1435,1436,1437,1438,1439,1440,1442,1443,1444,1445,1446,1447,1448,1450,1451,1452,1453,1454,1455,1456,1457,1458,1459,1460,1461,1462,1463,1464,1466,1468,1469,1470,1471,1472,1473,1474,1475,1476,1477,1478,1479,1480,1481,1482,1483,1484,1485,1486,1487,1488,1489,1490,1491,1496,1497,1498,1499,1500,1501,1502,1503,1504,1505,1509,1511,1512,1513,1514,1515,1516,1517,1518,1519,1520,1521,1522,1523,1524,1525,1529,1530,1531,1532,1533,1534,1535,1537,1538,1539,1543,1545,1546,1547,1548,1550,1552,1564,1565,1568,1572,1578,1580,1582,1583,1591,1593,1595,1604,1606,1619,1625,1644,1645,1647,1652,1674,1675,1676,1681,1699,1715,1716,1717,1718,1719,1720,1721,1722,1723,1724,1725,1726,1727,1728,1729,1730,1731,1732,1733,1734,1735,1736,1737,1738,1739,1740,1741,1742,1743,1744,1745,1746,1747,1748,1749,1750,1751,1752]

def located (x z : ℝ) : Prop :=
  ∃ i : Address, i ∈ ids ∧
    x ∈ Set.Icc (Geometry.coord (Index.entry i).region.left)
      (Geometry.coord (Index.entry i).region.right) ∧
    z ∈ Set.Icc (Geometry.coord (Index.entry i).region.low)
      (Geometry.coord (Index.entry i).region.high)

def Band (l r b t : ℕ) : Prop :=
  ∀ x z : ℝ, x ∈ Set.Icc (Geometry.coord l) (Geometry.coord r) →
    z ∈ Set.Icc (Geometry.coord b) (Geometry.coord t) → located x z

namespace Band

theorem one (i : Address) (hi : i ∈ ids) :
    Band (Index.entry i).region.left (Index.entry i).region.right
      (Index.entry i).region.low (Index.entry i).region.high :=
  fun _ _ hx hz => ⟨i,hi,hx,hz⟩

variable {l r b t c : ℕ}

theorem across (a : Band l c b t) (d : Band c r b t) : Band l r b t := by
  intro x z hx hz
  rcases le_total x (Geometry.coord c) with hc | hc
  · exact a x z ⟨hx.1,hc⟩ hz
  exact d x z ⟨hc,hx.2⟩ hz

theorem above (a : Band l r b c) (d : Band l r c t) : Band l r b t := by
  intro x z hx hz
  rcases le_total z (Geometry.coord c) with hc | hc
  · exact a x z hx ⟨hz.1,hc⟩
  exact d x z hx ⟨hc,hz.2⟩

end Band

theorem tip : Band 21500000 22641509 21250000 25000000 := by
  have r1750 : Band 21500000 22641509 21250000 22500000 :=
    Band.one 1750 (by decide +kernel)
  have r1751 : Band 21500000 22641509 22500000 23750000 :=
    Band.one 1751 (by decide +kernel)
  have r1752 : Band 21500000 22641509 23750000 25000000 :=
    Band.one 1752 (by decide +kernel)
  have step1 : Band 21500000 22641509 22500000 25000000 := r1751.above r1752
  have step2 : Band 21500000 22641509 21250000 25000000 := r1750.above step1
  exact step2

theorem base : Band 0 21500000 20000000 25000000 := by
  have r1715 : Band 0 4000000 20000000 21250000 :=
    Band.one 1715 (by decide +kernel)
  have r1716 : Band 0 4000000 21250000 22500000 :=
    Band.one 1716 (by decide +kernel)
  have r1717 : Band 0 4000000 22500000 23750000 :=
    Band.one 1717 (by decide +kernel)
  have r1718 : Band 0 4000000 23750000 25000000 :=
    Band.one 1718 (by decide +kernel)
  have r1719 : Band 4000000 8000000 20000000 21250000 :=
    Band.one 1719 (by decide +kernel)
  have r1720 : Band 4000000 8000000 21250000 22500000 :=
    Band.one 1720 (by decide +kernel)
  have r1721 : Band 4000000 8000000 22500000 23750000 :=
    Band.one 1721 (by decide +kernel)
  have r1722 : Band 4000000 8000000 23750000 25000000 :=
    Band.one 1722 (by decide +kernel)
  have r1723 : Band 8000000 12000000 20000000 21250000 :=
    Band.one 1723 (by decide +kernel)
  have r1724 : Band 8000000 12000000 21250000 22500000 :=
    Band.one 1724 (by decide +kernel)
  have r1725 : Band 8000000 12000000 22500000 23750000 :=
    Band.one 1725 (by decide +kernel)
  have r1726 : Band 8000000 12000000 23750000 25000000 :=
    Band.one 1726 (by decide +kernel)
  have r1727 : Band 12000000 14000000 20000000 21250000 :=
    Band.one 1727 (by decide +kernel)
  have r1728 : Band 12000000 14000000 21250000 22500000 :=
    Band.one 1728 (by decide +kernel)
  have r1729 : Band 12000000 16000000 22500000 23750000 :=
    Band.one 1729 (by decide +kernel)
  have r1730 : Band 12000000 16000000 23750000 25000000 :=
    Band.one 1730 (by decide +kernel)
  have r1731 : Band 14000000 15000000 20000000 20625000 :=
    Band.one 1731 (by decide +kernel)
  have r1732 : Band 14000000 16000000 20625000 21250000 :=
    Band.one 1732 (by decide +kernel)
  have r1733 : Band 14000000 16000000 21250000 22500000 :=
    Band.one 1733 (by decide +kernel)
  have r1734 : Band 15000000 16000000 20000000 20625000 :=
    Band.one 1734 (by decide +kernel)
  have r1735 : Band 16000000 18000000 20000000 20625000 :=
    Band.one 1735 (by decide +kernel)
  have r1736 : Band 16000000 18000000 20625000 21250000 :=
    Band.one 1736 (by decide +kernel)
  have r1737 : Band 16000000 18000000 21250000 22500000 :=
    Band.one 1737 (by decide +kernel)
  have r1738 : Band 16000000 18000000 22500000 23750000 :=
    Band.one 1738 (by decide +kernel)
  have r1739 : Band 16000000 18000000 23750000 25000000 :=
    Band.one 1739 (by decide +kernel)
  have r1740 : Band 18000000 20000000 20000000 20625000 :=
    Band.one 1740 (by decide +kernel)
  have r1741 : Band 18000000 20000000 20625000 21250000 :=
    Band.one 1741 (by decide +kernel)
  have r1742 : Band 18000000 20000000 21250000 21875000 :=
    Band.one 1742 (by decide +kernel)
  have r1743 : Band 18000000 20000000 21875000 22500000 :=
    Band.one 1743 (by decide +kernel)
  have r1744 : Band 18000000 20000000 22500000 23750000 :=
    Band.one 1744 (by decide +kernel)
  have r1745 : Band 18000000 20000000 23750000 25000000 :=
    Band.one 1745 (by decide +kernel)
  have r1746 : Band 20000000 21500000 20000000 21250000 :=
    Band.one 1746 (by decide +kernel)
  have r1747 : Band 20000000 21500000 21250000 22500000 :=
    Band.one 1747 (by decide +kernel)
  have r1748 : Band 20000000 21500000 22500000 23750000 :=
    Band.one 1748 (by decide +kernel)
  have r1749 : Band 20000000 21500000 23750000 25000000 :=
    Band.one 1749 (by decide +kernel)
  have step1 : Band 4000000 12000000 20000000 21250000 := r1719.across r1723
  have step2 : Band 0 12000000 20000000 21250000 := r1715.across step1
  have step3 : Band 4000000 12000000 21250000 22500000 := r1720.across r1724
  have step4 : Band 0 12000000 21250000 22500000 := r1716.across step3
  have step5 : Band 0 12000000 20000000 22500000 := step2.above step4
  have step6 : Band 14000000 16000000 20000000 20625000 := r1731.across r1734
  have step7 : Band 14000000 16000000 20000000 21250000 := step6.above r1732
  have step8 : Band 12000000 16000000 20000000 21250000 := r1727.across step7
  have step9 : Band 12000000 16000000 21250000 22500000 := r1728.across r1733
  have step10 : Band 12000000 16000000 20000000 22500000 := step8.above step9
  have step11 : Band 0 16000000 20000000 22500000 := step5.across step10
  have step12 : Band 0 8000000 22500000 23750000 := r1717.across r1721
  have step13 : Band 8000000 16000000 22500000 23750000 := r1725.across r1729
  have step14 : Band 0 16000000 22500000 23750000 := step12.across step13
  have step15 : Band 0 8000000 23750000 25000000 := r1718.across r1722
  have step16 : Band 8000000 16000000 23750000 25000000 := r1726.across r1730
  have step17 : Band 0 16000000 23750000 25000000 := step15.across step16
  have step18 : Band 0 16000000 22500000 25000000 := step14.above step17
  have step19 : Band 0 16000000 20000000 25000000 := step11.above step18
  have step20 : Band 16000000 18000000 20000000 21250000 := r1735.above r1736
  have step21 : Band 18000000 20000000 20000000 21250000 := r1740.above r1741
  have step22 : Band 18000000 21500000 20000000 21250000 := step21.across r1746
  have step23 : Band 16000000 21500000 20000000 21250000 := step20.across step22
  have step24 : Band 18000000 20000000 21250000 22500000 := r1742.above r1743
  have step25 : Band 18000000 21500000 21250000 22500000 := step24.across r1747
  have step26 : Band 16000000 21500000 21250000 22500000 := r1737.across step25
  have step27 : Band 16000000 21500000 20000000 22500000 := step23.above step26
  have step28 : Band 18000000 21500000 22500000 23750000 := r1744.across r1748
  have step29 : Band 16000000 21500000 22500000 23750000 := r1738.across step28
  have step30 : Band 18000000 21500000 23750000 25000000 := r1745.across r1749
  have step31 : Band 16000000 21500000 23750000 25000000 := r1739.across step30
  have step32 : Band 16000000 21500000 22500000 25000000 := step29.above step31
  have step33 : Band 16000000 21500000 20000000 25000000 := step27.above step32
  have step34 : Band 0 21500000 20000000 25000000 := step19.across step33
  exact step34

theorem center : Band 0 16000000 25000000 50000000 := by
  have r1272 : Band 0 1000000 36875000 37500000 :=
    Band.one 1272 (by decide +kernel)
  have r1273 : Band 0 2000000 25000000 26250000 :=
    Band.one 1273 (by decide +kernel)
  have r1274 : Band 0 2000000 36250000 36875000 :=
    Band.one 1274 (by decide +kernel)
  have r1275 : Band 0 4000000 26250000 27500000 :=
    Band.one 1275 (by decide +kernel)
  have r1276 : Band 0 4000000 27500000 28750000 :=
    Band.one 1276 (by decide +kernel)
  have r1277 : Band 0 4000000 28750000 30000000 :=
    Band.one 1277 (by decide +kernel)
  have r1278 : Band 0 4000000 30000000 31250000 :=
    Band.one 1278 (by decide +kernel)
  have r1279 : Band 0 4000000 31250000 32500000 :=
    Band.one 1279 (by decide +kernel)
  have r1280 : Band 0 4000000 32500000 35000000 :=
    Band.one 1280 (by decide +kernel)
  have r1281 : Band 0 4000000 35000000 36250000 :=
    Band.one 1281 (by decide +kernel)
  have r1282 : Band 0 4000000 37500000 40000000 :=
    Band.one 1282 (by decide +kernel)
  have r1283 : Band 0 4000000 40000000 42500000 :=
    Band.one 1283 (by decide +kernel)
  have r1284 : Band 0 4000000 42500000 45000000 :=
    Band.one 1284 (by decide +kernel)
  have r1285 : Band 0 4000000 45000000 47500000 :=
    Band.one 1285 (by decide +kernel)
  have r1286 : Band 0 4000000 47500000 48750000 :=
    Band.one 1286 (by decide +kernel)
  have r1287 : Band 0 4000000 48750000 50000000 :=
    Band.one 1287 (by decide +kernel)
  have r1288 : Band 1000000 2000000 36875000 37500000 :=
    Band.one 1288 (by decide +kernel)
  have r1289 : Band 2000000 4000000 25000000 26250000 :=
    Band.one 1289 (by decide +kernel)
  have r1290 : Band 2000000 4000000 36250000 37500000 :=
    Band.one 1290 (by decide +kernel)
  have r1291 : Band 4000000 8000000 25000000 26250000 :=
    Band.one 1291 (by decide +kernel)
  have r1292 : Band 4000000 8000000 26250000 27500000 :=
    Band.one 1292 (by decide +kernel)
  have r1293 : Band 4000000 8000000 27500000 28750000 :=
    Band.one 1293 (by decide +kernel)
  have r1294 : Band 4000000 8000000 28750000 30000000 :=
    Band.one 1294 (by decide +kernel)
  have r1295 : Band 4000000 8000000 30000000 32500000 :=
    Band.one 1295 (by decide +kernel)
  have r1296 : Band 4000000 8000000 32500000 35000000 :=
    Band.one 1296 (by decide +kernel)
  have r1297 : Band 4000000 8000000 35000000 37500000 :=
    Band.one 1297 (by decide +kernel)
  have r1298 : Band 4000000 8000000 37500000 40000000 :=
    Band.one 1298 (by decide +kernel)
  have r1299 : Band 4000000 8000000 40000000 42500000 :=
    Band.one 1299 (by decide +kernel)
  have r1300 : Band 4000000 8000000 42500000 45000000 :=
    Band.one 1300 (by decide +kernel)
  have r1301 : Band 4000000 8000000 45000000 47500000 :=
    Band.one 1301 (by decide +kernel)
  have r1302 : Band 4000000 8000000 47500000 50000000 :=
    Band.one 1302 (by decide +kernel)
  have r1303 : Band 8000000 10000000 46250000 47500000 :=
    Band.one 1303 (by decide +kernel)
  have r1304 : Band 8000000 10000000 47500000 48750000 :=
    Band.one 1304 (by decide +kernel)
  have r1305 : Band 8000000 10000000 48750000 50000000 :=
    Band.one 1305 (by decide +kernel)
  have r1306 : Band 8000000 12000000 25000000 26250000 :=
    Band.one 1306 (by decide +kernel)
  have r1307 : Band 8000000 12000000 26250000 27500000 :=
    Band.one 1307 (by decide +kernel)
  have r1308 : Band 8000000 12000000 27500000 28750000 :=
    Band.one 1308 (by decide +kernel)
  have r1309 : Band 8000000 12000000 28750000 30000000 :=
    Band.one 1309 (by decide +kernel)
  have r1310 : Band 8000000 12000000 30000000 31250000 :=
    Band.one 1310 (by decide +kernel)
  have r1311 : Band 8000000 12000000 31250000 32500000 :=
    Band.one 1311 (by decide +kernel)
  have r1312 : Band 8000000 12000000 32500000 35000000 :=
    Band.one 1312 (by decide +kernel)
  have r1313 : Band 8000000 12000000 35000000 37500000 :=
    Band.one 1313 (by decide +kernel)
  have r1314 : Band 8000000 12000000 37500000 40000000 :=
    Band.one 1314 (by decide +kernel)
  have r1315 : Band 8000000 12000000 40000000 42500000 :=
    Band.one 1315 (by decide +kernel)
  have r1316 : Band 8000000 12000000 42500000 45000000 :=
    Band.one 1316 (by decide +kernel)
  have r1317 : Band 8000000 12000000 45000000 46250000 :=
    Band.one 1317 (by decide +kernel)
  have r1318 : Band 10000000 12000000 46250000 47500000 :=
    Band.one 1318 (by decide +kernel)
  have r1319 : Band 10000000 12000000 47500000 48750000 :=
    Band.one 1319 (by decide +kernel)
  have r1320 : Band 10000000 12000000 48750000 50000000 :=
    Band.one 1320 (by decide +kernel)
  have r1321 : Band 12000000 14000000 30000000 31250000 :=
    Band.one 1321 (by decide +kernel)
  have r1322 : Band 12000000 14000000 31250000 32500000 :=
    Band.one 1322 (by decide +kernel)
  have r1323 : Band 12000000 14000000 32500000 33750000 :=
    Band.one 1323 (by decide +kernel)
  have r1324 : Band 12000000 14000000 33750000 35000000 :=
    Band.one 1324 (by decide +kernel)
  have r1325 : Band 12000000 14000000 42500000 43750000 :=
    Band.one 1325 (by decide +kernel)
  have r1326 : Band 12000000 14000000 43750000 45000000 :=
    Band.one 1326 (by decide +kernel)
  have r1327 : Band 12000000 14000000 45000000 46250000 :=
    Band.one 1327 (by decide +kernel)
  have r1328 : Band 12000000 14000000 46250000 47500000 :=
    Band.one 1328 (by decide +kernel)
  have r1329 : Band 12000000 14000000 47500000 48750000 :=
    Band.one 1329 (by decide +kernel)
  have r1330 : Band 12000000 14000000 48750000 50000000 :=
    Band.one 1330 (by decide +kernel)
  have r1331 : Band 12000000 16000000 25000000 26250000 :=
    Band.one 1331 (by decide +kernel)
  have r1332 : Band 12000000 16000000 26250000 27500000 :=
    Band.one 1332 (by decide +kernel)
  have r1333 : Band 12000000 16000000 27500000 28750000 :=
    Band.one 1333 (by decide +kernel)
  have r1334 : Band 12000000 16000000 28750000 30000000 :=
    Band.one 1334 (by decide +kernel)
  have r1335 : Band 12000000 16000000 35000000 36250000 :=
    Band.one 1335 (by decide +kernel)
  have r1336 : Band 12000000 16000000 36250000 37500000 :=
    Band.one 1336 (by decide +kernel)
  have r1337 : Band 12000000 16000000 37500000 40000000 :=
    Band.one 1337 (by decide +kernel)
  have r1338 : Band 12000000 16000000 40000000 41250000 :=
    Band.one 1338 (by decide +kernel)
  have r1339 : Band 12000000 16000000 41250000 42500000 :=
    Band.one 1339 (by decide +kernel)
  have r1340 : Band 14000000 16000000 30000000 31250000 :=
    Band.one 1340 (by decide +kernel)
  have r1341 : Band 14000000 16000000 31250000 32500000 :=
    Band.one 1341 (by decide +kernel)
  have r1342 : Band 14000000 16000000 32500000 33750000 :=
    Band.one 1342 (by decide +kernel)
  have r1343 : Band 14000000 16000000 33750000 35000000 :=
    Band.one 1343 (by decide +kernel)
  have r1344 : Band 14000000 16000000 42500000 43750000 :=
    Band.one 1344 (by decide +kernel)
  have r1345 : Band 14000000 16000000 43750000 45000000 :=
    Band.one 1345 (by decide +kernel)
  have r1346 : Band 14000000 16000000 45000000 46250000 :=
    Band.one 1346 (by decide +kernel)
  have r1347 : Band 14000000 16000000 46250000 47500000 :=
    Band.one 1347 (by decide +kernel)
  have r1348 : Band 14000000 16000000 47500000 48125000 :=
    Band.one 1348 (by decide +kernel)
  have r1349 : Band 14000000 16000000 48125000 48750000 :=
    Band.one 1349 (by decide +kernel)
  have r1350 : Band 14000000 16000000 48750000 49375000 :=
    Band.one 1350 (by decide +kernel)
  have r1351 : Band 14000000 16000000 49375000 50000000 :=
    Band.one 1351 (by decide +kernel)
  have step1 : Band 2000000 8000000 25000000 26250000 := r1289.across r1291
  have step2 : Band 0 8000000 25000000 26250000 := r1273.across step1
  have step3 : Band 0 8000000 26250000 27500000 := r1275.across r1292
  have step4 : Band 0 8000000 25000000 27500000 := step2.above step3
  have step5 : Band 0 8000000 27500000 28750000 := r1276.across r1293
  have step6 : Band 0 8000000 28750000 30000000 := r1277.across r1294
  have step7 : Band 0 8000000 27500000 30000000 := step5.above step6
  have step8 : Band 0 8000000 25000000 30000000 := step4.above step7
  have step9 : Band 0 4000000 30000000 32500000 := r1278.above r1279
  have step10 : Band 0 8000000 30000000 32500000 := step9.across r1295
  have step11 : Band 0 8000000 32500000 35000000 := r1280.across r1296
  have step12 : Band 0 8000000 30000000 35000000 := step10.above step11
  have step13 : Band 0 2000000 36875000 37500000 := r1272.across r1288
  have step14 : Band 0 2000000 36250000 37500000 := r1274.above step13
  have step15 : Band 0 4000000 36250000 37500000 := step14.across r1290
  have step16 : Band 0 4000000 35000000 37500000 := r1281.above step15
  have step17 : Band 0 8000000 35000000 37500000 := step16.across r1297
  have step18 : Band 0 8000000 30000000 37500000 := step12.above step17
  have step19 : Band 0 8000000 25000000 37500000 := step8.above step18
  have step20 : Band 8000000 12000000 26250000 28750000 := r1307.above r1308
  have step21 : Band 8000000 12000000 25000000 28750000 := r1306.above step20
  have step22 : Band 12000000 16000000 26250000 28750000 := r1332.above r1333
  have step23 : Band 12000000 16000000 25000000 28750000 := r1331.above step22
  have step24 : Band 8000000 16000000 25000000 28750000 := step21.across step23
  have step25 : Band 8000000 16000000 28750000 30000000 := r1309.across r1334
  have step26 : Band 12000000 16000000 30000000 31250000 := r1321.across r1340
  have step27 : Band 8000000 16000000 30000000 31250000 := r1310.across step26
  have step28 : Band 8000000 16000000 28750000 31250000 := step25.above step27
  have step29 : Band 8000000 16000000 25000000 31250000 := step24.above step28
  have step30 : Band 12000000 16000000 31250000 32500000 := r1322.across r1341
  have step31 : Band 8000000 16000000 31250000 32500000 := r1311.across step30
  have step32 : Band 12000000 14000000 32500000 35000000 := r1323.above r1324
  have step33 : Band 8000000 14000000 32500000 35000000 := r1312.across step32
  have step34 : Band 14000000 16000000 32500000 35000000 := r1342.above r1343
  have step35 : Band 8000000 16000000 32500000 35000000 := step33.across step34
  have step36 : Band 12000000 16000000 35000000 37500000 := r1335.above r1336
  have step37 : Band 8000000 16000000 35000000 37500000 := r1313.across step36
  have step38 : Band 8000000 16000000 32500000 37500000 := step35.above step37
  have step39 : Band 8000000 16000000 31250000 37500000 := step31.above step38
  have step40 : Band 8000000 16000000 25000000 37500000 := step29.above step39
  have step41 : Band 0 16000000 25000000 37500000 := step19.across step40
  have step42 : Band 0 4000000 40000000 45000000 := r1283.above r1284
  have step43 : Band 0 4000000 37500000 45000000 := r1282.above step42
  have step44 : Band 4000000 8000000 40000000 45000000 := r1299.above r1300
  have step45 : Band 4000000 8000000 37500000 45000000 := r1298.above step44
  have step46 : Band 0 8000000 37500000 45000000 := step43.across step45
  have step47 : Band 0 8000000 45000000 47500000 := r1285.across r1301
  have step48 : Band 0 4000000 47500000 50000000 := r1286.above r1287
  have step49 : Band 0 8000000 47500000 50000000 := step48.across r1302
  have step50 : Band 0 8000000 45000000 50000000 := step47.above step49
  have step51 : Band 0 8000000 37500000 50000000 := step46.above step50
  have step52 : Band 8000000 12000000 37500000 42500000 := r1314.above r1315
  have step53 : Band 8000000 12000000 42500000 46250000 := r1316.above r1317
  have step54 : Band 8000000 12000000 37500000 46250000 := step52.above step53
  have step55 : Band 8000000 10000000 47500000 50000000 := r1304.above r1305
  have step56 : Band 8000000 10000000 46250000 50000000 := r1303.above step55
  have step57 : Band 10000000 12000000 47500000 50000000 := r1319.above r1320
  have step58 : Band 10000000 12000000 46250000 50000000 := r1318.above step57
  have step59 : Band 8000000 12000000 46250000 50000000 := step56.across step58
  have step60 : Band 8000000 12000000 37500000 50000000 := step54.above step59
  have step61 : Band 0 12000000 37500000 50000000 := step51.across step60
  have step62 : Band 12000000 16000000 37500000 41250000 := r1337.above r1338
  have step63 : Band 12000000 16000000 42500000 43750000 := r1325.across r1344
  have step64 : Band 12000000 16000000 41250000 43750000 := r1339.above step63
  have step65 : Band 12000000 16000000 37500000 43750000 := step62.above step64
  have step66 : Band 12000000 16000000 43750000 45000000 := r1326.across r1345
  have step67 : Band 12000000 16000000 45000000 46250000 := r1327.across r1346
  have step68 : Band 12000000 16000000 43750000 46250000 := step66.above step67
  have step69 : Band 12000000 16000000 37500000 46250000 := step65.above step68
  have step70 : Band 12000000 16000000 46250000 47500000 := r1328.across r1347
  have step71 : Band 14000000 16000000 47500000 48750000 := r1348.above r1349
  have step72 : Band 12000000 16000000 47500000 48750000 := r1329.across step71
  have step73 : Band 12000000 16000000 46250000 48750000 := step70.above step72
  have step74 : Band 14000000 16000000 48750000 50000000 := r1350.above r1351
  have step75 : Band 12000000 16000000 48750000 50000000 := r1330.across step74
  have step76 : Band 12000000 16000000 46250000 50000000 := step73.above step75
  have step77 : Band 12000000 16000000 37500000 50000000 := step69.above step76
  have step78 : Band 0 16000000 37500000 50000000 := step61.across step77
  have step79 : Band 0 16000000 25000000 50000000 := step41.above step78
  exact step79

theorem right : Band 16000000 22641509 25000000 40000000 := by
  have r1352 : Band 16000000 18200000 25000000 26500000 :=
    Band.one 1352 (by decide +kernel)
  have r1353 : Band 16000000 18200000 26500000 28000000 :=
    Band.one 1353 (by decide +kernel)
  have r1354 : Band 16000000 18200000 28000000 29500000 :=
    Band.one 1354 (by decide +kernel)
  have r1355 : Band 16000000 18200000 29500000 31000000 :=
    Band.one 1355 (by decide +kernel)
  have r1356 : Band 16000000 18200000 31000000 32500000 :=
    Band.one 1356 (by decide +kernel)
  have r1357 : Band 16000000 18200000 32500000 34000000 :=
    Band.one 1357 (by decide +kernel)
  have r1358 : Band 16000000 18200000 34000000 35500000 :=
    Band.one 1358 (by decide +kernel)
  have r1359 : Band 16000000 18200000 35500000 37000000 :=
    Band.one 1359 (by decide +kernel)
  have r1360 : Band 16000000 18200000 37000000 38500000 :=
    Band.one 1360 (by decide +kernel)
  have r1361 : Band 16000000 18200000 38500000 40000000 :=
    Band.one 1361 (by decide +kernel)
  have r1362 : Band 18200000 19300000 37000000 37750000 :=
    Band.one 1362 (by decide +kernel)
  have r1363 : Band 18200000 20400000 25000000 25750000 :=
    Band.one 1363 (by decide +kernel)
  have r1364 : Band 18200000 20400000 25750000 26500000 :=
    Band.one 1364 (by decide +kernel)
  have r1365 : Band 18200000 20400000 26500000 27250000 :=
    Band.one 1365 (by decide +kernel)
  have r1366 : Band 18200000 20400000 27250000 28000000 :=
    Band.one 1366 (by decide +kernel)
  have r1367 : Band 18200000 20400000 28000000 29500000 :=
    Band.one 1367 (by decide +kernel)
  have r1368 : Band 18200000 20400000 29500000 31000000 :=
    Band.one 1368 (by decide +kernel)
  have r1369 : Band 18200000 20400000 31000000 32500000 :=
    Band.one 1369 (by decide +kernel)
  have r1370 : Band 18200000 20400000 32500000 34000000 :=
    Band.one 1370 (by decide +kernel)
  have r1371 : Band 18200000 20400000 34000000 35500000 :=
    Band.one 1371 (by decide +kernel)
  have r1372 : Band 18200000 20400000 35500000 36250000 :=
    Band.one 1372 (by decide +kernel)
  have r1373 : Band 18200000 20400000 36250000 37000000 :=
    Band.one 1373 (by decide +kernel)
  have r1374 : Band 18200000 20400000 37750000 38500000 :=
    Band.one 1374 (by decide +kernel)
  have r1375 : Band 18200000 20400000 38500000 39250000 :=
    Band.one 1375 (by decide +kernel)
  have r1376 : Band 18200000 20400000 39250000 40000000 :=
    Band.one 1376 (by decide +kernel)
  have r1377 : Band 19300000 20400000 37000000 37750000 :=
    Band.one 1377 (by decide +kernel)
  have r1378 : Band 20400000 20960377 25000000 25375000 :=
    Band.one 1378 (by decide +kernel)
  have r1379 : Band 20400000 21520754 25375000 25750000 :=
    Band.one 1379 (by decide +kernel)
  have r1380 : Band 20400000 21520754 35500000 36250000 :=
    Band.one 1380 (by decide +kernel)
  have r1381 : Band 20400000 21520754 37000000 37750000 :=
    Band.one 1381 (by decide +kernel)
  have r1382 : Band 20400000 21520754 37750000 38500000 :=
    Band.one 1382 (by decide +kernel)
  have r1383 : Band 20400000 21520754 38500000 39250000 :=
    Band.one 1383 (by decide +kernel)
  have r1384 : Band 20400000 21520754 39250000 40000000 :=
    Band.one 1384 (by decide +kernel)
  have r1385 : Band 20400000 22641509 25750000 26500000 :=
    Band.one 1385 (by decide +kernel)
  have r1386 : Band 20400000 22641509 26500000 27250000 :=
    Band.one 1386 (by decide +kernel)
  have r1387 : Band 20400000 22641509 27250000 28000000 :=
    Band.one 1387 (by decide +kernel)
  have r1388 : Band 20400000 22641509 28000000 29500000 :=
    Band.one 1388 (by decide +kernel)
  have r1389 : Band 20400000 22641509 29500000 31000000 :=
    Band.one 1389 (by decide +kernel)
  have r1390 : Band 20400000 22641509 31000000 32500000 :=
    Band.one 1390 (by decide +kernel)
  have r1391 : Band 20400000 22641509 32500000 34000000 :=
    Band.one 1391 (by decide +kernel)
  have r1392 : Band 20400000 22641509 34000000 34750000 :=
    Band.one 1392 (by decide +kernel)
  have r1393 : Band 20400000 22641509 34750000 35500000 :=
    Band.one 1393 (by decide +kernel)
  have r1394 : Band 20400000 22641509 36250000 37000000 :=
    Band.one 1394 (by decide +kernel)
  have r1395 : Band 20960377 21520754 25000000 25375000 :=
    Band.one 1395 (by decide +kernel)
  have r1396 : Band 21520754 22641509 25000000 25375000 :=
    Band.one 1396 (by decide +kernel)
  have r1397 : Band 21520754 22641509 25375000 25750000 :=
    Band.one 1397 (by decide +kernel)
  have r1398 : Band 21520754 22641509 35500000 36250000 :=
    Band.one 1398 (by decide +kernel)
  have r1399 : Band 21520754 22641509 37000000 37750000 :=
    Band.one 1399 (by decide +kernel)
  have r1400 : Band 21520754 22641509 37750000 38500000 :=
    Band.one 1400 (by decide +kernel)
  have r1401 : Band 21520754 22641509 38500000 38875000 :=
    Band.one 1401 (by decide +kernel)
  have r1402 : Band 21520754 22641509 38875000 39250000 :=
    Band.one 1402 (by decide +kernel)
  have r1403 : Band 21520754 22641509 39250000 39625000 :=
    Band.one 1403 (by decide +kernel)
  have r1404 : Band 21520754 22641509 39625000 40000000 :=
    Band.one 1404 (by decide +kernel)
  have step1 : Band 18200000 20400000 25000000 26500000 := r1363.above r1364
  have step2 : Band 16000000 20400000 25000000 26500000 := r1352.across step1
  have step3 : Band 18200000 20400000 26500000 28000000 := r1365.above r1366
  have step4 : Band 16000000 20400000 26500000 28000000 := r1353.across step3
  have step5 : Band 16000000 20400000 25000000 28000000 := step2.above step4
  have step6 : Band 20960377 22641509 25000000 25375000 := r1395.across r1396
  have step7 : Band 20400000 22641509 25000000 25375000 := r1378.across step6
  have step8 : Band 20400000 22641509 25375000 25750000 := r1379.across r1397
  have step9 : Band 20400000 22641509 26500000 28000000 := r1386.above r1387
  have step10 : Band 20400000 22641509 25750000 28000000 := r1385.above step9
  have step11 : Band 20400000 22641509 25375000 28000000 := step8.above step10
  have step12 : Band 20400000 22641509 25000000 28000000 := step7.above step11
  have step13 : Band 16000000 22641509 25000000 28000000 := step5.across step12
  have step14 : Band 18200000 22641509 28000000 29500000 := r1367.across r1388
  have step15 : Band 16000000 22641509 28000000 29500000 := r1354.across step14
  have step16 : Band 18200000 22641509 29500000 31000000 := r1368.across r1389
  have step17 : Band 16000000 22641509 29500000 31000000 := r1355.across step16
  have step18 : Band 16000000 22641509 28000000 31000000 := step15.above step17
  have step19 : Band 18200000 22641509 31000000 32500000 := r1369.across r1390
  have step20 : Band 16000000 22641509 31000000 32500000 := r1356.across step19
  have step21 : Band 18200000 22641509 32500000 34000000 := r1370.across r1391
  have step22 : Band 16000000 22641509 32500000 34000000 := r1357.across step21
  have step23 : Band 16000000 22641509 31000000 34000000 := step20.above step22
  have step24 : Band 16000000 22641509 28000000 34000000 := step18.above step23
  have step25 : Band 16000000 22641509 25000000 34000000 := step13.above step24
  have step26 : Band 16000000 20400000 34000000 35500000 := r1358.across r1371
  have step27 : Band 18200000 20400000 35500000 37000000 := r1372.above r1373
  have step28 : Band 16000000 20400000 35500000 37000000 := r1359.across step27
  have step29 : Band 16000000 20400000 34000000 37000000 := step26.above step28
  have step30 : Band 18200000 20400000 37000000 37750000 := r1362.across r1377
  have step31 : Band 18200000 20400000 37000000 38500000 := step30.above r1374
  have step32 : Band 16000000 20400000 37000000 38500000 := r1360.across step31
  have step33 : Band 18200000 20400000 38500000 40000000 := r1375.above r1376
  have step34 : Band 16000000 20400000 38500000 40000000 := r1361.across step33
  have step35 : Band 16000000 20400000 37000000 40000000 := step32.above step34
  have step36 : Band 16000000 20400000 34000000 40000000 := step29.above step35
  have step37 : Band 20400000 22641509 34000000 35500000 := r1392.above r1393
  have step38 : Band 20400000 22641509 35500000 36250000 := r1380.across r1398
  have step39 : Band 20400000 22641509 34000000 36250000 := step37.above step38
  have step40 : Band 20400000 22641509 37000000 37750000 := r1381.across r1399
  have step41 : Band 20400000 22641509 36250000 37750000 := r1394.above step40
  have step42 : Band 20400000 22641509 34000000 37750000 := step39.above step41
  have step43 : Band 20400000 22641509 37750000 38500000 := r1382.across r1400
  have step44 : Band 21520754 22641509 38500000 39250000 := r1401.above r1402
  have step45 : Band 20400000 22641509 38500000 39250000 := r1383.across step44
  have step46 : Band 20400000 22641509 37750000 39250000 := step43.above step45
  have step47 : Band 21520754 22641509 39250000 40000000 := r1403.above r1404
  have step48 : Band 20400000 22641509 39250000 40000000 := r1384.across step47
  have step49 : Band 20400000 22641509 37750000 40000000 := step46.above step48
  have step50 : Band 20400000 22641509 34000000 40000000 := step42.above step49
  have step51 : Band 16000000 22641509 34000000 40000000 := step36.across step50
  have step52 : Band 16000000 22641509 25000000 40000000 := step25.above step51
  exact step52

theorem upper : Band 16000000 19500000 40000000 60000000 := by
  have r1405 : Band 16000000 17800000 40000000 42000000 :=
    Band.one 1405 (by decide +kernel)
  have r1406 : Band 16000000 17800000 42000000 44000000 :=
    Band.one 1406 (by decide +kernel)
  have r1407 : Band 16000000 17800000 44000000 46000000 :=
    Band.one 1407 (by decide +kernel)
  have r1408 : Band 16000000 17800000 46000000 48000000 :=
    Band.one 1408 (by decide +kernel)
  have r1409 : Band 16000000 17800000 48000000 50000000 :=
    Band.one 1409 (by decide +kernel)
  have r1410 : Band 16000000 17800000 50000000 52000000 :=
    Band.one 1410 (by decide +kernel)
  have r1411 : Band 16000000 17800000 52000000 54000000 :=
    Band.one 1411 (by decide +kernel)
  have r1412 : Band 16000000 17800000 54000000 56000000 :=
    Band.one 1412 (by decide +kernel)
  have r1413 : Band 16000000 17800000 56000000 58000000 :=
    Band.one 1413 (by decide +kernel)
  have r1414 : Band 16000000 17800000 58000000 60000000 :=
    Band.one 1414 (by decide +kernel)
  have r1415 : Band 17800000 18650000 56500000 57000000 :=
    Band.one 1415 (by decide +kernel)
  have r1416 : Band 17800000 18650000 57000000 57500000 :=
    Band.one 1416 (by decide +kernel)
  have r1417 : Band 17800000 18650000 57500000 58000000 :=
    Band.one 1417 (by decide +kernel)
  have r1418 : Band 17800000 18650000 58000000 58500000 :=
    Band.one 1418 (by decide +kernel)
  have r1419 : Band 17800000 18650000 58500000 59000000 :=
    Band.one 1419 (by decide +kernel)
  have r1420 : Band 17800000 18650000 59500000 60000000 :=
    Band.one 1420 (by decide +kernel)
  have r1421 : Band 17800000 19500000 40000000 42000000 :=
    Band.one 1421 (by decide +kernel)
  have r1422 : Band 17800000 19500000 42000000 44000000 :=
    Band.one 1422 (by decide +kernel)
  have r1423 : Band 17800000 19500000 44000000 46000000 :=
    Band.one 1423 (by decide +kernel)
  have r1424 : Band 17800000 19500000 46000000 47000000 :=
    Band.one 1424 (by decide +kernel)
  have r1425 : Band 17800000 19500000 47000000 48000000 :=
    Band.one 1425 (by decide +kernel)
  have r1426 : Band 17800000 19500000 48000000 50000000 :=
    Band.one 1426 (by decide +kernel)
  have r1427 : Band 17800000 19500000 50000000 52000000 :=
    Band.one 1427 (by decide +kernel)
  have r1428 : Band 17800000 19500000 52000000 54000000 :=
    Band.one 1428 (by decide +kernel)
  have r1429 : Band 17800000 19500000 54000000 56000000 :=
    Band.one 1429 (by decide +kernel)
  have r1430 : Band 17800000 19500000 56000000 56500000 :=
    Band.one 1430 (by decide +kernel)
  have r1431 : Band 17800000 19500000 59000000 59500000 :=
    Band.one 1431 (by decide +kernel)
  have r1432 : Band 18650000 19500000 56500000 57000000 :=
    Band.one 1432 (by decide +kernel)
  have r1433 : Band 18650000 19500000 57000000 57500000 :=
    Band.one 1433 (by decide +kernel)
  have r1434 : Band 18650000 19500000 57500000 57750000 :=
    Band.one 1434 (by decide +kernel)
  have r1435 : Band 18650000 19500000 57750000 58000000 :=
    Band.one 1435 (by decide +kernel)
  have r1436 : Band 18650000 19500000 58000000 58500000 :=
    Band.one 1436 (by decide +kernel)
  have r1437 : Band 18650000 19500000 58500000 59000000 :=
    Band.one 1437 (by decide +kernel)
  have r1438 : Band 18650000 19500000 59500000 60000000 :=
    Band.one 1438 (by decide +kernel)
  have step1 : Band 16000000 19500000 40000000 42000000 := r1405.across r1421
  have step2 : Band 16000000 19500000 42000000 44000000 := r1406.across r1422
  have step3 : Band 16000000 19500000 40000000 44000000 := step1.above step2
  have step4 : Band 16000000 19500000 44000000 46000000 := r1407.across r1423
  have step5 : Band 17800000 19500000 46000000 48000000 := r1424.above r1425
  have step6 : Band 16000000 19500000 46000000 48000000 := r1408.across step5
  have step7 : Band 16000000 19500000 44000000 48000000 := step4.above step6
  have step8 : Band 16000000 19500000 40000000 48000000 := step3.above step7
  have step9 : Band 16000000 19500000 48000000 50000000 := r1409.across r1426
  have step10 : Band 16000000 19500000 50000000 52000000 := r1410.across r1427
  have step11 : Band 16000000 19500000 48000000 52000000 := step9.above step10
  have step12 : Band 16000000 19500000 52000000 54000000 := r1411.across r1428
  have step13 : Band 16000000 19500000 54000000 56000000 := r1412.across r1429
  have step14 : Band 16000000 19500000 52000000 56000000 := step12.above step13
  have step15 : Band 16000000 19500000 48000000 56000000 := step11.above step14
  have step16 : Band 16000000 19500000 40000000 56000000 := step8.above step15
  have step17 : Band 17800000 19500000 56500000 57000000 := r1415.across r1432
  have step18 : Band 17800000 19500000 56000000 57000000 := r1430.above step17
  have step19 : Band 17800000 19500000 57000000 57500000 := r1416.across r1433
  have step20 : Band 18650000 19500000 57500000 58000000 := r1434.above r1435
  have step21 : Band 17800000 19500000 57500000 58000000 := r1417.across step20
  have step22 : Band 17800000 19500000 57000000 58000000 := step19.above step21
  have step23 : Band 17800000 19500000 56000000 58000000 := step18.above step22
  have step24 : Band 16000000 19500000 56000000 58000000 := r1413.across step23
  have step25 : Band 17800000 19500000 58000000 58500000 := r1418.across r1436
  have step26 : Band 17800000 19500000 58500000 59000000 := r1419.across r1437
  have step27 : Band 17800000 19500000 58000000 59000000 := step25.above step26
  have step28 : Band 17800000 19500000 59500000 60000000 := r1420.across r1438
  have step29 : Band 17800000 19500000 59000000 60000000 := r1431.above step28
  have step30 : Band 17800000 19500000 58000000 60000000 := step27.above step29
  have step31 : Band 16000000 19500000 58000000 60000000 := r1414.across step30
  have step32 : Band 16000000 19500000 56000000 60000000 := step24.above step31
  have step33 : Band 16000000 19500000 40000000 60000000 := step16.above step32
  exact step33

theorem top : Band 0 16000000 50000000 62000000 := by
  have r1442 : Band 0 4000000 50000000 52000000 :=
    Band.one 1442 (by decide +kernel)
  have r1443 : Band 0 4000000 52000000 54000000 :=
    Band.one 1443 (by decide +kernel)
  have r1444 : Band 0 4000000 54000000 56000000 :=
    Band.one 1444 (by decide +kernel)
  have r1445 : Band 0 4000000 56000000 58000000 :=
    Band.one 1445 (by decide +kernel)
  have r1446 : Band 0 4000000 58000000 60000000 :=
    Band.one 1446 (by decide +kernel)
  have r1447 : Band 0 4000000 60000000 62000000 :=
    Band.one 1447 (by decide +kernel)
  have r1459 : Band 4000000 8000000 50000000 52000000 :=
    Band.one 1459 (by decide +kernel)
  have r1460 : Band 4000000 8000000 52000000 54000000 :=
    Band.one 1460 (by decide +kernel)
  have r1461 : Band 4000000 8000000 54000000 56000000 :=
    Band.one 1461 (by decide +kernel)
  have r1462 : Band 4000000 8000000 56000000 58000000 :=
    Band.one 1462 (by decide +kernel)
  have r1463 : Band 4000000 8000000 58000000 60000000 :=
    Band.one 1463 (by decide +kernel)
  have r1464 : Band 4000000 8000000 60000000 62000000 :=
    Band.one 1464 (by decide +kernel)
  have r1468 : Band 8000000 10000000 50000000 52000000 :=
    Band.one 1468 (by decide +kernel)
  have r1469 : Band 8000000 10000000 52000000 54000000 :=
    Band.one 1469 (by decide +kernel)
  have r1470 : Band 8000000 10000000 54000000 56000000 :=
    Band.one 1470 (by decide +kernel)
  have r1471 : Band 8000000 10000000 56000000 58000000 :=
    Band.one 1471 (by decide +kernel)
  have r1472 : Band 8000000 10000000 58000000 60000000 :=
    Band.one 1472 (by decide +kernel)
  have r1473 : Band 8000000 10000000 60000000 62000000 :=
    Band.one 1473 (by decide +kernel)
  have r1477 : Band 10000000 12000000 50000000 52000000 :=
    Band.one 1477 (by decide +kernel)
  have r1478 : Band 10000000 12000000 52000000 54000000 :=
    Band.one 1478 (by decide +kernel)
  have r1479 : Band 10000000 12000000 54000000 56000000 :=
    Band.one 1479 (by decide +kernel)
  have r1480 : Band 10000000 12000000 56000000 58000000 :=
    Band.one 1480 (by decide +kernel)
  have r1481 : Band 10000000 12000000 58000000 60000000 :=
    Band.one 1481 (by decide +kernel)
  have r1482 : Band 10000000 12000000 60000000 62000000 :=
    Band.one 1482 (by decide +kernel)
  have r1486 : Band 12000000 14000000 50000000 52000000 :=
    Band.one 1486 (by decide +kernel)
  have r1487 : Band 12000000 14000000 52000000 54000000 :=
    Band.one 1487 (by decide +kernel)
  have r1488 : Band 12000000 14000000 54000000 56000000 :=
    Band.one 1488 (by decide +kernel)
  have r1489 : Band 12000000 14000000 56000000 58000000 :=
    Band.one 1489 (by decide +kernel)
  have r1490 : Band 12000000 14000000 58000000 60000000 :=
    Band.one 1490 (by decide +kernel)
  have r1491 : Band 12000000 14000000 60000000 62000000 :=
    Band.one 1491 (by decide +kernel)
  have r1496 : Band 14000000 15000000 53000000 54000000 :=
    Band.one 1496 (by decide +kernel)
  have r1497 : Band 14000000 15000000 54000000 55000000 :=
    Band.one 1497 (by decide +kernel)
  have r1498 : Band 14000000 15000000 55000000 56000000 :=
    Band.one 1498 (by decide +kernel)
  have r1499 : Band 14000000 15000000 56000000 57000000 :=
    Band.one 1499 (by decide +kernel)
  have r1500 : Band 14000000 15000000 57000000 58000000 :=
    Band.one 1500 (by decide +kernel)
  have r1501 : Band 14000000 15000000 58000000 59000000 :=
    Band.one 1501 (by decide +kernel)
  have r1502 : Band 14000000 15000000 59000000 60000000 :=
    Band.one 1502 (by decide +kernel)
  have r1503 : Band 14000000 15000000 60000000 61000000 :=
    Band.one 1503 (by decide +kernel)
  have r1504 : Band 14000000 15000000 61000000 62000000 :=
    Band.one 1504 (by decide +kernel)
  have r1511 : Band 14000000 16000000 50000000 51000000 :=
    Band.one 1511 (by decide +kernel)
  have r1512 : Band 14000000 16000000 51000000 52000000 :=
    Band.one 1512 (by decide +kernel)
  have r1513 : Band 14000000 16000000 52000000 53000000 :=
    Band.one 1513 (by decide +kernel)
  have r1514 : Band 15000000 16000000 53000000 54000000 :=
    Band.one 1514 (by decide +kernel)
  have r1515 : Band 15000000 16000000 54000000 55000000 :=
    Band.one 1515 (by decide +kernel)
  have r1516 : Band 15000000 16000000 55000000 56000000 :=
    Band.one 1516 (by decide +kernel)
  have r1517 : Band 15000000 16000000 56000000 57000000 :=
    Band.one 1517 (by decide +kernel)
  have r1518 : Band 15000000 16000000 57000000 58000000 :=
    Band.one 1518 (by decide +kernel)
  have r1519 : Band 15000000 16000000 58000000 59000000 :=
    Band.one 1519 (by decide +kernel)
  have r1520 : Band 15000000 16000000 59000000 60000000 :=
    Band.one 1520 (by decide +kernel)
  have r1521 : Band 15000000 16000000 60000000 61000000 :=
    Band.one 1521 (by decide +kernel)
  have r1522 : Band 15000000 16000000 61000000 62000000 :=
    Band.one 1522 (by decide +kernel)
  have step1 : Band 0 4000000 52000000 56000000 := r1443.above r1444
  have step2 : Band 0 4000000 50000000 56000000 := r1442.above step1
  have step3 : Band 4000000 8000000 52000000 56000000 := r1460.above r1461
  have step4 : Band 4000000 8000000 50000000 56000000 := r1459.above step3
  have step5 : Band 0 8000000 50000000 56000000 := step2.across step4
  have step6 : Band 8000000 10000000 52000000 56000000 := r1469.above r1470
  have step7 : Band 8000000 10000000 50000000 56000000 := r1468.above step6
  have step8 : Band 10000000 12000000 52000000 56000000 := r1478.above r1479
  have step9 : Band 10000000 12000000 50000000 56000000 := r1477.above step8
  have step10 : Band 8000000 12000000 50000000 56000000 := step7.across step9
  have step11 : Band 0 12000000 50000000 56000000 := step5.across step10
  have step12 : Band 14000000 16000000 50000000 52000000 := r1511.above r1512
  have step13 : Band 12000000 16000000 50000000 52000000 := r1486.across step12
  have step14 : Band 14000000 16000000 53000000 54000000 := r1496.across r1514
  have step15 : Band 14000000 16000000 52000000 54000000 := r1513.above step14
  have step16 : Band 12000000 16000000 52000000 54000000 := r1487.across step15
  have step17 : Band 12000000 16000000 50000000 54000000 := step13.above step16
  have step18 : Band 14000000 15000000 54000000 56000000 := r1497.above r1498
  have step19 : Band 12000000 15000000 54000000 56000000 := r1488.across step18
  have step20 : Band 15000000 16000000 54000000 56000000 := r1515.above r1516
  have step21 : Band 12000000 16000000 54000000 56000000 := step19.across step20
  have step22 : Band 12000000 16000000 50000000 56000000 := step17.above step21
  have step23 : Band 0 16000000 50000000 56000000 := step11.across step22
  have step24 : Band 0 4000000 58000000 62000000 := r1446.above r1447
  have step25 : Band 0 4000000 56000000 62000000 := r1445.above step24
  have step26 : Band 4000000 8000000 58000000 62000000 := r1463.above r1464
  have step27 : Band 4000000 8000000 56000000 62000000 := r1462.above step26
  have step28 : Band 0 8000000 56000000 62000000 := step25.across step27
  have step29 : Band 8000000 10000000 58000000 62000000 := r1472.above r1473
  have step30 : Band 8000000 10000000 56000000 62000000 := r1471.above step29
  have step31 : Band 10000000 12000000 58000000 62000000 := r1481.above r1482
  have step32 : Band 10000000 12000000 56000000 62000000 := r1480.above step31
  have step33 : Band 8000000 12000000 56000000 62000000 := step30.across step32
  have step34 : Band 0 12000000 56000000 62000000 := step28.across step33
  have step35 : Band 14000000 15000000 56000000 58000000 := r1499.above r1500
  have step36 : Band 12000000 15000000 56000000 58000000 := r1489.across step35
  have step37 : Band 14000000 15000000 58000000 60000000 := r1501.above r1502
  have step38 : Band 12000000 15000000 58000000 60000000 := r1490.across step37
  have step39 : Band 14000000 15000000 60000000 62000000 := r1503.above r1504
  have step40 : Band 12000000 15000000 60000000 62000000 := r1491.across step39
  have step41 : Band 12000000 15000000 58000000 62000000 := step38.above step40
  have step42 : Band 12000000 15000000 56000000 62000000 := step36.above step41
  have step43 : Band 15000000 16000000 57000000 59000000 := r1518.above r1519
  have step44 : Band 15000000 16000000 56000000 59000000 := r1517.above step43
  have step45 : Band 15000000 16000000 60000000 62000000 := r1521.above r1522
  have step46 : Band 15000000 16000000 59000000 62000000 := r1520.above step45
  have step47 : Band 15000000 16000000 56000000 62000000 := step44.above step46
  have step48 : Band 12000000 16000000 56000000 62000000 := step42.across step47
  have step49 : Band 0 16000000 56000000 62000000 := step34.across step48
  have step50 : Band 0 16000000 50000000 62000000 := step23.above step49
  exact step50

end CQC.Cover.Boxes.Recorded.Concrete.Reach
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.tip
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.base
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.center
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.right
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.upper
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.top
