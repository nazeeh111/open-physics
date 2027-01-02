import CQC.AnchorPath
import CQC.RadialPhysical

/-! The full list of simultaneous upper bounds for the 734-row release.
The geometry uses only the addresses. The last theorem takes the two
arithmetic decisions on that list, proved in ExpandedRows.checked. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.Advance
open CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 131072
set_option maxHeartbeats 450000000

noncomputable def ids : List Address := [0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,88,89,90,91,92,93,94,95,96,100,101,103,104,105,106,107,108,114,115,117,118,119,120,125,127,132,133,138,139,140,141,143,147,148,149,151,152,156,163,166,168,171,174,177,178,180,181,182,183,186,188,190,195,196,197,201,202,203,204,205,207,216,217,218,219,220,222,223,224,226,227,230,234,235,236,238,239,240,242,245,246,248,250,252,255,257,258,259,262,263,266,268,269,272,274,275,278,280,281,282,283,284,285,287,288,289,290,291,292,294,295,299,301,302,303,307,316,317,320,324,327,328,329,333,336,340,341,343,345,346,350,351,353,356,357,359,363,369,383,391,394,402,408,409,410,412,413,420,423,429,432,441,442,450,453,460,464,470,471,490,500,511,983,984,985,992,1022,1023,1035,1037,1190,1267,1272,1273,1274,1275,1276,1277,1278,1279,1280,1281,1282,1283,1284,1285,1286,1287,1288,1289,1290,1291,1292,1293,1294,1295,1296,1297,1298,1299,1300,1301,1302,1303,1304,1305,1306,1307,1308,1309,1310,1311,1312,1313,1314,1315,1316,1317,1318,1319,1320,1321,1322,1323,1324,1325,1326,1327,1328,1329,1330,1331,1332,1333,1334,1335,1336,1337,1338,1339,1340,1341,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371,1372,1373,1374,1375,1376,1377,1378,1379,1380,1381,1382,1383,1384,1385,1386,1387,1388,1389,1390,1391,1392,1393,1394,1395,1396,1397,1398,1399,1400,1401,1402,1403,1404,1405,1406,1407,1408,1409,1410,1411,1412,1413,1414,1415,1416,1417,1418,1419,1420,1421,1422,1423,1424,1425,1426,1427,1428,1429,1430,1431,1432,1433,1434,1435,1436,1437,1438,1439,1440,1441,1442,1443,1444,1445,1446,1447,1448,1449,1450,1451,1452,1453,1454,1455,1456,1457,1458,1459,1460,1461,1462,1463,1464,1465,1466,1467,1468,1469,1470,1471,1472,1473,1474,1475,1476,1477,1478,1479,1480,1481,1482,1483,1484,1485,1486,1487,1488,1489,1490,1491,1492,1493,1494,1495,1496,1497,1498,1499,1500,1501,1502,1503,1504,1505,1506,1507,1508,1509,1510,1511,1512,1513,1514,1515,1516,1517,1518,1519,1520,1521,1522,1523,1524,1525,1526,1527,1528,1529,1530,1531,1532,1533,1534,1535,1536,1537,1538,1539,1540,1541,1542,1543,1544,1545,1546,1547,1548,1549,1550,1551,1552,1553,1554,1555,1556,1557,1558,1559,1560,1561,1562,1563,1564,1565,1566,1567,1568,1569,1570,1571,1572,1573,1574,1575,1576,1577,1578,1579,1580,1581,1582,1583,1584,1585,1586,1587,1588,1589,1590,1591,1592,1593,1594,1595,1596,1597,1598,1599,1600,1601,1602,1603,1604,1605,1606,1607,1608,1609,1610,1611,1612,1613,1614,1615,1616,1617,1618,1619,1620,1621,1622,1623,1624,1625,1626,1627,1628,1629,1630,1631,1632,1633,1634,1635,1636,1637,1638,1639,1640,1641,1642,1643,1644,1645,1646,1647,1648,1649,1650,1651,1652,1653,1654,1655,1656,1657,1658,1659,1660,1661,1662,1663,1664,1665,1666,1667,1668,1669,1670,1671,1672,1673,1674,1675,1676,1677,1678,1679,1680,1681,1682,1683,1684,1685,1686,1687,1688,1689,1690,1691,1692,1693,1694,1695,1696,1697,1698,1699,1700,1701,1702,1703,1704,1705,1706,1707,1708,1709,1710,1711,1712,1713,1714,1715,1716,1717,1718,1719,1720,1721,1722,1723,1724,1725,1726,1727,1728,1729,1730,1731,1732,1733,1734,1735,1736,1737,1738,1739,1740,1741,1742,1743,1744,1745,1746,1747,1748,1749,1750,1751,1752]

noncomputable def rest : List Address :=
  [998,856,879,587,601,215,253,9,44,109,112,123,130]

noncomputable def limits : List (ℕ × ℕ) :=
  [(2000000,88800000),
   (9000000,88000000),
   (12000000,83000000),
   (15000000,78000000),
   (16000000,68000000),
   (19500000,60000000),
   (21856131,40250000),
   (22641509,40000000),
   (24231131,38624999),
   (29000000,38166666),
   (29916666,35416666),
   (30833333,33583333),
   (31749999,32666666)]

theorem displayed : limits = Path.steps 993 rest := by decide +kernel

theorem starts : left 993 = 0 := by decide +kernel

theorem verify_obstructions : Path.blocked ids 993 rest = true := by decide +kernel

theorem verify_clear : Path.valid ids limits = true := by decide +kernel

theorem optimal {A B : ℝ} (a : 0 < A) (b : A ≤ B) :
    Fits ids A B ↔ Path.Below limits A B := by
  have h := verify_clear
  rw [displayed] at h ⊢
  exact Path.characterize starts verify_obstructions h a b

theorem incomparable : limits.length = 13 ∧ limits.Nodup ∧
    ∀ p ∈ limits, ∀ q ∈ limits, p.1 ≤ q.1 → p.2 ≤ q.2 → p = q := by
  decide +kernel

theorem member {x z : ℝ} (hx : 0 ≤ x) (ho : x ≤ z) (p : Path.Below limits x z) :
    region ids x z := by
  obtain ⟨q,hq,a,b⟩ := p
  exact Path.fits_step verify_clear hq x z hx ho a b

end CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.Advance

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem expanded_limits
    (actual : ∀ i ∈ Concrete.Radial.Anchor.Advance.ids, Concrete.row i = true)
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (p : Concrete.Radial.Anchor.Path.Below Concrete.Radial.Anchor.Advance.limits (smallMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)
        (largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      1/10000000000 * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm := by
  have hp := paired_frames ha hb
  have order := mean_order (⟨QA,QB⟩ : Setting) (⟨RA,RB⟩ : Setting) M
  exact measured_product hm (Concrete.Radial.product actual hp ⟨hm,ht⟩
    (Concrete.Radial.Anchor.Advance.member order.1 order.2 p))

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.Advance.displayed
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.Advance.starts
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.Advance.verify_obstructions
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.Advance.verify_clear
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.Advance.optimal
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.Advance.incomparable
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Anchor.Advance.member
#print axioms CQC.Cover.Support.expanded_limits
