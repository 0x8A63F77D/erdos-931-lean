module
public import Erdos931.FiveThree.Case7.FiveThreeCase7N0
public import Erdos931.FiveThree.Case7.FiveThreeCase7N1
public import Erdos931.FiveThree.Case7.FiveThreeCase7N2
public import Erdos931.FiveThree.Case7.FiveThreeCase7N3
public import Erdos931.FiveThree.Case7.FiveThreeCase7N4

@[expose] public section
namespace Conjectures.Erdos.P931
noncomputable section
def case7NTree_0_2 : List ℕ := case7NShard_0 ++ case7NShard_1
theorem case7NTree_0_2_len : case7NTree_0_2.length = 642 := by simp only [case7NTree_0_2, List.length_append, case7NShard_0_length, case7NShard_1_length]
def case7NTree_3_5 : List ℕ := case7NShard_3 ++ case7NShard_4
theorem case7NTree_3_5_len : case7NTree_3_5.length = 638 := by simp only [case7NTree_3_5, List.length_append, case7NShard_3_length, case7NShard_4_length]
def case7NTree_2_5 : List ℕ := case7NShard_2 ++ case7NTree_3_5
theorem case7NTree_2_5_len : case7NTree_2_5.length = 959 := by simp only [case7NTree_2_5, List.length_append, case7NShard_2_length, case7NTree_3_5_len]
def case7NTree_0_5 : List ℕ := case7NTree_0_2 ++ case7NTree_2_5
theorem case7NTree_0_5_len : case7NTree_0_5.length = 1601 := by simp only [case7NTree_0_5, List.length_append, case7NTree_0_2_len, case7NTree_2_5_len]
abbrev case7NPacked : List ℕ := case7NTree_0_5
theorem case7NPacked_length : case7NPacked.length = 1601 := case7NTree_0_5_len
def case7N : List (List ℕ) := case7NPacked.map (fun x => (List.range 1601).map (getLimb 32 x))
theorem case7N_length : case7N.length = 1601 := by simp [case7N, case7NPacked_length]

open Packed53

/- Specialize dot to this case once. The equality below checks all coordinates,
inverse rows, and their order by definitional equality. -/
noncomputable def case7Dot1584 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨1,7,21⟩) case7Inverse1584) (
  Nat.add (scale (mul3 a b c ⟨3,7,21⟩) case7Inverse1585) (
  Nat.add (scale (mul3 a b c ⟨5,7,21⟩) case7Inverse1586) (
  Nat.add (scale (mul3 a b c ⟨7,7,21⟩) case7Inverse1587) (
  Nat.add (scale (mul3 a b c ⟨9,7,21⟩) case7Inverse1588) (
  Nat.add (scale (mul3 a b c ⟨11,7,21⟩) case7Inverse1589) (
  Nat.add (scale (mul3 a b c ⟨13,7,21⟩) case7Inverse1590) (
  Nat.add (scale (mul3 a b c ⟨15,7,21⟩) case7Inverse1591) (
  Nat.add (scale (mul3 a b c ⟨1,9,21⟩) case7Inverse1592) (
  Nat.add (scale (mul3 a b c ⟨3,9,21⟩) case7Inverse1593) (
  Nat.add (scale (mul3 a b c ⟨5,9,21⟩) case7Inverse1594) (
  Nat.add (scale (mul3 a b c ⟨7,9,21⟩) case7Inverse1595) (
  Nat.add (scale (mul3 a b c ⟨9,9,21⟩) case7Inverse1596) (
  Nat.add (scale (mul3 a b c ⟨11,9,21⟩) case7Inverse1597) (
  Nat.add (scale (mul3 a b c ⟨1,11,21⟩) case7Inverse1598) (
  Nat.add (scale (mul3 a b c ⟨3,11,21⟩) case7Inverse1599) (
  Nat.add (scale (mul3 a b c ⟨5,11,21⟩) case7Inverse1600) (
    0)))))))))))))))))

noncomputable def case7Dot1536 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨15,7,20⟩) case7Inverse1536) (
  Nat.add (scale (mul3 a b c ⟨1,9,20⟩) case7Inverse1537) (
  Nat.add (scale (mul3 a b c ⟨3,9,20⟩) case7Inverse1538) (
  Nat.add (scale (mul3 a b c ⟨5,9,20⟩) case7Inverse1539) (
  Nat.add (scale (mul3 a b c ⟨7,9,20⟩) case7Inverse1540) (
  Nat.add (scale (mul3 a b c ⟨9,9,20⟩) case7Inverse1541) (
  Nat.add (scale (mul3 a b c ⟨11,9,20⟩) case7Inverse1542) (
  Nat.add (scale (mul3 a b c ⟨1,11,20⟩) case7Inverse1543) (
  Nat.add (scale (mul3 a b c ⟨3,11,20⟩) case7Inverse1544) (
  Nat.add (scale (mul3 a b c ⟨5,11,20⟩) case7Inverse1545) (
  Nat.add (scale (mul3 a b c ⟨7,11,20⟩) case7Inverse1546) (
  Nat.add (scale (mul3 a b c ⟨1,13,20⟩) case7Inverse1547) (
  Nat.add (scale (mul3 a b c ⟨3,13,20⟩) case7Inverse1548) (
  Nat.add (scale (mul3 a b c ⟨5,13,20⟩) case7Inverse1549) (
  Nat.add (scale (mul3 a b c ⟨1,15,20⟩) case7Inverse1550) (
  Nat.add (scale (mul3 a b c ⟨1,1,21⟩) case7Inverse1551) (
  Nat.add (scale (mul3 a b c ⟨3,1,21⟩) case7Inverse1552) (
  Nat.add (scale (mul3 a b c ⟨5,1,21⟩) case7Inverse1553) (
  Nat.add (scale (mul3 a b c ⟨7,1,21⟩) case7Inverse1554) (
  Nat.add (scale (mul3 a b c ⟨9,1,21⟩) case7Inverse1555) (
  Nat.add (scale (mul3 a b c ⟨11,1,21⟩) case7Inverse1556) (
  Nat.add (scale (mul3 a b c ⟨13,1,21⟩) case7Inverse1557) (
  Nat.add (scale (mul3 a b c ⟨15,1,21⟩) case7Inverse1558) (
  Nat.add (scale (mul3 a b c ⟨17,1,21⟩) case7Inverse1559) (
  Nat.add (scale (mul3 a b c ⟨19,1,21⟩) case7Inverse1560) (
  Nat.add (scale (mul3 a b c ⟨21,1,21⟩) case7Inverse1561) (
  Nat.add (scale (mul3 a b c ⟨23,1,21⟩) case7Inverse1562) (
  Nat.add (scale (mul3 a b c ⟨25,1,21⟩) case7Inverse1563) (
  Nat.add (scale (mul3 a b c ⟨1,3,21⟩) case7Inverse1564) (
  Nat.add (scale (mul3 a b c ⟨3,3,21⟩) case7Inverse1565) (
  Nat.add (scale (mul3 a b c ⟨5,3,21⟩) case7Inverse1566) (
  Nat.add (scale (mul3 a b c ⟨7,3,21⟩) case7Inverse1567) (
  Nat.add (scale (mul3 a b c ⟨9,3,21⟩) case7Inverse1568) (
  Nat.add (scale (mul3 a b c ⟨11,3,21⟩) case7Inverse1569) (
  Nat.add (scale (mul3 a b c ⟨13,3,21⟩) case7Inverse1570) (
  Nat.add (scale (mul3 a b c ⟨15,3,21⟩) case7Inverse1571) (
  Nat.add (scale (mul3 a b c ⟨17,3,21⟩) case7Inverse1572) (
  Nat.add (scale (mul3 a b c ⟨19,3,21⟩) case7Inverse1573) (
  Nat.add (scale (mul3 a b c ⟨21,3,21⟩) case7Inverse1574) (
  Nat.add (scale (mul3 a b c ⟨1,5,21⟩) case7Inverse1575) (
  Nat.add (scale (mul3 a b c ⟨3,5,21⟩) case7Inverse1576) (
  Nat.add (scale (mul3 a b c ⟨5,5,21⟩) case7Inverse1577) (
  Nat.add (scale (mul3 a b c ⟨7,5,21⟩) case7Inverse1578) (
  Nat.add (scale (mul3 a b c ⟨9,5,21⟩) case7Inverse1579) (
  Nat.add (scale (mul3 a b c ⟨11,5,21⟩) case7Inverse1580) (
  Nat.add (scale (mul3 a b c ⟨13,5,21⟩) case7Inverse1581) (
  Nat.add (scale (mul3 a b c ⟨15,5,21⟩) case7Inverse1582) (
  Nat.add (scale (mul3 a b c ⟨17,5,21⟩) case7Inverse1583) (
    case7Dot1584 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot1488 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨5,11,19⟩) case7Inverse1488) (
  Nat.add (scale (mul3 a b c ⟨7,11,19⟩) case7Inverse1489) (
  Nat.add (scale (mul3 a b c ⟨9,11,19⟩) case7Inverse1490) (
  Nat.add (scale (mul3 a b c ⟨1,13,19⟩) case7Inverse1491) (
  Nat.add (scale (mul3 a b c ⟨3,13,19⟩) case7Inverse1492) (
  Nat.add (scale (mul3 a b c ⟨5,13,19⟩) case7Inverse1493) (
  Nat.add (scale (mul3 a b c ⟨1,15,19⟩) case7Inverse1494) (
  Nat.add (scale (mul3 a b c ⟨1,1,20⟩) case7Inverse1495) (
  Nat.add (scale (mul3 a b c ⟨3,1,20⟩) case7Inverse1496) (
  Nat.add (scale (mul3 a b c ⟨5,1,20⟩) case7Inverse1497) (
  Nat.add (scale (mul3 a b c ⟨7,1,20⟩) case7Inverse1498) (
  Nat.add (scale (mul3 a b c ⟨9,1,20⟩) case7Inverse1499) (
  Nat.add (scale (mul3 a b c ⟨11,1,20⟩) case7Inverse1500) (
  Nat.add (scale (mul3 a b c ⟨13,1,20⟩) case7Inverse1501) (
  Nat.add (scale (mul3 a b c ⟨15,1,20⟩) case7Inverse1502) (
  Nat.add (scale (mul3 a b c ⟨17,1,20⟩) case7Inverse1503) (
  Nat.add (scale (mul3 a b c ⟨19,1,20⟩) case7Inverse1504) (
  Nat.add (scale (mul3 a b c ⟨21,1,20⟩) case7Inverse1505) (
  Nat.add (scale (mul3 a b c ⟨23,1,20⟩) case7Inverse1506) (
  Nat.add (scale (mul3 a b c ⟨25,1,20⟩) case7Inverse1507) (
  Nat.add (scale (mul3 a b c ⟨1,3,20⟩) case7Inverse1508) (
  Nat.add (scale (mul3 a b c ⟨3,3,20⟩) case7Inverse1509) (
  Nat.add (scale (mul3 a b c ⟨5,3,20⟩) case7Inverse1510) (
  Nat.add (scale (mul3 a b c ⟨7,3,20⟩) case7Inverse1511) (
  Nat.add (scale (mul3 a b c ⟨9,3,20⟩) case7Inverse1512) (
  Nat.add (scale (mul3 a b c ⟨11,3,20⟩) case7Inverse1513) (
  Nat.add (scale (mul3 a b c ⟨13,3,20⟩) case7Inverse1514) (
  Nat.add (scale (mul3 a b c ⟨15,3,20⟩) case7Inverse1515) (
  Nat.add (scale (mul3 a b c ⟨17,3,20⟩) case7Inverse1516) (
  Nat.add (scale (mul3 a b c ⟨19,3,20⟩) case7Inverse1517) (
  Nat.add (scale (mul3 a b c ⟨21,3,20⟩) case7Inverse1518) (
  Nat.add (scale (mul3 a b c ⟨1,5,20⟩) case7Inverse1519) (
  Nat.add (scale (mul3 a b c ⟨3,5,20⟩) case7Inverse1520) (
  Nat.add (scale (mul3 a b c ⟨5,5,20⟩) case7Inverse1521) (
  Nat.add (scale (mul3 a b c ⟨7,5,20⟩) case7Inverse1522) (
  Nat.add (scale (mul3 a b c ⟨9,5,20⟩) case7Inverse1523) (
  Nat.add (scale (mul3 a b c ⟨11,5,20⟩) case7Inverse1524) (
  Nat.add (scale (mul3 a b c ⟨13,5,20⟩) case7Inverse1525) (
  Nat.add (scale (mul3 a b c ⟨15,5,20⟩) case7Inverse1526) (
  Nat.add (scale (mul3 a b c ⟨17,5,20⟩) case7Inverse1527) (
  Nat.add (scale (mul3 a b c ⟨19,5,20⟩) case7Inverse1528) (
  Nat.add (scale (mul3 a b c ⟨1,7,20⟩) case7Inverse1529) (
  Nat.add (scale (mul3 a b c ⟨3,7,20⟩) case7Inverse1530) (
  Nat.add (scale (mul3 a b c ⟨5,7,20⟩) case7Inverse1531) (
  Nat.add (scale (mul3 a b c ⟨7,7,20⟩) case7Inverse1532) (
  Nat.add (scale (mul3 a b c ⟨9,7,20⟩) case7Inverse1533) (
  Nat.add (scale (mul3 a b c ⟨11,7,20⟩) case7Inverse1534) (
  Nat.add (scale (mul3 a b c ⟨13,7,20⟩) case7Inverse1535) (
    case7Dot1536 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot1440 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨7,1,19⟩) case7Inverse1440) (
  Nat.add (scale (mul3 a b c ⟨9,1,19⟩) case7Inverse1441) (
  Nat.add (scale (mul3 a b c ⟨11,1,19⟩) case7Inverse1442) (
  Nat.add (scale (mul3 a b c ⟨13,1,19⟩) case7Inverse1443) (
  Nat.add (scale (mul3 a b c ⟨15,1,19⟩) case7Inverse1444) (
  Nat.add (scale (mul3 a b c ⟨17,1,19⟩) case7Inverse1445) (
  Nat.add (scale (mul3 a b c ⟨19,1,19⟩) case7Inverse1446) (
  Nat.add (scale (mul3 a b c ⟨21,1,19⟩) case7Inverse1447) (
  Nat.add (scale (mul3 a b c ⟨23,1,19⟩) case7Inverse1448) (
  Nat.add (scale (mul3 a b c ⟨25,1,19⟩) case7Inverse1449) (
  Nat.add (scale (mul3 a b c ⟨1,3,19⟩) case7Inverse1450) (
  Nat.add (scale (mul3 a b c ⟨3,3,19⟩) case7Inverse1451) (
  Nat.add (scale (mul3 a b c ⟨5,3,19⟩) case7Inverse1452) (
  Nat.add (scale (mul3 a b c ⟨7,3,19⟩) case7Inverse1453) (
  Nat.add (scale (mul3 a b c ⟨9,3,19⟩) case7Inverse1454) (
  Nat.add (scale (mul3 a b c ⟨11,3,19⟩) case7Inverse1455) (
  Nat.add (scale (mul3 a b c ⟨13,3,19⟩) case7Inverse1456) (
  Nat.add (scale (mul3 a b c ⟨15,3,19⟩) case7Inverse1457) (
  Nat.add (scale (mul3 a b c ⟨17,3,19⟩) case7Inverse1458) (
  Nat.add (scale (mul3 a b c ⟨19,3,19⟩) case7Inverse1459) (
  Nat.add (scale (mul3 a b c ⟨21,3,19⟩) case7Inverse1460) (
  Nat.add (scale (mul3 a b c ⟨23,3,19⟩) case7Inverse1461) (
  Nat.add (scale (mul3 a b c ⟨1,5,19⟩) case7Inverse1462) (
  Nat.add (scale (mul3 a b c ⟨3,5,19⟩) case7Inverse1463) (
  Nat.add (scale (mul3 a b c ⟨5,5,19⟩) case7Inverse1464) (
  Nat.add (scale (mul3 a b c ⟨7,5,19⟩) case7Inverse1465) (
  Nat.add (scale (mul3 a b c ⟨9,5,19⟩) case7Inverse1466) (
  Nat.add (scale (mul3 a b c ⟨11,5,19⟩) case7Inverse1467) (
  Nat.add (scale (mul3 a b c ⟨13,5,19⟩) case7Inverse1468) (
  Nat.add (scale (mul3 a b c ⟨15,5,19⟩) case7Inverse1469) (
  Nat.add (scale (mul3 a b c ⟨17,5,19⟩) case7Inverse1470) (
  Nat.add (scale (mul3 a b c ⟨19,5,19⟩) case7Inverse1471) (
  Nat.add (scale (mul3 a b c ⟨1,7,19⟩) case7Inverse1472) (
  Nat.add (scale (mul3 a b c ⟨3,7,19⟩) case7Inverse1473) (
  Nat.add (scale (mul3 a b c ⟨5,7,19⟩) case7Inverse1474) (
  Nat.add (scale (mul3 a b c ⟨7,7,19⟩) case7Inverse1475) (
  Nat.add (scale (mul3 a b c ⟨9,7,19⟩) case7Inverse1476) (
  Nat.add (scale (mul3 a b c ⟨11,7,19⟩) case7Inverse1477) (
  Nat.add (scale (mul3 a b c ⟨13,7,19⟩) case7Inverse1478) (
  Nat.add (scale (mul3 a b c ⟨15,7,19⟩) case7Inverse1479) (
  Nat.add (scale (mul3 a b c ⟨1,9,19⟩) case7Inverse1480) (
  Nat.add (scale (mul3 a b c ⟨3,9,19⟩) case7Inverse1481) (
  Nat.add (scale (mul3 a b c ⟨5,9,19⟩) case7Inverse1482) (
  Nat.add (scale (mul3 a b c ⟨7,9,19⟩) case7Inverse1483) (
  Nat.add (scale (mul3 a b c ⟨9,9,19⟩) case7Inverse1484) (
  Nat.add (scale (mul3 a b c ⟨11,9,19⟩) case7Inverse1485) (
  Nat.add (scale (mul3 a b c ⟨1,11,19⟩) case7Inverse1486) (
  Nat.add (scale (mul3 a b c ⟨3,11,19⟩) case7Inverse1487) (
    case7Dot1488 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot1392 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨3,3,18⟩) case7Inverse1392) (
  Nat.add (scale (mul3 a b c ⟨5,3,18⟩) case7Inverse1393) (
  Nat.add (scale (mul3 a b c ⟨7,3,18⟩) case7Inverse1394) (
  Nat.add (scale (mul3 a b c ⟨9,3,18⟩) case7Inverse1395) (
  Nat.add (scale (mul3 a b c ⟨11,3,18⟩) case7Inverse1396) (
  Nat.add (scale (mul3 a b c ⟨13,3,18⟩) case7Inverse1397) (
  Nat.add (scale (mul3 a b c ⟨15,3,18⟩) case7Inverse1398) (
  Nat.add (scale (mul3 a b c ⟨17,3,18⟩) case7Inverse1399) (
  Nat.add (scale (mul3 a b c ⟨19,3,18⟩) case7Inverse1400) (
  Nat.add (scale (mul3 a b c ⟨21,3,18⟩) case7Inverse1401) (
  Nat.add (scale (mul3 a b c ⟨23,3,18⟩) case7Inverse1402) (
  Nat.add (scale (mul3 a b c ⟨1,5,18⟩) case7Inverse1403) (
  Nat.add (scale (mul3 a b c ⟨3,5,18⟩) case7Inverse1404) (
  Nat.add (scale (mul3 a b c ⟨5,5,18⟩) case7Inverse1405) (
  Nat.add (scale (mul3 a b c ⟨7,5,18⟩) case7Inverse1406) (
  Nat.add (scale (mul3 a b c ⟨9,5,18⟩) case7Inverse1407) (
  Nat.add (scale (mul3 a b c ⟨11,5,18⟩) case7Inverse1408) (
  Nat.add (scale (mul3 a b c ⟨13,5,18⟩) case7Inverse1409) (
  Nat.add (scale (mul3 a b c ⟨15,5,18⟩) case7Inverse1410) (
  Nat.add (scale (mul3 a b c ⟨17,5,18⟩) case7Inverse1411) (
  Nat.add (scale (mul3 a b c ⟨19,5,18⟩) case7Inverse1412) (
  Nat.add (scale (mul3 a b c ⟨1,7,18⟩) case7Inverse1413) (
  Nat.add (scale (mul3 a b c ⟨3,7,18⟩) case7Inverse1414) (
  Nat.add (scale (mul3 a b c ⟨5,7,18⟩) case7Inverse1415) (
  Nat.add (scale (mul3 a b c ⟨7,7,18⟩) case7Inverse1416) (
  Nat.add (scale (mul3 a b c ⟨9,7,18⟩) case7Inverse1417) (
  Nat.add (scale (mul3 a b c ⟨11,7,18⟩) case7Inverse1418) (
  Nat.add (scale (mul3 a b c ⟨13,7,18⟩) case7Inverse1419) (
  Nat.add (scale (mul3 a b c ⟨15,7,18⟩) case7Inverse1420) (
  Nat.add (scale (mul3 a b c ⟨1,9,18⟩) case7Inverse1421) (
  Nat.add (scale (mul3 a b c ⟨3,9,18⟩) case7Inverse1422) (
  Nat.add (scale (mul3 a b c ⟨5,9,18⟩) case7Inverse1423) (
  Nat.add (scale (mul3 a b c ⟨7,9,18⟩) case7Inverse1424) (
  Nat.add (scale (mul3 a b c ⟨9,9,18⟩) case7Inverse1425) (
  Nat.add (scale (mul3 a b c ⟨11,9,18⟩) case7Inverse1426) (
  Nat.add (scale (mul3 a b c ⟨13,9,18⟩) case7Inverse1427) (
  Nat.add (scale (mul3 a b c ⟨1,11,18⟩) case7Inverse1428) (
  Nat.add (scale (mul3 a b c ⟨3,11,18⟩) case7Inverse1429) (
  Nat.add (scale (mul3 a b c ⟨5,11,18⟩) case7Inverse1430) (
  Nat.add (scale (mul3 a b c ⟨7,11,18⟩) case7Inverse1431) (
  Nat.add (scale (mul3 a b c ⟨9,11,18⟩) case7Inverse1432) (
  Nat.add (scale (mul3 a b c ⟨1,13,18⟩) case7Inverse1433) (
  Nat.add (scale (mul3 a b c ⟨3,13,18⟩) case7Inverse1434) (
  Nat.add (scale (mul3 a b c ⟨5,13,18⟩) case7Inverse1435) (
  Nat.add (scale (mul3 a b c ⟨1,15,18⟩) case7Inverse1436) (
  Nat.add (scale (mul3 a b c ⟨1,1,19⟩) case7Inverse1437) (
  Nat.add (scale (mul3 a b c ⟨3,1,19⟩) case7Inverse1438) (
  Nat.add (scale (mul3 a b c ⟨5,1,19⟩) case7Inverse1439) (
    case7Dot1440 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot1344 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨7,5,17⟩) case7Inverse1344) (
  Nat.add (scale (mul3 a b c ⟨9,5,17⟩) case7Inverse1345) (
  Nat.add (scale (mul3 a b c ⟨11,5,17⟩) case7Inverse1346) (
  Nat.add (scale (mul3 a b c ⟨13,5,17⟩) case7Inverse1347) (
  Nat.add (scale (mul3 a b c ⟨15,5,17⟩) case7Inverse1348) (
  Nat.add (scale (mul3 a b c ⟨17,5,17⟩) case7Inverse1349) (
  Nat.add (scale (mul3 a b c ⟨19,5,17⟩) case7Inverse1350) (
  Nat.add (scale (mul3 a b c ⟨1,7,17⟩) case7Inverse1351) (
  Nat.add (scale (mul3 a b c ⟨3,7,17⟩) case7Inverse1352) (
  Nat.add (scale (mul3 a b c ⟨5,7,17⟩) case7Inverse1353) (
  Nat.add (scale (mul3 a b c ⟨7,7,17⟩) case7Inverse1354) (
  Nat.add (scale (mul3 a b c ⟨9,7,17⟩) case7Inverse1355) (
  Nat.add (scale (mul3 a b c ⟨11,7,17⟩) case7Inverse1356) (
  Nat.add (scale (mul3 a b c ⟨13,7,17⟩) case7Inverse1357) (
  Nat.add (scale (mul3 a b c ⟨15,7,17⟩) case7Inverse1358) (
  Nat.add (scale (mul3 a b c ⟨17,7,17⟩) case7Inverse1359) (
  Nat.add (scale (mul3 a b c ⟨1,9,17⟩) case7Inverse1360) (
  Nat.add (scale (mul3 a b c ⟨3,9,17⟩) case7Inverse1361) (
  Nat.add (scale (mul3 a b c ⟨5,9,17⟩) case7Inverse1362) (
  Nat.add (scale (mul3 a b c ⟨7,9,17⟩) case7Inverse1363) (
  Nat.add (scale (mul3 a b c ⟨9,9,17⟩) case7Inverse1364) (
  Nat.add (scale (mul3 a b c ⟨11,9,17⟩) case7Inverse1365) (
  Nat.add (scale (mul3 a b c ⟨13,9,17⟩) case7Inverse1366) (
  Nat.add (scale (mul3 a b c ⟨1,11,17⟩) case7Inverse1367) (
  Nat.add (scale (mul3 a b c ⟨3,11,17⟩) case7Inverse1368) (
  Nat.add (scale (mul3 a b c ⟨5,11,17⟩) case7Inverse1369) (
  Nat.add (scale (mul3 a b c ⟨7,11,17⟩) case7Inverse1370) (
  Nat.add (scale (mul3 a b c ⟨9,11,17⟩) case7Inverse1371) (
  Nat.add (scale (mul3 a b c ⟨1,13,17⟩) case7Inverse1372) (
  Nat.add (scale (mul3 a b c ⟨3,13,17⟩) case7Inverse1373) (
  Nat.add (scale (mul3 a b c ⟨5,13,17⟩) case7Inverse1374) (
  Nat.add (scale (mul3 a b c ⟨1,15,17⟩) case7Inverse1375) (
  Nat.add (scale (mul3 a b c ⟨3,15,17⟩) case7Inverse1376) (
  Nat.add (scale (mul3 a b c ⟨1,1,18⟩) case7Inverse1377) (
  Nat.add (scale (mul3 a b c ⟨3,1,18⟩) case7Inverse1378) (
  Nat.add (scale (mul3 a b c ⟨5,1,18⟩) case7Inverse1379) (
  Nat.add (scale (mul3 a b c ⟨7,1,18⟩) case7Inverse1380) (
  Nat.add (scale (mul3 a b c ⟨9,1,18⟩) case7Inverse1381) (
  Nat.add (scale (mul3 a b c ⟨11,1,18⟩) case7Inverse1382) (
  Nat.add (scale (mul3 a b c ⟨13,1,18⟩) case7Inverse1383) (
  Nat.add (scale (mul3 a b c ⟨15,1,18⟩) case7Inverse1384) (
  Nat.add (scale (mul3 a b c ⟨17,1,18⟩) case7Inverse1385) (
  Nat.add (scale (mul3 a b c ⟨19,1,18⟩) case7Inverse1386) (
  Nat.add (scale (mul3 a b c ⟨21,1,18⟩) case7Inverse1387) (
  Nat.add (scale (mul3 a b c ⟨23,1,18⟩) case7Inverse1388) (
  Nat.add (scale (mul3 a b c ⟨25,1,18⟩) case7Inverse1389) (
  Nat.add (scale (mul3 a b c ⟨27,1,18⟩) case7Inverse1390) (
  Nat.add (scale (mul3 a b c ⟨1,3,18⟩) case7Inverse1391) (
    case7Dot1392 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot1296 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨17,7,16⟩) case7Inverse1296) (
  Nat.add (scale (mul3 a b c ⟨1,9,16⟩) case7Inverse1297) (
  Nat.add (scale (mul3 a b c ⟨3,9,16⟩) case7Inverse1298) (
  Nat.add (scale (mul3 a b c ⟨5,9,16⟩) case7Inverse1299) (
  Nat.add (scale (mul3 a b c ⟨7,9,16⟩) case7Inverse1300) (
  Nat.add (scale (mul3 a b c ⟨9,9,16⟩) case7Inverse1301) (
  Nat.add (scale (mul3 a b c ⟨11,9,16⟩) case7Inverse1302) (
  Nat.add (scale (mul3 a b c ⟨13,9,16⟩) case7Inverse1303) (
  Nat.add (scale (mul3 a b c ⟨1,11,16⟩) case7Inverse1304) (
  Nat.add (scale (mul3 a b c ⟨3,11,16⟩) case7Inverse1305) (
  Nat.add (scale (mul3 a b c ⟨5,11,16⟩) case7Inverse1306) (
  Nat.add (scale (mul3 a b c ⟨7,11,16⟩) case7Inverse1307) (
  Nat.add (scale (mul3 a b c ⟨9,11,16⟩) case7Inverse1308) (
  Nat.add (scale (mul3 a b c ⟨1,13,16⟩) case7Inverse1309) (
  Nat.add (scale (mul3 a b c ⟨3,13,16⟩) case7Inverse1310) (
  Nat.add (scale (mul3 a b c ⟨5,13,16⟩) case7Inverse1311) (
  Nat.add (scale (mul3 a b c ⟨7,13,16⟩) case7Inverse1312) (
  Nat.add (scale (mul3 a b c ⟨1,15,16⟩) case7Inverse1313) (
  Nat.add (scale (mul3 a b c ⟨3,15,16⟩) case7Inverse1314) (
  Nat.add (scale (mul3 a b c ⟨1,1,17⟩) case7Inverse1315) (
  Nat.add (scale (mul3 a b c ⟨3,1,17⟩) case7Inverse1316) (
  Nat.add (scale (mul3 a b c ⟨5,1,17⟩) case7Inverse1317) (
  Nat.add (scale (mul3 a b c ⟨7,1,17⟩) case7Inverse1318) (
  Nat.add (scale (mul3 a b c ⟨9,1,17⟩) case7Inverse1319) (
  Nat.add (scale (mul3 a b c ⟨11,1,17⟩) case7Inverse1320) (
  Nat.add (scale (mul3 a b c ⟨13,1,17⟩) case7Inverse1321) (
  Nat.add (scale (mul3 a b c ⟨15,1,17⟩) case7Inverse1322) (
  Nat.add (scale (mul3 a b c ⟨17,1,17⟩) case7Inverse1323) (
  Nat.add (scale (mul3 a b c ⟨19,1,17⟩) case7Inverse1324) (
  Nat.add (scale (mul3 a b c ⟨21,1,17⟩) case7Inverse1325) (
  Nat.add (scale (mul3 a b c ⟨23,1,17⟩) case7Inverse1326) (
  Nat.add (scale (mul3 a b c ⟨25,1,17⟩) case7Inverse1327) (
  Nat.add (scale (mul3 a b c ⟨27,1,17⟩) case7Inverse1328) (
  Nat.add (scale (mul3 a b c ⟨1,3,17⟩) case7Inverse1329) (
  Nat.add (scale (mul3 a b c ⟨3,3,17⟩) case7Inverse1330) (
  Nat.add (scale (mul3 a b c ⟨5,3,17⟩) case7Inverse1331) (
  Nat.add (scale (mul3 a b c ⟨7,3,17⟩) case7Inverse1332) (
  Nat.add (scale (mul3 a b c ⟨9,3,17⟩) case7Inverse1333) (
  Nat.add (scale (mul3 a b c ⟨11,3,17⟩) case7Inverse1334) (
  Nat.add (scale (mul3 a b c ⟨13,3,17⟩) case7Inverse1335) (
  Nat.add (scale (mul3 a b c ⟨15,3,17⟩) case7Inverse1336) (
  Nat.add (scale (mul3 a b c ⟨17,3,17⟩) case7Inverse1337) (
  Nat.add (scale (mul3 a b c ⟨19,3,17⟩) case7Inverse1338) (
  Nat.add (scale (mul3 a b c ⟨21,3,17⟩) case7Inverse1339) (
  Nat.add (scale (mul3 a b c ⟨23,3,17⟩) case7Inverse1340) (
  Nat.add (scale (mul3 a b c ⟨1,5,17⟩) case7Inverse1341) (
  Nat.add (scale (mul3 a b c ⟨3,5,17⟩) case7Inverse1342) (
  Nat.add (scale (mul3 a b c ⟨5,5,17⟩) case7Inverse1343) (
    case7Dot1344 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot1248 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨7,13,15⟩) case7Inverse1248) (
  Nat.add (scale (mul3 a b c ⟨1,15,15⟩) case7Inverse1249) (
  Nat.add (scale (mul3 a b c ⟨3,15,15⟩) case7Inverse1250) (
  Nat.add (scale (mul3 a b c ⟨1,1,16⟩) case7Inverse1251) (
  Nat.add (scale (mul3 a b c ⟨3,1,16⟩) case7Inverse1252) (
  Nat.add (scale (mul3 a b c ⟨5,1,16⟩) case7Inverse1253) (
  Nat.add (scale (mul3 a b c ⟨7,1,16⟩) case7Inverse1254) (
  Nat.add (scale (mul3 a b c ⟨9,1,16⟩) case7Inverse1255) (
  Nat.add (scale (mul3 a b c ⟨11,1,16⟩) case7Inverse1256) (
  Nat.add (scale (mul3 a b c ⟨13,1,16⟩) case7Inverse1257) (
  Nat.add (scale (mul3 a b c ⟨15,1,16⟩) case7Inverse1258) (
  Nat.add (scale (mul3 a b c ⟨17,1,16⟩) case7Inverse1259) (
  Nat.add (scale (mul3 a b c ⟨19,1,16⟩) case7Inverse1260) (
  Nat.add (scale (mul3 a b c ⟨21,1,16⟩) case7Inverse1261) (
  Nat.add (scale (mul3 a b c ⟨23,1,16⟩) case7Inverse1262) (
  Nat.add (scale (mul3 a b c ⟨25,1,16⟩) case7Inverse1263) (
  Nat.add (scale (mul3 a b c ⟨27,1,16⟩) case7Inverse1264) (
  Nat.add (scale (mul3 a b c ⟨1,3,16⟩) case7Inverse1265) (
  Nat.add (scale (mul3 a b c ⟨3,3,16⟩) case7Inverse1266) (
  Nat.add (scale (mul3 a b c ⟨5,3,16⟩) case7Inverse1267) (
  Nat.add (scale (mul3 a b c ⟨7,3,16⟩) case7Inverse1268) (
  Nat.add (scale (mul3 a b c ⟨9,3,16⟩) case7Inverse1269) (
  Nat.add (scale (mul3 a b c ⟨11,3,16⟩) case7Inverse1270) (
  Nat.add (scale (mul3 a b c ⟨13,3,16⟩) case7Inverse1271) (
  Nat.add (scale (mul3 a b c ⟨15,3,16⟩) case7Inverse1272) (
  Nat.add (scale (mul3 a b c ⟨17,3,16⟩) case7Inverse1273) (
  Nat.add (scale (mul3 a b c ⟨19,3,16⟩) case7Inverse1274) (
  Nat.add (scale (mul3 a b c ⟨21,3,16⟩) case7Inverse1275) (
  Nat.add (scale (mul3 a b c ⟨23,3,16⟩) case7Inverse1276) (
  Nat.add (scale (mul3 a b c ⟨1,5,16⟩) case7Inverse1277) (
  Nat.add (scale (mul3 a b c ⟨3,5,16⟩) case7Inverse1278) (
  Nat.add (scale (mul3 a b c ⟨5,5,16⟩) case7Inverse1279) (
  Nat.add (scale (mul3 a b c ⟨7,5,16⟩) case7Inverse1280) (
  Nat.add (scale (mul3 a b c ⟨9,5,16⟩) case7Inverse1281) (
  Nat.add (scale (mul3 a b c ⟨11,5,16⟩) case7Inverse1282) (
  Nat.add (scale (mul3 a b c ⟨13,5,16⟩) case7Inverse1283) (
  Nat.add (scale (mul3 a b c ⟨15,5,16⟩) case7Inverse1284) (
  Nat.add (scale (mul3 a b c ⟨17,5,16⟩) case7Inverse1285) (
  Nat.add (scale (mul3 a b c ⟨19,5,16⟩) case7Inverse1286) (
  Nat.add (scale (mul3 a b c ⟨21,5,16⟩) case7Inverse1287) (
  Nat.add (scale (mul3 a b c ⟨1,7,16⟩) case7Inverse1288) (
  Nat.add (scale (mul3 a b c ⟨3,7,16⟩) case7Inverse1289) (
  Nat.add (scale (mul3 a b c ⟨5,7,16⟩) case7Inverse1290) (
  Nat.add (scale (mul3 a b c ⟨7,7,16⟩) case7Inverse1291) (
  Nat.add (scale (mul3 a b c ⟨9,7,16⟩) case7Inverse1292) (
  Nat.add (scale (mul3 a b c ⟨11,7,16⟩) case7Inverse1293) (
  Nat.add (scale (mul3 a b c ⟨13,7,16⟩) case7Inverse1294) (
  Nat.add (scale (mul3 a b c ⟨15,7,16⟩) case7Inverse1295) (
    case7Dot1296 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot1200 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨3,3,15⟩) case7Inverse1200) (
  Nat.add (scale (mul3 a b c ⟨5,3,15⟩) case7Inverse1201) (
  Nat.add (scale (mul3 a b c ⟨7,3,15⟩) case7Inverse1202) (
  Nat.add (scale (mul3 a b c ⟨9,3,15⟩) case7Inverse1203) (
  Nat.add (scale (mul3 a b c ⟨11,3,15⟩) case7Inverse1204) (
  Nat.add (scale (mul3 a b c ⟨13,3,15⟩) case7Inverse1205) (
  Nat.add (scale (mul3 a b c ⟨15,3,15⟩) case7Inverse1206) (
  Nat.add (scale (mul3 a b c ⟨17,3,15⟩) case7Inverse1207) (
  Nat.add (scale (mul3 a b c ⟨19,3,15⟩) case7Inverse1208) (
  Nat.add (scale (mul3 a b c ⟨21,3,15⟩) case7Inverse1209) (
  Nat.add (scale (mul3 a b c ⟨23,3,15⟩) case7Inverse1210) (
  Nat.add (scale (mul3 a b c ⟨25,3,15⟩) case7Inverse1211) (
  Nat.add (scale (mul3 a b c ⟨1,5,15⟩) case7Inverse1212) (
  Nat.add (scale (mul3 a b c ⟨3,5,15⟩) case7Inverse1213) (
  Nat.add (scale (mul3 a b c ⟨5,5,15⟩) case7Inverse1214) (
  Nat.add (scale (mul3 a b c ⟨7,5,15⟩) case7Inverse1215) (
  Nat.add (scale (mul3 a b c ⟨9,5,15⟩) case7Inverse1216) (
  Nat.add (scale (mul3 a b c ⟨11,5,15⟩) case7Inverse1217) (
  Nat.add (scale (mul3 a b c ⟨13,5,15⟩) case7Inverse1218) (
  Nat.add (scale (mul3 a b c ⟨15,5,15⟩) case7Inverse1219) (
  Nat.add (scale (mul3 a b c ⟨17,5,15⟩) case7Inverse1220) (
  Nat.add (scale (mul3 a b c ⟨19,5,15⟩) case7Inverse1221) (
  Nat.add (scale (mul3 a b c ⟨21,5,15⟩) case7Inverse1222) (
  Nat.add (scale (mul3 a b c ⟨1,7,15⟩) case7Inverse1223) (
  Nat.add (scale (mul3 a b c ⟨3,7,15⟩) case7Inverse1224) (
  Nat.add (scale (mul3 a b c ⟨5,7,15⟩) case7Inverse1225) (
  Nat.add (scale (mul3 a b c ⟨7,7,15⟩) case7Inverse1226) (
  Nat.add (scale (mul3 a b c ⟨9,7,15⟩) case7Inverse1227) (
  Nat.add (scale (mul3 a b c ⟨11,7,15⟩) case7Inverse1228) (
  Nat.add (scale (mul3 a b c ⟨13,7,15⟩) case7Inverse1229) (
  Nat.add (scale (mul3 a b c ⟨15,7,15⟩) case7Inverse1230) (
  Nat.add (scale (mul3 a b c ⟨17,7,15⟩) case7Inverse1231) (
  Nat.add (scale (mul3 a b c ⟨1,9,15⟩) case7Inverse1232) (
  Nat.add (scale (mul3 a b c ⟨3,9,15⟩) case7Inverse1233) (
  Nat.add (scale (mul3 a b c ⟨5,9,15⟩) case7Inverse1234) (
  Nat.add (scale (mul3 a b c ⟨7,9,15⟩) case7Inverse1235) (
  Nat.add (scale (mul3 a b c ⟨9,9,15⟩) case7Inverse1236) (
  Nat.add (scale (mul3 a b c ⟨11,9,15⟩) case7Inverse1237) (
  Nat.add (scale (mul3 a b c ⟨13,9,15⟩) case7Inverse1238) (
  Nat.add (scale (mul3 a b c ⟨1,11,15⟩) case7Inverse1239) (
  Nat.add (scale (mul3 a b c ⟨3,11,15⟩) case7Inverse1240) (
  Nat.add (scale (mul3 a b c ⟨5,11,15⟩) case7Inverse1241) (
  Nat.add (scale (mul3 a b c ⟨7,11,15⟩) case7Inverse1242) (
  Nat.add (scale (mul3 a b c ⟨9,11,15⟩) case7Inverse1243) (
  Nat.add (scale (mul3 a b c ⟨11,11,15⟩) case7Inverse1244) (
  Nat.add (scale (mul3 a b c ⟨1,13,15⟩) case7Inverse1245) (
  Nat.add (scale (mul3 a b c ⟨3,13,15⟩) case7Inverse1246) (
  Nat.add (scale (mul3 a b c ⟨5,13,15⟩) case7Inverse1247) (
    case7Dot1248 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot1152 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨15,5,14⟩) case7Inverse1152) (
  Nat.add (scale (mul3 a b c ⟨17,5,14⟩) case7Inverse1153) (
  Nat.add (scale (mul3 a b c ⟨19,5,14⟩) case7Inverse1154) (
  Nat.add (scale (mul3 a b c ⟨21,5,14⟩) case7Inverse1155) (
  Nat.add (scale (mul3 a b c ⟨1,7,14⟩) case7Inverse1156) (
  Nat.add (scale (mul3 a b c ⟨3,7,14⟩) case7Inverse1157) (
  Nat.add (scale (mul3 a b c ⟨5,7,14⟩) case7Inverse1158) (
  Nat.add (scale (mul3 a b c ⟨7,7,14⟩) case7Inverse1159) (
  Nat.add (scale (mul3 a b c ⟨9,7,14⟩) case7Inverse1160) (
  Nat.add (scale (mul3 a b c ⟨11,7,14⟩) case7Inverse1161) (
  Nat.add (scale (mul3 a b c ⟨13,7,14⟩) case7Inverse1162) (
  Nat.add (scale (mul3 a b c ⟨15,7,14⟩) case7Inverse1163) (
  Nat.add (scale (mul3 a b c ⟨17,7,14⟩) case7Inverse1164) (
  Nat.add (scale (mul3 a b c ⟨1,9,14⟩) case7Inverse1165) (
  Nat.add (scale (mul3 a b c ⟨3,9,14⟩) case7Inverse1166) (
  Nat.add (scale (mul3 a b c ⟨5,9,14⟩) case7Inverse1167) (
  Nat.add (scale (mul3 a b c ⟨7,9,14⟩) case7Inverse1168) (
  Nat.add (scale (mul3 a b c ⟨9,9,14⟩) case7Inverse1169) (
  Nat.add (scale (mul3 a b c ⟨11,9,14⟩) case7Inverse1170) (
  Nat.add (scale (mul3 a b c ⟨13,9,14⟩) case7Inverse1171) (
  Nat.add (scale (mul3 a b c ⟨15,9,14⟩) case7Inverse1172) (
  Nat.add (scale (mul3 a b c ⟨1,11,14⟩) case7Inverse1173) (
  Nat.add (scale (mul3 a b c ⟨3,11,14⟩) case7Inverse1174) (
  Nat.add (scale (mul3 a b c ⟨5,11,14⟩) case7Inverse1175) (
  Nat.add (scale (mul3 a b c ⟨7,11,14⟩) case7Inverse1176) (
  Nat.add (scale (mul3 a b c ⟨9,11,14⟩) case7Inverse1177) (
  Nat.add (scale (mul3 a b c ⟨11,11,14⟩) case7Inverse1178) (
  Nat.add (scale (mul3 a b c ⟨1,13,14⟩) case7Inverse1179) (
  Nat.add (scale (mul3 a b c ⟨3,13,14⟩) case7Inverse1180) (
  Nat.add (scale (mul3 a b c ⟨5,13,14⟩) case7Inverse1181) (
  Nat.add (scale (mul3 a b c ⟨7,13,14⟩) case7Inverse1182) (
  Nat.add (scale (mul3 a b c ⟨1,15,14⟩) case7Inverse1183) (
  Nat.add (scale (mul3 a b c ⟨3,15,14⟩) case7Inverse1184) (
  Nat.add (scale (mul3 a b c ⟨1,1,15⟩) case7Inverse1185) (
  Nat.add (scale (mul3 a b c ⟨3,1,15⟩) case7Inverse1186) (
  Nat.add (scale (mul3 a b c ⟨5,1,15⟩) case7Inverse1187) (
  Nat.add (scale (mul3 a b c ⟨7,1,15⟩) case7Inverse1188) (
  Nat.add (scale (mul3 a b c ⟨9,1,15⟩) case7Inverse1189) (
  Nat.add (scale (mul3 a b c ⟨11,1,15⟩) case7Inverse1190) (
  Nat.add (scale (mul3 a b c ⟨13,1,15⟩) case7Inverse1191) (
  Nat.add (scale (mul3 a b c ⟨15,1,15⟩) case7Inverse1192) (
  Nat.add (scale (mul3 a b c ⟨17,1,15⟩) case7Inverse1193) (
  Nat.add (scale (mul3 a b c ⟨19,1,15⟩) case7Inverse1194) (
  Nat.add (scale (mul3 a b c ⟨21,1,15⟩) case7Inverse1195) (
  Nat.add (scale (mul3 a b c ⟨23,1,15⟩) case7Inverse1196) (
  Nat.add (scale (mul3 a b c ⟨25,1,15⟩) case7Inverse1197) (
  Nat.add (scale (mul3 a b c ⟨27,1,15⟩) case7Inverse1198) (
  Nat.add (scale (mul3 a b c ⟨1,3,15⟩) case7Inverse1199) (
    case7Dot1200 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot1104 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨15,9,13⟩) case7Inverse1104) (
  Nat.add (scale (mul3 a b c ⟨1,11,13⟩) case7Inverse1105) (
  Nat.add (scale (mul3 a b c ⟨3,11,13⟩) case7Inverse1106) (
  Nat.add (scale (mul3 a b c ⟨5,11,13⟩) case7Inverse1107) (
  Nat.add (scale (mul3 a b c ⟨7,11,13⟩) case7Inverse1108) (
  Nat.add (scale (mul3 a b c ⟨9,11,13⟩) case7Inverse1109) (
  Nat.add (scale (mul3 a b c ⟨11,11,13⟩) case7Inverse1110) (
  Nat.add (scale (mul3 a b c ⟨1,13,13⟩) case7Inverse1111) (
  Nat.add (scale (mul3 a b c ⟨3,13,13⟩) case7Inverse1112) (
  Nat.add (scale (mul3 a b c ⟨5,13,13⟩) case7Inverse1113) (
  Nat.add (scale (mul3 a b c ⟨7,13,13⟩) case7Inverse1114) (
  Nat.add (scale (mul3 a b c ⟨1,15,13⟩) case7Inverse1115) (
  Nat.add (scale (mul3 a b c ⟨3,15,13⟩) case7Inverse1116) (
  Nat.add (scale (mul3 a b c ⟨1,1,14⟩) case7Inverse1117) (
  Nat.add (scale (mul3 a b c ⟨3,1,14⟩) case7Inverse1118) (
  Nat.add (scale (mul3 a b c ⟨5,1,14⟩) case7Inverse1119) (
  Nat.add (scale (mul3 a b c ⟨7,1,14⟩) case7Inverse1120) (
  Nat.add (scale (mul3 a b c ⟨9,1,14⟩) case7Inverse1121) (
  Nat.add (scale (mul3 a b c ⟨11,1,14⟩) case7Inverse1122) (
  Nat.add (scale (mul3 a b c ⟨13,1,14⟩) case7Inverse1123) (
  Nat.add (scale (mul3 a b c ⟨15,1,14⟩) case7Inverse1124) (
  Nat.add (scale (mul3 a b c ⟨17,1,14⟩) case7Inverse1125) (
  Nat.add (scale (mul3 a b c ⟨19,1,14⟩) case7Inverse1126) (
  Nat.add (scale (mul3 a b c ⟨21,1,14⟩) case7Inverse1127) (
  Nat.add (scale (mul3 a b c ⟨23,1,14⟩) case7Inverse1128) (
  Nat.add (scale (mul3 a b c ⟨25,1,14⟩) case7Inverse1129) (
  Nat.add (scale (mul3 a b c ⟨27,1,14⟩) case7Inverse1130) (
  Nat.add (scale (mul3 a b c ⟨29,1,14⟩) case7Inverse1131) (
  Nat.add (scale (mul3 a b c ⟨1,3,14⟩) case7Inverse1132) (
  Nat.add (scale (mul3 a b c ⟨3,3,14⟩) case7Inverse1133) (
  Nat.add (scale (mul3 a b c ⟨5,3,14⟩) case7Inverse1134) (
  Nat.add (scale (mul3 a b c ⟨7,3,14⟩) case7Inverse1135) (
  Nat.add (scale (mul3 a b c ⟨9,3,14⟩) case7Inverse1136) (
  Nat.add (scale (mul3 a b c ⟨11,3,14⟩) case7Inverse1137) (
  Nat.add (scale (mul3 a b c ⟨13,3,14⟩) case7Inverse1138) (
  Nat.add (scale (mul3 a b c ⟨15,3,14⟩) case7Inverse1139) (
  Nat.add (scale (mul3 a b c ⟨17,3,14⟩) case7Inverse1140) (
  Nat.add (scale (mul3 a b c ⟨19,3,14⟩) case7Inverse1141) (
  Nat.add (scale (mul3 a b c ⟨21,3,14⟩) case7Inverse1142) (
  Nat.add (scale (mul3 a b c ⟨23,3,14⟩) case7Inverse1143) (
  Nat.add (scale (mul3 a b c ⟨25,3,14⟩) case7Inverse1144) (
  Nat.add (scale (mul3 a b c ⟨1,5,14⟩) case7Inverse1145) (
  Nat.add (scale (mul3 a b c ⟨3,5,14⟩) case7Inverse1146) (
  Nat.add (scale (mul3 a b c ⟨5,5,14⟩) case7Inverse1147) (
  Nat.add (scale (mul3 a b c ⟨7,5,14⟩) case7Inverse1148) (
  Nat.add (scale (mul3 a b c ⟨9,5,14⟩) case7Inverse1149) (
  Nat.add (scale (mul3 a b c ⟨11,5,14⟩) case7Inverse1150) (
  Nat.add (scale (mul3 a b c ⟨13,5,14⟩) case7Inverse1151) (
    case7Dot1152 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot1056 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨17,1,13⟩) case7Inverse1056) (
  Nat.add (scale (mul3 a b c ⟨19,1,13⟩) case7Inverse1057) (
  Nat.add (scale (mul3 a b c ⟨21,1,13⟩) case7Inverse1058) (
  Nat.add (scale (mul3 a b c ⟨23,1,13⟩) case7Inverse1059) (
  Nat.add (scale (mul3 a b c ⟨25,1,13⟩) case7Inverse1060) (
  Nat.add (scale (mul3 a b c ⟨27,1,13⟩) case7Inverse1061) (
  Nat.add (scale (mul3 a b c ⟨29,1,13⟩) case7Inverse1062) (
  Nat.add (scale (mul3 a b c ⟨1,3,13⟩) case7Inverse1063) (
  Nat.add (scale (mul3 a b c ⟨3,3,13⟩) case7Inverse1064) (
  Nat.add (scale (mul3 a b c ⟨5,3,13⟩) case7Inverse1065) (
  Nat.add (scale (mul3 a b c ⟨7,3,13⟩) case7Inverse1066) (
  Nat.add (scale (mul3 a b c ⟨9,3,13⟩) case7Inverse1067) (
  Nat.add (scale (mul3 a b c ⟨11,3,13⟩) case7Inverse1068) (
  Nat.add (scale (mul3 a b c ⟨13,3,13⟩) case7Inverse1069) (
  Nat.add (scale (mul3 a b c ⟨15,3,13⟩) case7Inverse1070) (
  Nat.add (scale (mul3 a b c ⟨17,3,13⟩) case7Inverse1071) (
  Nat.add (scale (mul3 a b c ⟨19,3,13⟩) case7Inverse1072) (
  Nat.add (scale (mul3 a b c ⟨21,3,13⟩) case7Inverse1073) (
  Nat.add (scale (mul3 a b c ⟨23,3,13⟩) case7Inverse1074) (
  Nat.add (scale (mul3 a b c ⟨25,3,13⟩) case7Inverse1075) (
  Nat.add (scale (mul3 a b c ⟨1,5,13⟩) case7Inverse1076) (
  Nat.add (scale (mul3 a b c ⟨3,5,13⟩) case7Inverse1077) (
  Nat.add (scale (mul3 a b c ⟨5,5,13⟩) case7Inverse1078) (
  Nat.add (scale (mul3 a b c ⟨7,5,13⟩) case7Inverse1079) (
  Nat.add (scale (mul3 a b c ⟨9,5,13⟩) case7Inverse1080) (
  Nat.add (scale (mul3 a b c ⟨11,5,13⟩) case7Inverse1081) (
  Nat.add (scale (mul3 a b c ⟨13,5,13⟩) case7Inverse1082) (
  Nat.add (scale (mul3 a b c ⟨15,5,13⟩) case7Inverse1083) (
  Nat.add (scale (mul3 a b c ⟨17,5,13⟩) case7Inverse1084) (
  Nat.add (scale (mul3 a b c ⟨19,5,13⟩) case7Inverse1085) (
  Nat.add (scale (mul3 a b c ⟨21,5,13⟩) case7Inverse1086) (
  Nat.add (scale (mul3 a b c ⟨1,7,13⟩) case7Inverse1087) (
  Nat.add (scale (mul3 a b c ⟨3,7,13⟩) case7Inverse1088) (
  Nat.add (scale (mul3 a b c ⟨5,7,13⟩) case7Inverse1089) (
  Nat.add (scale (mul3 a b c ⟨7,7,13⟩) case7Inverse1090) (
  Nat.add (scale (mul3 a b c ⟨9,7,13⟩) case7Inverse1091) (
  Nat.add (scale (mul3 a b c ⟨11,7,13⟩) case7Inverse1092) (
  Nat.add (scale (mul3 a b c ⟨13,7,13⟩) case7Inverse1093) (
  Nat.add (scale (mul3 a b c ⟨15,7,13⟩) case7Inverse1094) (
  Nat.add (scale (mul3 a b c ⟨17,7,13⟩) case7Inverse1095) (
  Nat.add (scale (mul3 a b c ⟨19,7,13⟩) case7Inverse1096) (
  Nat.add (scale (mul3 a b c ⟨1,9,13⟩) case7Inverse1097) (
  Nat.add (scale (mul3 a b c ⟨3,9,13⟩) case7Inverse1098) (
  Nat.add (scale (mul3 a b c ⟨5,9,13⟩) case7Inverse1099) (
  Nat.add (scale (mul3 a b c ⟨7,9,13⟩) case7Inverse1100) (
  Nat.add (scale (mul3 a b c ⟨9,9,13⟩) case7Inverse1101) (
  Nat.add (scale (mul3 a b c ⟨11,9,13⟩) case7Inverse1102) (
  Nat.add (scale (mul3 a b c ⟨13,9,13⟩) case7Inverse1103) (
    case7Dot1104 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot1008 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨7,5,12⟩) case7Inverse1008) (
  Nat.add (scale (mul3 a b c ⟨9,5,12⟩) case7Inverse1009) (
  Nat.add (scale (mul3 a b c ⟨11,5,12⟩) case7Inverse1010) (
  Nat.add (scale (mul3 a b c ⟨13,5,12⟩) case7Inverse1011) (
  Nat.add (scale (mul3 a b c ⟨15,5,12⟩) case7Inverse1012) (
  Nat.add (scale (mul3 a b c ⟨17,5,12⟩) case7Inverse1013) (
  Nat.add (scale (mul3 a b c ⟨19,5,12⟩) case7Inverse1014) (
  Nat.add (scale (mul3 a b c ⟨21,5,12⟩) case7Inverse1015) (
  Nat.add (scale (mul3 a b c ⟨23,5,12⟩) case7Inverse1016) (
  Nat.add (scale (mul3 a b c ⟨1,7,12⟩) case7Inverse1017) (
  Nat.add (scale (mul3 a b c ⟨3,7,12⟩) case7Inverse1018) (
  Nat.add (scale (mul3 a b c ⟨5,7,12⟩) case7Inverse1019) (
  Nat.add (scale (mul3 a b c ⟨7,7,12⟩) case7Inverse1020) (
  Nat.add (scale (mul3 a b c ⟨9,7,12⟩) case7Inverse1021) (
  Nat.add (scale (mul3 a b c ⟨11,7,12⟩) case7Inverse1022) (
  Nat.add (scale (mul3 a b c ⟨13,7,12⟩) case7Inverse1023) (
  Nat.add (scale (mul3 a b c ⟨15,7,12⟩) case7Inverse1024) (
  Nat.add (scale (mul3 a b c ⟨17,7,12⟩) case7Inverse1025) (
  Nat.add (scale (mul3 a b c ⟨19,7,12⟩) case7Inverse1026) (
  Nat.add (scale (mul3 a b c ⟨1,9,12⟩) case7Inverse1027) (
  Nat.add (scale (mul3 a b c ⟨3,9,12⟩) case7Inverse1028) (
  Nat.add (scale (mul3 a b c ⟨5,9,12⟩) case7Inverse1029) (
  Nat.add (scale (mul3 a b c ⟨7,9,12⟩) case7Inverse1030) (
  Nat.add (scale (mul3 a b c ⟨9,9,12⟩) case7Inverse1031) (
  Nat.add (scale (mul3 a b c ⟨11,9,12⟩) case7Inverse1032) (
  Nat.add (scale (mul3 a b c ⟨13,9,12⟩) case7Inverse1033) (
  Nat.add (scale (mul3 a b c ⟨15,9,12⟩) case7Inverse1034) (
  Nat.add (scale (mul3 a b c ⟨1,11,12⟩) case7Inverse1035) (
  Nat.add (scale (mul3 a b c ⟨3,11,12⟩) case7Inverse1036) (
  Nat.add (scale (mul3 a b c ⟨5,11,12⟩) case7Inverse1037) (
  Nat.add (scale (mul3 a b c ⟨7,11,12⟩) case7Inverse1038) (
  Nat.add (scale (mul3 a b c ⟨9,11,12⟩) case7Inverse1039) (
  Nat.add (scale (mul3 a b c ⟨11,11,12⟩) case7Inverse1040) (
  Nat.add (scale (mul3 a b c ⟨1,13,12⟩) case7Inverse1041) (
  Nat.add (scale (mul3 a b c ⟨3,13,12⟩) case7Inverse1042) (
  Nat.add (scale (mul3 a b c ⟨5,13,12⟩) case7Inverse1043) (
  Nat.add (scale (mul3 a b c ⟨7,13,12⟩) case7Inverse1044) (
  Nat.add (scale (mul3 a b c ⟨1,15,12⟩) case7Inverse1045) (
  Nat.add (scale (mul3 a b c ⟨3,15,12⟩) case7Inverse1046) (
  Nat.add (scale (mul3 a b c ⟨5,15,12⟩) case7Inverse1047) (
  Nat.add (scale (mul3 a b c ⟨1,1,13⟩) case7Inverse1048) (
  Nat.add (scale (mul3 a b c ⟨3,1,13⟩) case7Inverse1049) (
  Nat.add (scale (mul3 a b c ⟨5,1,13⟩) case7Inverse1050) (
  Nat.add (scale (mul3 a b c ⟨7,1,13⟩) case7Inverse1051) (
  Nat.add (scale (mul3 a b c ⟨9,1,13⟩) case7Inverse1052) (
  Nat.add (scale (mul3 a b c ⟨11,1,13⟩) case7Inverse1053) (
  Nat.add (scale (mul3 a b c ⟨13,1,13⟩) case7Inverse1054) (
  Nat.add (scale (mul3 a b c ⟨15,1,13⟩) case7Inverse1055) (
    case7Dot1056 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot960 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨11,9,11⟩) case7Inverse960) (
  Nat.add (scale (mul3 a b c ⟨13,9,11⟩) case7Inverse961) (
  Nat.add (scale (mul3 a b c ⟨15,9,11⟩) case7Inverse962) (
  Nat.add (scale (mul3 a b c ⟨1,11,11⟩) case7Inverse963) (
  Nat.add (scale (mul3 a b c ⟨3,11,11⟩) case7Inverse964) (
  Nat.add (scale (mul3 a b c ⟨5,11,11⟩) case7Inverse965) (
  Nat.add (scale (mul3 a b c ⟨7,11,11⟩) case7Inverse966) (
  Nat.add (scale (mul3 a b c ⟨9,11,11⟩) case7Inverse967) (
  Nat.add (scale (mul3 a b c ⟨11,11,11⟩) case7Inverse968) (
  Nat.add (scale (mul3 a b c ⟨1,13,11⟩) case7Inverse969) (
  Nat.add (scale (mul3 a b c ⟨3,13,11⟩) case7Inverse970) (
  Nat.add (scale (mul3 a b c ⟨5,13,11⟩) case7Inverse971) (
  Nat.add (scale (mul3 a b c ⟨7,13,11⟩) case7Inverse972) (
  Nat.add (scale (mul3 a b c ⟨9,13,11⟩) case7Inverse973) (
  Nat.add (scale (mul3 a b c ⟨1,15,11⟩) case7Inverse974) (
  Nat.add (scale (mul3 a b c ⟨3,15,11⟩) case7Inverse975) (
  Nat.add (scale (mul3 a b c ⟨5,15,11⟩) case7Inverse976) (
  Nat.add (scale (mul3 a b c ⟨1,1,12⟩) case7Inverse977) (
  Nat.add (scale (mul3 a b c ⟨3,1,12⟩) case7Inverse978) (
  Nat.add (scale (mul3 a b c ⟨5,1,12⟩) case7Inverse979) (
  Nat.add (scale (mul3 a b c ⟨7,1,12⟩) case7Inverse980) (
  Nat.add (scale (mul3 a b c ⟨9,1,12⟩) case7Inverse981) (
  Nat.add (scale (mul3 a b c ⟨11,1,12⟩) case7Inverse982) (
  Nat.add (scale (mul3 a b c ⟨13,1,12⟩) case7Inverse983) (
  Nat.add (scale (mul3 a b c ⟨15,1,12⟩) case7Inverse984) (
  Nat.add (scale (mul3 a b c ⟨17,1,12⟩) case7Inverse985) (
  Nat.add (scale (mul3 a b c ⟨19,1,12⟩) case7Inverse986) (
  Nat.add (scale (mul3 a b c ⟨21,1,12⟩) case7Inverse987) (
  Nat.add (scale (mul3 a b c ⟨23,1,12⟩) case7Inverse988) (
  Nat.add (scale (mul3 a b c ⟨25,1,12⟩) case7Inverse989) (
  Nat.add (scale (mul3 a b c ⟨27,1,12⟩) case7Inverse990) (
  Nat.add (scale (mul3 a b c ⟨29,1,12⟩) case7Inverse991) (
  Nat.add (scale (mul3 a b c ⟨1,3,12⟩) case7Inverse992) (
  Nat.add (scale (mul3 a b c ⟨3,3,12⟩) case7Inverse993) (
  Nat.add (scale (mul3 a b c ⟨5,3,12⟩) case7Inverse994) (
  Nat.add (scale (mul3 a b c ⟨7,3,12⟩) case7Inverse995) (
  Nat.add (scale (mul3 a b c ⟨9,3,12⟩) case7Inverse996) (
  Nat.add (scale (mul3 a b c ⟨11,3,12⟩) case7Inverse997) (
  Nat.add (scale (mul3 a b c ⟨13,3,12⟩) case7Inverse998) (
  Nat.add (scale (mul3 a b c ⟨15,3,12⟩) case7Inverse999) (
  Nat.add (scale (mul3 a b c ⟨17,3,12⟩) case7Inverse1000) (
  Nat.add (scale (mul3 a b c ⟨19,3,12⟩) case7Inverse1001) (
  Nat.add (scale (mul3 a b c ⟨21,3,12⟩) case7Inverse1002) (
  Nat.add (scale (mul3 a b c ⟨23,3,12⟩) case7Inverse1003) (
  Nat.add (scale (mul3 a b c ⟨25,3,12⟩) case7Inverse1004) (
  Nat.add (scale (mul3 a b c ⟨1,5,12⟩) case7Inverse1005) (
  Nat.add (scale (mul3 a b c ⟨3,5,12⟩) case7Inverse1006) (
  Nat.add (scale (mul3 a b c ⟨5,5,12⟩) case7Inverse1007) (
    case7Dot1008 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot912 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨17,1,11⟩) case7Inverse912) (
  Nat.add (scale (mul3 a b c ⟨19,1,11⟩) case7Inverse913) (
  Nat.add (scale (mul3 a b c ⟨21,1,11⟩) case7Inverse914) (
  Nat.add (scale (mul3 a b c ⟨23,1,11⟩) case7Inverse915) (
  Nat.add (scale (mul3 a b c ⟨25,1,11⟩) case7Inverse916) (
  Nat.add (scale (mul3 a b c ⟨27,1,11⟩) case7Inverse917) (
  Nat.add (scale (mul3 a b c ⟨29,1,11⟩) case7Inverse918) (
  Nat.add (scale (mul3 a b c ⟨1,3,11⟩) case7Inverse919) (
  Nat.add (scale (mul3 a b c ⟨3,3,11⟩) case7Inverse920) (
  Nat.add (scale (mul3 a b c ⟨5,3,11⟩) case7Inverse921) (
  Nat.add (scale (mul3 a b c ⟨7,3,11⟩) case7Inverse922) (
  Nat.add (scale (mul3 a b c ⟨9,3,11⟩) case7Inverse923) (
  Nat.add (scale (mul3 a b c ⟨11,3,11⟩) case7Inverse924) (
  Nat.add (scale (mul3 a b c ⟨13,3,11⟩) case7Inverse925) (
  Nat.add (scale (mul3 a b c ⟨15,3,11⟩) case7Inverse926) (
  Nat.add (scale (mul3 a b c ⟨17,3,11⟩) case7Inverse927) (
  Nat.add (scale (mul3 a b c ⟨19,3,11⟩) case7Inverse928) (
  Nat.add (scale (mul3 a b c ⟨21,3,11⟩) case7Inverse929) (
  Nat.add (scale (mul3 a b c ⟨23,3,11⟩) case7Inverse930) (
  Nat.add (scale (mul3 a b c ⟨25,3,11⟩) case7Inverse931) (
  Nat.add (scale (mul3 a b c ⟨27,3,11⟩) case7Inverse932) (
  Nat.add (scale (mul3 a b c ⟨1,5,11⟩) case7Inverse933) (
  Nat.add (scale (mul3 a b c ⟨3,5,11⟩) case7Inverse934) (
  Nat.add (scale (mul3 a b c ⟨5,5,11⟩) case7Inverse935) (
  Nat.add (scale (mul3 a b c ⟨7,5,11⟩) case7Inverse936) (
  Nat.add (scale (mul3 a b c ⟨9,5,11⟩) case7Inverse937) (
  Nat.add (scale (mul3 a b c ⟨11,5,11⟩) case7Inverse938) (
  Nat.add (scale (mul3 a b c ⟨13,5,11⟩) case7Inverse939) (
  Nat.add (scale (mul3 a b c ⟨15,5,11⟩) case7Inverse940) (
  Nat.add (scale (mul3 a b c ⟨17,5,11⟩) case7Inverse941) (
  Nat.add (scale (mul3 a b c ⟨19,5,11⟩) case7Inverse942) (
  Nat.add (scale (mul3 a b c ⟨21,5,11⟩) case7Inverse943) (
  Nat.add (scale (mul3 a b c ⟨23,5,11⟩) case7Inverse944) (
  Nat.add (scale (mul3 a b c ⟨1,7,11⟩) case7Inverse945) (
  Nat.add (scale (mul3 a b c ⟨3,7,11⟩) case7Inverse946) (
  Nat.add (scale (mul3 a b c ⟨5,7,11⟩) case7Inverse947) (
  Nat.add (scale (mul3 a b c ⟨7,7,11⟩) case7Inverse948) (
  Nat.add (scale (mul3 a b c ⟨9,7,11⟩) case7Inverse949) (
  Nat.add (scale (mul3 a b c ⟨11,7,11⟩) case7Inverse950) (
  Nat.add (scale (mul3 a b c ⟨13,7,11⟩) case7Inverse951) (
  Nat.add (scale (mul3 a b c ⟨15,7,11⟩) case7Inverse952) (
  Nat.add (scale (mul3 a b c ⟨17,7,11⟩) case7Inverse953) (
  Nat.add (scale (mul3 a b c ⟨19,7,11⟩) case7Inverse954) (
  Nat.add (scale (mul3 a b c ⟨1,9,11⟩) case7Inverse955) (
  Nat.add (scale (mul3 a b c ⟨3,9,11⟩) case7Inverse956) (
  Nat.add (scale (mul3 a b c ⟨5,9,11⟩) case7Inverse957) (
  Nat.add (scale (mul3 a b c ⟨7,9,11⟩) case7Inverse958) (
  Nat.add (scale (mul3 a b c ⟨9,9,11⟩) case7Inverse959) (
    case7Dot960 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot864 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨11,5,10⟩) case7Inverse864) (
  Nat.add (scale (mul3 a b c ⟨13,5,10⟩) case7Inverse865) (
  Nat.add (scale (mul3 a b c ⟨15,5,10⟩) case7Inverse866) (
  Nat.add (scale (mul3 a b c ⟨17,5,10⟩) case7Inverse867) (
  Nat.add (scale (mul3 a b c ⟨19,5,10⟩) case7Inverse868) (
  Nat.add (scale (mul3 a b c ⟨21,5,10⟩) case7Inverse869) (
  Nat.add (scale (mul3 a b c ⟨23,5,10⟩) case7Inverse870) (
  Nat.add (scale (mul3 a b c ⟨1,7,10⟩) case7Inverse871) (
  Nat.add (scale (mul3 a b c ⟨3,7,10⟩) case7Inverse872) (
  Nat.add (scale (mul3 a b c ⟨5,7,10⟩) case7Inverse873) (
  Nat.add (scale (mul3 a b c ⟨7,7,10⟩) case7Inverse874) (
  Nat.add (scale (mul3 a b c ⟨9,7,10⟩) case7Inverse875) (
  Nat.add (scale (mul3 a b c ⟨11,7,10⟩) case7Inverse876) (
  Nat.add (scale (mul3 a b c ⟨13,7,10⟩) case7Inverse877) (
  Nat.add (scale (mul3 a b c ⟨15,7,10⟩) case7Inverse878) (
  Nat.add (scale (mul3 a b c ⟨17,7,10⟩) case7Inverse879) (
  Nat.add (scale (mul3 a b c ⟨19,7,10⟩) case7Inverse880) (
  Nat.add (scale (mul3 a b c ⟨1,9,10⟩) case7Inverse881) (
  Nat.add (scale (mul3 a b c ⟨3,9,10⟩) case7Inverse882) (
  Nat.add (scale (mul3 a b c ⟨5,9,10⟩) case7Inverse883) (
  Nat.add (scale (mul3 a b c ⟨7,9,10⟩) case7Inverse884) (
  Nat.add (scale (mul3 a b c ⟨9,9,10⟩) case7Inverse885) (
  Nat.add (scale (mul3 a b c ⟨11,9,10⟩) case7Inverse886) (
  Nat.add (scale (mul3 a b c ⟨13,9,10⟩) case7Inverse887) (
  Nat.add (scale (mul3 a b c ⟨15,9,10⟩) case7Inverse888) (
  Nat.add (scale (mul3 a b c ⟨1,11,10⟩) case7Inverse889) (
  Nat.add (scale (mul3 a b c ⟨3,11,10⟩) case7Inverse890) (
  Nat.add (scale (mul3 a b c ⟨5,11,10⟩) case7Inverse891) (
  Nat.add (scale (mul3 a b c ⟨7,11,10⟩) case7Inverse892) (
  Nat.add (scale (mul3 a b c ⟨9,11,10⟩) case7Inverse893) (
  Nat.add (scale (mul3 a b c ⟨11,11,10⟩) case7Inverse894) (
  Nat.add (scale (mul3 a b c ⟨13,11,10⟩) case7Inverse895) (
  Nat.add (scale (mul3 a b c ⟨1,13,10⟩) case7Inverse896) (
  Nat.add (scale (mul3 a b c ⟨3,13,10⟩) case7Inverse897) (
  Nat.add (scale (mul3 a b c ⟨5,13,10⟩) case7Inverse898) (
  Nat.add (scale (mul3 a b c ⟨7,13,10⟩) case7Inverse899) (
  Nat.add (scale (mul3 a b c ⟨9,13,10⟩) case7Inverse900) (
  Nat.add (scale (mul3 a b c ⟨1,15,10⟩) case7Inverse901) (
  Nat.add (scale (mul3 a b c ⟨3,15,10⟩) case7Inverse902) (
  Nat.add (scale (mul3 a b c ⟨5,15,10⟩) case7Inverse903) (
  Nat.add (scale (mul3 a b c ⟨1,1,11⟩) case7Inverse904) (
  Nat.add (scale (mul3 a b c ⟨3,1,11⟩) case7Inverse905) (
  Nat.add (scale (mul3 a b c ⟨5,1,11⟩) case7Inverse906) (
  Nat.add (scale (mul3 a b c ⟨7,1,11⟩) case7Inverse907) (
  Nat.add (scale (mul3 a b c ⟨9,1,11⟩) case7Inverse908) (
  Nat.add (scale (mul3 a b c ⟨11,1,11⟩) case7Inverse909) (
  Nat.add (scale (mul3 a b c ⟨13,1,11⟩) case7Inverse910) (
  Nat.add (scale (mul3 a b c ⟨15,1,11⟩) case7Inverse911) (
    case7Dot912 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot816 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨5,11,9⟩) case7Inverse816) (
  Nat.add (scale (mul3 a b c ⟨7,11,9⟩) case7Inverse817) (
  Nat.add (scale (mul3 a b c ⟨9,11,9⟩) case7Inverse818) (
  Nat.add (scale (mul3 a b c ⟨11,11,9⟩) case7Inverse819) (
  Nat.add (scale (mul3 a b c ⟨13,11,9⟩) case7Inverse820) (
  Nat.add (scale (mul3 a b c ⟨1,13,9⟩) case7Inverse821) (
  Nat.add (scale (mul3 a b c ⟨3,13,9⟩) case7Inverse822) (
  Nat.add (scale (mul3 a b c ⟨5,13,9⟩) case7Inverse823) (
  Nat.add (scale (mul3 a b c ⟨7,13,9⟩) case7Inverse824) (
  Nat.add (scale (mul3 a b c ⟨9,13,9⟩) case7Inverse825) (
  Nat.add (scale (mul3 a b c ⟨1,15,9⟩) case7Inverse826) (
  Nat.add (scale (mul3 a b c ⟨3,15,9⟩) case7Inverse827) (
  Nat.add (scale (mul3 a b c ⟨5,15,9⟩) case7Inverse828) (
  Nat.add (scale (mul3 a b c ⟨1,1,10⟩) case7Inverse829) (
  Nat.add (scale (mul3 a b c ⟨3,1,10⟩) case7Inverse830) (
  Nat.add (scale (mul3 a b c ⟨5,1,10⟩) case7Inverse831) (
  Nat.add (scale (mul3 a b c ⟨7,1,10⟩) case7Inverse832) (
  Nat.add (scale (mul3 a b c ⟨9,1,10⟩) case7Inverse833) (
  Nat.add (scale (mul3 a b c ⟨11,1,10⟩) case7Inverse834) (
  Nat.add (scale (mul3 a b c ⟨13,1,10⟩) case7Inverse835) (
  Nat.add (scale (mul3 a b c ⟨15,1,10⟩) case7Inverse836) (
  Nat.add (scale (mul3 a b c ⟨17,1,10⟩) case7Inverse837) (
  Nat.add (scale (mul3 a b c ⟨19,1,10⟩) case7Inverse838) (
  Nat.add (scale (mul3 a b c ⟨21,1,10⟩) case7Inverse839) (
  Nat.add (scale (mul3 a b c ⟨23,1,10⟩) case7Inverse840) (
  Nat.add (scale (mul3 a b c ⟨25,1,10⟩) case7Inverse841) (
  Nat.add (scale (mul3 a b c ⟨27,1,10⟩) case7Inverse842) (
  Nat.add (scale (mul3 a b c ⟨29,1,10⟩) case7Inverse843) (
  Nat.add (scale (mul3 a b c ⟨31,1,10⟩) case7Inverse844) (
  Nat.add (scale (mul3 a b c ⟨1,3,10⟩) case7Inverse845) (
  Nat.add (scale (mul3 a b c ⟨3,3,10⟩) case7Inverse846) (
  Nat.add (scale (mul3 a b c ⟨5,3,10⟩) case7Inverse847) (
  Nat.add (scale (mul3 a b c ⟨7,3,10⟩) case7Inverse848) (
  Nat.add (scale (mul3 a b c ⟨9,3,10⟩) case7Inverse849) (
  Nat.add (scale (mul3 a b c ⟨11,3,10⟩) case7Inverse850) (
  Nat.add (scale (mul3 a b c ⟨13,3,10⟩) case7Inverse851) (
  Nat.add (scale (mul3 a b c ⟨15,3,10⟩) case7Inverse852) (
  Nat.add (scale (mul3 a b c ⟨17,3,10⟩) case7Inverse853) (
  Nat.add (scale (mul3 a b c ⟨19,3,10⟩) case7Inverse854) (
  Nat.add (scale (mul3 a b c ⟨21,3,10⟩) case7Inverse855) (
  Nat.add (scale (mul3 a b c ⟨23,3,10⟩) case7Inverse856) (
  Nat.add (scale (mul3 a b c ⟨25,3,10⟩) case7Inverse857) (
  Nat.add (scale (mul3 a b c ⟨27,3,10⟩) case7Inverse858) (
  Nat.add (scale (mul3 a b c ⟨1,5,10⟩) case7Inverse859) (
  Nat.add (scale (mul3 a b c ⟨3,5,10⟩) case7Inverse860) (
  Nat.add (scale (mul3 a b c ⟨5,5,10⟩) case7Inverse861) (
  Nat.add (scale (mul3 a b c ⟨7,5,10⟩) case7Inverse862) (
  Nat.add (scale (mul3 a b c ⟨9,5,10⟩) case7Inverse863) (
    case7Dot864 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot768 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨31,1,9⟩) case7Inverse768) (
  Nat.add (scale (mul3 a b c ⟨1,3,9⟩) case7Inverse769) (
  Nat.add (scale (mul3 a b c ⟨3,3,9⟩) case7Inverse770) (
  Nat.add (scale (mul3 a b c ⟨5,3,9⟩) case7Inverse771) (
  Nat.add (scale (mul3 a b c ⟨7,3,9⟩) case7Inverse772) (
  Nat.add (scale (mul3 a b c ⟨9,3,9⟩) case7Inverse773) (
  Nat.add (scale (mul3 a b c ⟨11,3,9⟩) case7Inverse774) (
  Nat.add (scale (mul3 a b c ⟨13,3,9⟩) case7Inverse775) (
  Nat.add (scale (mul3 a b c ⟨15,3,9⟩) case7Inverse776) (
  Nat.add (scale (mul3 a b c ⟨17,3,9⟩) case7Inverse777) (
  Nat.add (scale (mul3 a b c ⟨19,3,9⟩) case7Inverse778) (
  Nat.add (scale (mul3 a b c ⟨21,3,9⟩) case7Inverse779) (
  Nat.add (scale (mul3 a b c ⟨23,3,9⟩) case7Inverse780) (
  Nat.add (scale (mul3 a b c ⟨25,3,9⟩) case7Inverse781) (
  Nat.add (scale (mul3 a b c ⟨27,3,9⟩) case7Inverse782) (
  Nat.add (scale (mul3 a b c ⟨1,5,9⟩) case7Inverse783) (
  Nat.add (scale (mul3 a b c ⟨3,5,9⟩) case7Inverse784) (
  Nat.add (scale (mul3 a b c ⟨5,5,9⟩) case7Inverse785) (
  Nat.add (scale (mul3 a b c ⟨7,5,9⟩) case7Inverse786) (
  Nat.add (scale (mul3 a b c ⟨9,5,9⟩) case7Inverse787) (
  Nat.add (scale (mul3 a b c ⟨11,5,9⟩) case7Inverse788) (
  Nat.add (scale (mul3 a b c ⟨13,5,9⟩) case7Inverse789) (
  Nat.add (scale (mul3 a b c ⟨15,5,9⟩) case7Inverse790) (
  Nat.add (scale (mul3 a b c ⟨17,5,9⟩) case7Inverse791) (
  Nat.add (scale (mul3 a b c ⟨19,5,9⟩) case7Inverse792) (
  Nat.add (scale (mul3 a b c ⟨21,5,9⟩) case7Inverse793) (
  Nat.add (scale (mul3 a b c ⟨23,5,9⟩) case7Inverse794) (
  Nat.add (scale (mul3 a b c ⟨1,7,9⟩) case7Inverse795) (
  Nat.add (scale (mul3 a b c ⟨3,7,9⟩) case7Inverse796) (
  Nat.add (scale (mul3 a b c ⟨5,7,9⟩) case7Inverse797) (
  Nat.add (scale (mul3 a b c ⟨7,7,9⟩) case7Inverse798) (
  Nat.add (scale (mul3 a b c ⟨9,7,9⟩) case7Inverse799) (
  Nat.add (scale (mul3 a b c ⟨11,7,9⟩) case7Inverse800) (
  Nat.add (scale (mul3 a b c ⟨13,7,9⟩) case7Inverse801) (
  Nat.add (scale (mul3 a b c ⟨15,7,9⟩) case7Inverse802) (
  Nat.add (scale (mul3 a b c ⟨17,7,9⟩) case7Inverse803) (
  Nat.add (scale (mul3 a b c ⟨19,7,9⟩) case7Inverse804) (
  Nat.add (scale (mul3 a b c ⟨1,9,9⟩) case7Inverse805) (
  Nat.add (scale (mul3 a b c ⟨3,9,9⟩) case7Inverse806) (
  Nat.add (scale (mul3 a b c ⟨5,9,9⟩) case7Inverse807) (
  Nat.add (scale (mul3 a b c ⟨7,9,9⟩) case7Inverse808) (
  Nat.add (scale (mul3 a b c ⟨9,9,9⟩) case7Inverse809) (
  Nat.add (scale (mul3 a b c ⟨11,9,9⟩) case7Inverse810) (
  Nat.add (scale (mul3 a b c ⟨13,9,9⟩) case7Inverse811) (
  Nat.add (scale (mul3 a b c ⟨15,9,9⟩) case7Inverse812) (
  Nat.add (scale (mul3 a b c ⟨17,9,9⟩) case7Inverse813) (
  Nat.add (scale (mul3 a b c ⟨1,11,9⟩) case7Inverse814) (
  Nat.add (scale (mul3 a b c ⟨3,11,9⟩) case7Inverse815) (
    case7Dot816 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot720 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨5,7,8⟩) case7Inverse720) (
  Nat.add (scale (mul3 a b c ⟨7,7,8⟩) case7Inverse721) (
  Nat.add (scale (mul3 a b c ⟨9,7,8⟩) case7Inverse722) (
  Nat.add (scale (mul3 a b c ⟨11,7,8⟩) case7Inverse723) (
  Nat.add (scale (mul3 a b c ⟨13,7,8⟩) case7Inverse724) (
  Nat.add (scale (mul3 a b c ⟨15,7,8⟩) case7Inverse725) (
  Nat.add (scale (mul3 a b c ⟨17,7,8⟩) case7Inverse726) (
  Nat.add (scale (mul3 a b c ⟨19,7,8⟩) case7Inverse727) (
  Nat.add (scale (mul3 a b c ⟨21,7,8⟩) case7Inverse728) (
  Nat.add (scale (mul3 a b c ⟨1,9,8⟩) case7Inverse729) (
  Nat.add (scale (mul3 a b c ⟨3,9,8⟩) case7Inverse730) (
  Nat.add (scale (mul3 a b c ⟨5,9,8⟩) case7Inverse731) (
  Nat.add (scale (mul3 a b c ⟨7,9,8⟩) case7Inverse732) (
  Nat.add (scale (mul3 a b c ⟨9,9,8⟩) case7Inverse733) (
  Nat.add (scale (mul3 a b c ⟨11,9,8⟩) case7Inverse734) (
  Nat.add (scale (mul3 a b c ⟨13,9,8⟩) case7Inverse735) (
  Nat.add (scale (mul3 a b c ⟨15,9,8⟩) case7Inverse736) (
  Nat.add (scale (mul3 a b c ⟨17,9,8⟩) case7Inverse737) (
  Nat.add (scale (mul3 a b c ⟨1,11,8⟩) case7Inverse738) (
  Nat.add (scale (mul3 a b c ⟨3,11,8⟩) case7Inverse739) (
  Nat.add (scale (mul3 a b c ⟨5,11,8⟩) case7Inverse740) (
  Nat.add (scale (mul3 a b c ⟨7,11,8⟩) case7Inverse741) (
  Nat.add (scale (mul3 a b c ⟨9,11,8⟩) case7Inverse742) (
  Nat.add (scale (mul3 a b c ⟨11,11,8⟩) case7Inverse743) (
  Nat.add (scale (mul3 a b c ⟨13,11,8⟩) case7Inverse744) (
  Nat.add (scale (mul3 a b c ⟨1,13,8⟩) case7Inverse745) (
  Nat.add (scale (mul3 a b c ⟨3,13,8⟩) case7Inverse746) (
  Nat.add (scale (mul3 a b c ⟨5,13,8⟩) case7Inverse747) (
  Nat.add (scale (mul3 a b c ⟨7,13,8⟩) case7Inverse748) (
  Nat.add (scale (mul3 a b c ⟨9,13,8⟩) case7Inverse749) (
  Nat.add (scale (mul3 a b c ⟨1,15,8⟩) case7Inverse750) (
  Nat.add (scale (mul3 a b c ⟨3,15,8⟩) case7Inverse751) (
  Nat.add (scale (mul3 a b c ⟨5,15,8⟩) case7Inverse752) (
  Nat.add (scale (mul3 a b c ⟨1,1,9⟩) case7Inverse753) (
  Nat.add (scale (mul3 a b c ⟨3,1,9⟩) case7Inverse754) (
  Nat.add (scale (mul3 a b c ⟨5,1,9⟩) case7Inverse755) (
  Nat.add (scale (mul3 a b c ⟨7,1,9⟩) case7Inverse756) (
  Nat.add (scale (mul3 a b c ⟨9,1,9⟩) case7Inverse757) (
  Nat.add (scale (mul3 a b c ⟨11,1,9⟩) case7Inverse758) (
  Nat.add (scale (mul3 a b c ⟨13,1,9⟩) case7Inverse759) (
  Nat.add (scale (mul3 a b c ⟨15,1,9⟩) case7Inverse760) (
  Nat.add (scale (mul3 a b c ⟨17,1,9⟩) case7Inverse761) (
  Nat.add (scale (mul3 a b c ⟨19,1,9⟩) case7Inverse762) (
  Nat.add (scale (mul3 a b c ⟨21,1,9⟩) case7Inverse763) (
  Nat.add (scale (mul3 a b c ⟨23,1,9⟩) case7Inverse764) (
  Nat.add (scale (mul3 a b c ⟨25,1,9⟩) case7Inverse765) (
  Nat.add (scale (mul3 a b c ⟨27,1,9⟩) case7Inverse766) (
  Nat.add (scale (mul3 a b c ⟨29,1,9⟩) case7Inverse767) (
    case7Dot768 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot672 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨1,15,7⟩) case7Inverse672) (
  Nat.add (scale (mul3 a b c ⟨3,15,7⟩) case7Inverse673) (
  Nat.add (scale (mul3 a b c ⟨5,15,7⟩) case7Inverse674) (
  Nat.add (scale (mul3 a b c ⟨7,15,7⟩) case7Inverse675) (
  Nat.add (scale (mul3 a b c ⟨1,1,8⟩) case7Inverse676) (
  Nat.add (scale (mul3 a b c ⟨3,1,8⟩) case7Inverse677) (
  Nat.add (scale (mul3 a b c ⟨5,1,8⟩) case7Inverse678) (
  Nat.add (scale (mul3 a b c ⟨7,1,8⟩) case7Inverse679) (
  Nat.add (scale (mul3 a b c ⟨9,1,8⟩) case7Inverse680) (
  Nat.add (scale (mul3 a b c ⟨11,1,8⟩) case7Inverse681) (
  Nat.add (scale (mul3 a b c ⟨13,1,8⟩) case7Inverse682) (
  Nat.add (scale (mul3 a b c ⟨15,1,8⟩) case7Inverse683) (
  Nat.add (scale (mul3 a b c ⟨17,1,8⟩) case7Inverse684) (
  Nat.add (scale (mul3 a b c ⟨19,1,8⟩) case7Inverse685) (
  Nat.add (scale (mul3 a b c ⟨21,1,8⟩) case7Inverse686) (
  Nat.add (scale (mul3 a b c ⟨23,1,8⟩) case7Inverse687) (
  Nat.add (scale (mul3 a b c ⟨25,1,8⟩) case7Inverse688) (
  Nat.add (scale (mul3 a b c ⟨27,1,8⟩) case7Inverse689) (
  Nat.add (scale (mul3 a b c ⟨29,1,8⟩) case7Inverse690) (
  Nat.add (scale (mul3 a b c ⟨31,1,8⟩) case7Inverse691) (
  Nat.add (scale (mul3 a b c ⟨1,3,8⟩) case7Inverse692) (
  Nat.add (scale (mul3 a b c ⟨3,3,8⟩) case7Inverse693) (
  Nat.add (scale (mul3 a b c ⟨5,3,8⟩) case7Inverse694) (
  Nat.add (scale (mul3 a b c ⟨7,3,8⟩) case7Inverse695) (
  Nat.add (scale (mul3 a b c ⟨9,3,8⟩) case7Inverse696) (
  Nat.add (scale (mul3 a b c ⟨11,3,8⟩) case7Inverse697) (
  Nat.add (scale (mul3 a b c ⟨13,3,8⟩) case7Inverse698) (
  Nat.add (scale (mul3 a b c ⟨15,3,8⟩) case7Inverse699) (
  Nat.add (scale (mul3 a b c ⟨17,3,8⟩) case7Inverse700) (
  Nat.add (scale (mul3 a b c ⟨19,3,8⟩) case7Inverse701) (
  Nat.add (scale (mul3 a b c ⟨21,3,8⟩) case7Inverse702) (
  Nat.add (scale (mul3 a b c ⟨23,3,8⟩) case7Inverse703) (
  Nat.add (scale (mul3 a b c ⟨25,3,8⟩) case7Inverse704) (
  Nat.add (scale (mul3 a b c ⟨27,3,8⟩) case7Inverse705) (
  Nat.add (scale (mul3 a b c ⟨1,5,8⟩) case7Inverse706) (
  Nat.add (scale (mul3 a b c ⟨3,5,8⟩) case7Inverse707) (
  Nat.add (scale (mul3 a b c ⟨5,5,8⟩) case7Inverse708) (
  Nat.add (scale (mul3 a b c ⟨7,5,8⟩) case7Inverse709) (
  Nat.add (scale (mul3 a b c ⟨9,5,8⟩) case7Inverse710) (
  Nat.add (scale (mul3 a b c ⟨11,5,8⟩) case7Inverse711) (
  Nat.add (scale (mul3 a b c ⟨13,5,8⟩) case7Inverse712) (
  Nat.add (scale (mul3 a b c ⟨15,5,8⟩) case7Inverse713) (
  Nat.add (scale (mul3 a b c ⟨17,5,8⟩) case7Inverse714) (
  Nat.add (scale (mul3 a b c ⟨19,5,8⟩) case7Inverse715) (
  Nat.add (scale (mul3 a b c ⟨21,5,8⟩) case7Inverse716) (
  Nat.add (scale (mul3 a b c ⟨23,5,8⟩) case7Inverse717) (
  Nat.add (scale (mul3 a b c ⟨1,7,8⟩) case7Inverse718) (
  Nat.add (scale (mul3 a b c ⟨3,7,8⟩) case7Inverse719) (
    case7Dot720 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot624 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨23,3,7⟩) case7Inverse624) (
  Nat.add (scale (mul3 a b c ⟨25,3,7⟩) case7Inverse625) (
  Nat.add (scale (mul3 a b c ⟨27,3,7⟩) case7Inverse626) (
  Nat.add (scale (mul3 a b c ⟨1,5,7⟩) case7Inverse627) (
  Nat.add (scale (mul3 a b c ⟨3,5,7⟩) case7Inverse628) (
  Nat.add (scale (mul3 a b c ⟨5,5,7⟩) case7Inverse629) (
  Nat.add (scale (mul3 a b c ⟨7,5,7⟩) case7Inverse630) (
  Nat.add (scale (mul3 a b c ⟨9,5,7⟩) case7Inverse631) (
  Nat.add (scale (mul3 a b c ⟨11,5,7⟩) case7Inverse632) (
  Nat.add (scale (mul3 a b c ⟨13,5,7⟩) case7Inverse633) (
  Nat.add (scale (mul3 a b c ⟨15,5,7⟩) case7Inverse634) (
  Nat.add (scale (mul3 a b c ⟨17,5,7⟩) case7Inverse635) (
  Nat.add (scale (mul3 a b c ⟨19,5,7⟩) case7Inverse636) (
  Nat.add (scale (mul3 a b c ⟨21,5,7⟩) case7Inverse637) (
  Nat.add (scale (mul3 a b c ⟨23,5,7⟩) case7Inverse638) (
  Nat.add (scale (mul3 a b c ⟨25,5,7⟩) case7Inverse639) (
  Nat.add (scale (mul3 a b c ⟨1,7,7⟩) case7Inverse640) (
  Nat.add (scale (mul3 a b c ⟨3,7,7⟩) case7Inverse641) (
  Nat.add (scale (mul3 a b c ⟨5,7,7⟩) case7Inverse642) (
  Nat.add (scale (mul3 a b c ⟨7,7,7⟩) case7Inverse643) (
  Nat.add (scale (mul3 a b c ⟨9,7,7⟩) case7Inverse644) (
  Nat.add (scale (mul3 a b c ⟨11,7,7⟩) case7Inverse645) (
  Nat.add (scale (mul3 a b c ⟨13,7,7⟩) case7Inverse646) (
  Nat.add (scale (mul3 a b c ⟨15,7,7⟩) case7Inverse647) (
  Nat.add (scale (mul3 a b c ⟨17,7,7⟩) case7Inverse648) (
  Nat.add (scale (mul3 a b c ⟨19,7,7⟩) case7Inverse649) (
  Nat.add (scale (mul3 a b c ⟨21,7,7⟩) case7Inverse650) (
  Nat.add (scale (mul3 a b c ⟨1,9,7⟩) case7Inverse651) (
  Nat.add (scale (mul3 a b c ⟨3,9,7⟩) case7Inverse652) (
  Nat.add (scale (mul3 a b c ⟨5,9,7⟩) case7Inverse653) (
  Nat.add (scale (mul3 a b c ⟨7,9,7⟩) case7Inverse654) (
  Nat.add (scale (mul3 a b c ⟨9,9,7⟩) case7Inverse655) (
  Nat.add (scale (mul3 a b c ⟨11,9,7⟩) case7Inverse656) (
  Nat.add (scale (mul3 a b c ⟨13,9,7⟩) case7Inverse657) (
  Nat.add (scale (mul3 a b c ⟨15,9,7⟩) case7Inverse658) (
  Nat.add (scale (mul3 a b c ⟨17,9,7⟩) case7Inverse659) (
  Nat.add (scale (mul3 a b c ⟨1,11,7⟩) case7Inverse660) (
  Nat.add (scale (mul3 a b c ⟨3,11,7⟩) case7Inverse661) (
  Nat.add (scale (mul3 a b c ⟨5,11,7⟩) case7Inverse662) (
  Nat.add (scale (mul3 a b c ⟨7,11,7⟩) case7Inverse663) (
  Nat.add (scale (mul3 a b c ⟨9,11,7⟩) case7Inverse664) (
  Nat.add (scale (mul3 a b c ⟨11,11,7⟩) case7Inverse665) (
  Nat.add (scale (mul3 a b c ⟨13,11,7⟩) case7Inverse666) (
  Nat.add (scale (mul3 a b c ⟨1,13,7⟩) case7Inverse667) (
  Nat.add (scale (mul3 a b c ⟨3,13,7⟩) case7Inverse668) (
  Nat.add (scale (mul3 a b c ⟨5,13,7⟩) case7Inverse669) (
  Nat.add (scale (mul3 a b c ⟨7,13,7⟩) case7Inverse670) (
  Nat.add (scale (mul3 a b c ⟨9,13,7⟩) case7Inverse671) (
    case7Dot672 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot576 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨11,9,6⟩) case7Inverse576) (
  Nat.add (scale (mul3 a b c ⟨13,9,6⟩) case7Inverse577) (
  Nat.add (scale (mul3 a b c ⟨15,9,6⟩) case7Inverse578) (
  Nat.add (scale (mul3 a b c ⟨17,9,6⟩) case7Inverse579) (
  Nat.add (scale (mul3 a b c ⟨1,11,6⟩) case7Inverse580) (
  Nat.add (scale (mul3 a b c ⟨3,11,6⟩) case7Inverse581) (
  Nat.add (scale (mul3 a b c ⟨5,11,6⟩) case7Inverse582) (
  Nat.add (scale (mul3 a b c ⟨7,11,6⟩) case7Inverse583) (
  Nat.add (scale (mul3 a b c ⟨9,11,6⟩) case7Inverse584) (
  Nat.add (scale (mul3 a b c ⟨11,11,6⟩) case7Inverse585) (
  Nat.add (scale (mul3 a b c ⟨13,11,6⟩) case7Inverse586) (
  Nat.add (scale (mul3 a b c ⟨1,13,6⟩) case7Inverse587) (
  Nat.add (scale (mul3 a b c ⟨3,13,6⟩) case7Inverse588) (
  Nat.add (scale (mul3 a b c ⟨5,13,6⟩) case7Inverse589) (
  Nat.add (scale (mul3 a b c ⟨7,13,6⟩) case7Inverse590) (
  Nat.add (scale (mul3 a b c ⟨9,13,6⟩) case7Inverse591) (
  Nat.add (scale (mul3 a b c ⟨11,13,6⟩) case7Inverse592) (
  Nat.add (scale (mul3 a b c ⟨1,15,6⟩) case7Inverse593) (
  Nat.add (scale (mul3 a b c ⟨3,15,6⟩) case7Inverse594) (
  Nat.add (scale (mul3 a b c ⟨5,15,6⟩) case7Inverse595) (
  Nat.add (scale (mul3 a b c ⟨7,15,6⟩) case7Inverse596) (
  Nat.add (scale (mul3 a b c ⟨1,1,7⟩) case7Inverse597) (
  Nat.add (scale (mul3 a b c ⟨3,1,7⟩) case7Inverse598) (
  Nat.add (scale (mul3 a b c ⟨5,1,7⟩) case7Inverse599) (
  Nat.add (scale (mul3 a b c ⟨7,1,7⟩) case7Inverse600) (
  Nat.add (scale (mul3 a b c ⟨9,1,7⟩) case7Inverse601) (
  Nat.add (scale (mul3 a b c ⟨11,1,7⟩) case7Inverse602) (
  Nat.add (scale (mul3 a b c ⟨13,1,7⟩) case7Inverse603) (
  Nat.add (scale (mul3 a b c ⟨15,1,7⟩) case7Inverse604) (
  Nat.add (scale (mul3 a b c ⟨17,1,7⟩) case7Inverse605) (
  Nat.add (scale (mul3 a b c ⟨19,1,7⟩) case7Inverse606) (
  Nat.add (scale (mul3 a b c ⟨21,1,7⟩) case7Inverse607) (
  Nat.add (scale (mul3 a b c ⟨23,1,7⟩) case7Inverse608) (
  Nat.add (scale (mul3 a b c ⟨25,1,7⟩) case7Inverse609) (
  Nat.add (scale (mul3 a b c ⟨27,1,7⟩) case7Inverse610) (
  Nat.add (scale (mul3 a b c ⟨29,1,7⟩) case7Inverse611) (
  Nat.add (scale (mul3 a b c ⟨31,1,7⟩) case7Inverse612) (
  Nat.add (scale (mul3 a b c ⟨1,3,7⟩) case7Inverse613) (
  Nat.add (scale (mul3 a b c ⟨3,3,7⟩) case7Inverse614) (
  Nat.add (scale (mul3 a b c ⟨5,3,7⟩) case7Inverse615) (
  Nat.add (scale (mul3 a b c ⟨7,3,7⟩) case7Inverse616) (
  Nat.add (scale (mul3 a b c ⟨9,3,7⟩) case7Inverse617) (
  Nat.add (scale (mul3 a b c ⟨11,3,7⟩) case7Inverse618) (
  Nat.add (scale (mul3 a b c ⟨13,3,7⟩) case7Inverse619) (
  Nat.add (scale (mul3 a b c ⟨15,3,7⟩) case7Inverse620) (
  Nat.add (scale (mul3 a b c ⟨17,3,7⟩) case7Inverse621) (
  Nat.add (scale (mul3 a b c ⟨19,3,7⟩) case7Inverse622) (
  Nat.add (scale (mul3 a b c ⟨21,3,7⟩) case7Inverse623) (
    case7Dot624 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot528 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨25,1,6⟩) case7Inverse528) (
  Nat.add (scale (mul3 a b c ⟨27,1,6⟩) case7Inverse529) (
  Nat.add (scale (mul3 a b c ⟨29,1,6⟩) case7Inverse530) (
  Nat.add (scale (mul3 a b c ⟨31,1,6⟩) case7Inverse531) (
  Nat.add (scale (mul3 a b c ⟨1,3,6⟩) case7Inverse532) (
  Nat.add (scale (mul3 a b c ⟨3,3,6⟩) case7Inverse533) (
  Nat.add (scale (mul3 a b c ⟨5,3,6⟩) case7Inverse534) (
  Nat.add (scale (mul3 a b c ⟨7,3,6⟩) case7Inverse535) (
  Nat.add (scale (mul3 a b c ⟨9,3,6⟩) case7Inverse536) (
  Nat.add (scale (mul3 a b c ⟨11,3,6⟩) case7Inverse537) (
  Nat.add (scale (mul3 a b c ⟨13,3,6⟩) case7Inverse538) (
  Nat.add (scale (mul3 a b c ⟨15,3,6⟩) case7Inverse539) (
  Nat.add (scale (mul3 a b c ⟨17,3,6⟩) case7Inverse540) (
  Nat.add (scale (mul3 a b c ⟨19,3,6⟩) case7Inverse541) (
  Nat.add (scale (mul3 a b c ⟨21,3,6⟩) case7Inverse542) (
  Nat.add (scale (mul3 a b c ⟨23,3,6⟩) case7Inverse543) (
  Nat.add (scale (mul3 a b c ⟨25,3,6⟩) case7Inverse544) (
  Nat.add (scale (mul3 a b c ⟨27,3,6⟩) case7Inverse545) (
  Nat.add (scale (mul3 a b c ⟨29,3,6⟩) case7Inverse546) (
  Nat.add (scale (mul3 a b c ⟨1,5,6⟩) case7Inverse547) (
  Nat.add (scale (mul3 a b c ⟨3,5,6⟩) case7Inverse548) (
  Nat.add (scale (mul3 a b c ⟨5,5,6⟩) case7Inverse549) (
  Nat.add (scale (mul3 a b c ⟨7,5,6⟩) case7Inverse550) (
  Nat.add (scale (mul3 a b c ⟨9,5,6⟩) case7Inverse551) (
  Nat.add (scale (mul3 a b c ⟨11,5,6⟩) case7Inverse552) (
  Nat.add (scale (mul3 a b c ⟨13,5,6⟩) case7Inverse553) (
  Nat.add (scale (mul3 a b c ⟨15,5,6⟩) case7Inverse554) (
  Nat.add (scale (mul3 a b c ⟨17,5,6⟩) case7Inverse555) (
  Nat.add (scale (mul3 a b c ⟨19,5,6⟩) case7Inverse556) (
  Nat.add (scale (mul3 a b c ⟨21,5,6⟩) case7Inverse557) (
  Nat.add (scale (mul3 a b c ⟨23,5,6⟩) case7Inverse558) (
  Nat.add (scale (mul3 a b c ⟨25,5,6⟩) case7Inverse559) (
  Nat.add (scale (mul3 a b c ⟨1,7,6⟩) case7Inverse560) (
  Nat.add (scale (mul3 a b c ⟨3,7,6⟩) case7Inverse561) (
  Nat.add (scale (mul3 a b c ⟨5,7,6⟩) case7Inverse562) (
  Nat.add (scale (mul3 a b c ⟨7,7,6⟩) case7Inverse563) (
  Nat.add (scale (mul3 a b c ⟨9,7,6⟩) case7Inverse564) (
  Nat.add (scale (mul3 a b c ⟨11,7,6⟩) case7Inverse565) (
  Nat.add (scale (mul3 a b c ⟨13,7,6⟩) case7Inverse566) (
  Nat.add (scale (mul3 a b c ⟨15,7,6⟩) case7Inverse567) (
  Nat.add (scale (mul3 a b c ⟨17,7,6⟩) case7Inverse568) (
  Nat.add (scale (mul3 a b c ⟨19,7,6⟩) case7Inverse569) (
  Nat.add (scale (mul3 a b c ⟨21,7,6⟩) case7Inverse570) (
  Nat.add (scale (mul3 a b c ⟨1,9,6⟩) case7Inverse571) (
  Nat.add (scale (mul3 a b c ⟨3,9,6⟩) case7Inverse572) (
  Nat.add (scale (mul3 a b c ⟨5,9,6⟩) case7Inverse573) (
  Nat.add (scale (mul3 a b c ⟨7,9,6⟩) case7Inverse574) (
  Nat.add (scale (mul3 a b c ⟨9,9,6⟩) case7Inverse575) (
    case7Dot576 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot480 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨5,7,5⟩) case7Inverse480) (
  Nat.add (scale (mul3 a b c ⟨7,7,5⟩) case7Inverse481) (
  Nat.add (scale (mul3 a b c ⟨9,7,5⟩) case7Inverse482) (
  Nat.add (scale (mul3 a b c ⟨11,7,5⟩) case7Inverse483) (
  Nat.add (scale (mul3 a b c ⟨13,7,5⟩) case7Inverse484) (
  Nat.add (scale (mul3 a b c ⟨15,7,5⟩) case7Inverse485) (
  Nat.add (scale (mul3 a b c ⟨17,7,5⟩) case7Inverse486) (
  Nat.add (scale (mul3 a b c ⟨19,7,5⟩) case7Inverse487) (
  Nat.add (scale (mul3 a b c ⟨21,7,5⟩) case7Inverse488) (
  Nat.add (scale (mul3 a b c ⟨1,9,5⟩) case7Inverse489) (
  Nat.add (scale (mul3 a b c ⟨3,9,5⟩) case7Inverse490) (
  Nat.add (scale (mul3 a b c ⟨5,9,5⟩) case7Inverse491) (
  Nat.add (scale (mul3 a b c ⟨7,9,5⟩) case7Inverse492) (
  Nat.add (scale (mul3 a b c ⟨9,9,5⟩) case7Inverse493) (
  Nat.add (scale (mul3 a b c ⟨11,9,5⟩) case7Inverse494) (
  Nat.add (scale (mul3 a b c ⟨13,9,5⟩) case7Inverse495) (
  Nat.add (scale (mul3 a b c ⟨15,9,5⟩) case7Inverse496) (
  Nat.add (scale (mul3 a b c ⟨17,9,5⟩) case7Inverse497) (
  Nat.add (scale (mul3 a b c ⟨1,11,5⟩) case7Inverse498) (
  Nat.add (scale (mul3 a b c ⟨3,11,5⟩) case7Inverse499) (
  Nat.add (scale (mul3 a b c ⟨5,11,5⟩) case7Inverse500) (
  Nat.add (scale (mul3 a b c ⟨7,11,5⟩) case7Inverse501) (
  Nat.add (scale (mul3 a b c ⟨9,11,5⟩) case7Inverse502) (
  Nat.add (scale (mul3 a b c ⟨11,11,5⟩) case7Inverse503) (
  Nat.add (scale (mul3 a b c ⟨13,11,5⟩) case7Inverse504) (
  Nat.add (scale (mul3 a b c ⟨15,11,5⟩) case7Inverse505) (
  Nat.add (scale (mul3 a b c ⟨1,13,5⟩) case7Inverse506) (
  Nat.add (scale (mul3 a b c ⟨3,13,5⟩) case7Inverse507) (
  Nat.add (scale (mul3 a b c ⟨5,13,5⟩) case7Inverse508) (
  Nat.add (scale (mul3 a b c ⟨7,13,5⟩) case7Inverse509) (
  Nat.add (scale (mul3 a b c ⟨9,13,5⟩) case7Inverse510) (
  Nat.add (scale (mul3 a b c ⟨11,13,5⟩) case7Inverse511) (
  Nat.add (scale (mul3 a b c ⟨1,15,5⟩) case7Inverse512) (
  Nat.add (scale (mul3 a b c ⟨3,15,5⟩) case7Inverse513) (
  Nat.add (scale (mul3 a b c ⟨5,15,5⟩) case7Inverse514) (
  Nat.add (scale (mul3 a b c ⟨7,15,5⟩) case7Inverse515) (
  Nat.add (scale (mul3 a b c ⟨1,1,6⟩) case7Inverse516) (
  Nat.add (scale (mul3 a b c ⟨3,1,6⟩) case7Inverse517) (
  Nat.add (scale (mul3 a b c ⟨5,1,6⟩) case7Inverse518) (
  Nat.add (scale (mul3 a b c ⟨7,1,6⟩) case7Inverse519) (
  Nat.add (scale (mul3 a b c ⟨9,1,6⟩) case7Inverse520) (
  Nat.add (scale (mul3 a b c ⟨11,1,6⟩) case7Inverse521) (
  Nat.add (scale (mul3 a b c ⟨13,1,6⟩) case7Inverse522) (
  Nat.add (scale (mul3 a b c ⟨15,1,6⟩) case7Inverse523) (
  Nat.add (scale (mul3 a b c ⟨17,1,6⟩) case7Inverse524) (
  Nat.add (scale (mul3 a b c ⟨19,1,6⟩) case7Inverse525) (
  Nat.add (scale (mul3 a b c ⟨21,1,6⟩) case7Inverse526) (
  Nat.add (scale (mul3 a b c ⟨23,1,6⟩) case7Inverse527) (
    case7Dot528 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot432 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨7,15,4⟩) case7Inverse432) (
  Nat.add (scale (mul3 a b c ⟨1,1,5⟩) case7Inverse433) (
  Nat.add (scale (mul3 a b c ⟨3,1,5⟩) case7Inverse434) (
  Nat.add (scale (mul3 a b c ⟨5,1,5⟩) case7Inverse435) (
  Nat.add (scale (mul3 a b c ⟨7,1,5⟩) case7Inverse436) (
  Nat.add (scale (mul3 a b c ⟨9,1,5⟩) case7Inverse437) (
  Nat.add (scale (mul3 a b c ⟨11,1,5⟩) case7Inverse438) (
  Nat.add (scale (mul3 a b c ⟨13,1,5⟩) case7Inverse439) (
  Nat.add (scale (mul3 a b c ⟨15,1,5⟩) case7Inverse440) (
  Nat.add (scale (mul3 a b c ⟨17,1,5⟩) case7Inverse441) (
  Nat.add (scale (mul3 a b c ⟨19,1,5⟩) case7Inverse442) (
  Nat.add (scale (mul3 a b c ⟨21,1,5⟩) case7Inverse443) (
  Nat.add (scale (mul3 a b c ⟨23,1,5⟩) case7Inverse444) (
  Nat.add (scale (mul3 a b c ⟨25,1,5⟩) case7Inverse445) (
  Nat.add (scale (mul3 a b c ⟨27,1,5⟩) case7Inverse446) (
  Nat.add (scale (mul3 a b c ⟨29,1,5⟩) case7Inverse447) (
  Nat.add (scale (mul3 a b c ⟨31,1,5⟩) case7Inverse448) (
  Nat.add (scale (mul3 a b c ⟨33,1,5⟩) case7Inverse449) (
  Nat.add (scale (mul3 a b c ⟨1,3,5⟩) case7Inverse450) (
  Nat.add (scale (mul3 a b c ⟨3,3,5⟩) case7Inverse451) (
  Nat.add (scale (mul3 a b c ⟨5,3,5⟩) case7Inverse452) (
  Nat.add (scale (mul3 a b c ⟨7,3,5⟩) case7Inverse453) (
  Nat.add (scale (mul3 a b c ⟨9,3,5⟩) case7Inverse454) (
  Nat.add (scale (mul3 a b c ⟨11,3,5⟩) case7Inverse455) (
  Nat.add (scale (mul3 a b c ⟨13,3,5⟩) case7Inverse456) (
  Nat.add (scale (mul3 a b c ⟨15,3,5⟩) case7Inverse457) (
  Nat.add (scale (mul3 a b c ⟨17,3,5⟩) case7Inverse458) (
  Nat.add (scale (mul3 a b c ⟨19,3,5⟩) case7Inverse459) (
  Nat.add (scale (mul3 a b c ⟨21,3,5⟩) case7Inverse460) (
  Nat.add (scale (mul3 a b c ⟨23,3,5⟩) case7Inverse461) (
  Nat.add (scale (mul3 a b c ⟨25,3,5⟩) case7Inverse462) (
  Nat.add (scale (mul3 a b c ⟨27,3,5⟩) case7Inverse463) (
  Nat.add (scale (mul3 a b c ⟨29,3,5⟩) case7Inverse464) (
  Nat.add (scale (mul3 a b c ⟨1,5,5⟩) case7Inverse465) (
  Nat.add (scale (mul3 a b c ⟨3,5,5⟩) case7Inverse466) (
  Nat.add (scale (mul3 a b c ⟨5,5,5⟩) case7Inverse467) (
  Nat.add (scale (mul3 a b c ⟨7,5,5⟩) case7Inverse468) (
  Nat.add (scale (mul3 a b c ⟨9,5,5⟩) case7Inverse469) (
  Nat.add (scale (mul3 a b c ⟨11,5,5⟩) case7Inverse470) (
  Nat.add (scale (mul3 a b c ⟨13,5,5⟩) case7Inverse471) (
  Nat.add (scale (mul3 a b c ⟨15,5,5⟩) case7Inverse472) (
  Nat.add (scale (mul3 a b c ⟨17,5,5⟩) case7Inverse473) (
  Nat.add (scale (mul3 a b c ⟨19,5,5⟩) case7Inverse474) (
  Nat.add (scale (mul3 a b c ⟨21,5,5⟩) case7Inverse475) (
  Nat.add (scale (mul3 a b c ⟨23,5,5⟩) case7Inverse476) (
  Nat.add (scale (mul3 a b c ⟨25,5,5⟩) case7Inverse477) (
  Nat.add (scale (mul3 a b c ⟨1,7,5⟩) case7Inverse478) (
  Nat.add (scale (mul3 a b c ⟨3,7,5⟩) case7Inverse479) (
    case7Dot480 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot384 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨7,5,4⟩) case7Inverse384) (
  Nat.add (scale (mul3 a b c ⟨9,5,4⟩) case7Inverse385) (
  Nat.add (scale (mul3 a b c ⟨11,5,4⟩) case7Inverse386) (
  Nat.add (scale (mul3 a b c ⟨13,5,4⟩) case7Inverse387) (
  Nat.add (scale (mul3 a b c ⟨15,5,4⟩) case7Inverse388) (
  Nat.add (scale (mul3 a b c ⟨17,5,4⟩) case7Inverse389) (
  Nat.add (scale (mul3 a b c ⟨19,5,4⟩) case7Inverse390) (
  Nat.add (scale (mul3 a b c ⟨21,5,4⟩) case7Inverse391) (
  Nat.add (scale (mul3 a b c ⟨23,5,4⟩) case7Inverse392) (
  Nat.add (scale (mul3 a b c ⟨25,5,4⟩) case7Inverse393) (
  Nat.add (scale (mul3 a b c ⟨1,7,4⟩) case7Inverse394) (
  Nat.add (scale (mul3 a b c ⟨3,7,4⟩) case7Inverse395) (
  Nat.add (scale (mul3 a b c ⟨5,7,4⟩) case7Inverse396) (
  Nat.add (scale (mul3 a b c ⟨7,7,4⟩) case7Inverse397) (
  Nat.add (scale (mul3 a b c ⟨9,7,4⟩) case7Inverse398) (
  Nat.add (scale (mul3 a b c ⟨11,7,4⟩) case7Inverse399) (
  Nat.add (scale (mul3 a b c ⟨13,7,4⟩) case7Inverse400) (
  Nat.add (scale (mul3 a b c ⟨15,7,4⟩) case7Inverse401) (
  Nat.add (scale (mul3 a b c ⟨17,7,4⟩) case7Inverse402) (
  Nat.add (scale (mul3 a b c ⟨19,7,4⟩) case7Inverse403) (
  Nat.add (scale (mul3 a b c ⟨21,7,4⟩) case7Inverse404) (
  Nat.add (scale (mul3 a b c ⟨1,9,4⟩) case7Inverse405) (
  Nat.add (scale (mul3 a b c ⟨3,9,4⟩) case7Inverse406) (
  Nat.add (scale (mul3 a b c ⟨5,9,4⟩) case7Inverse407) (
  Nat.add (scale (mul3 a b c ⟨7,9,4⟩) case7Inverse408) (
  Nat.add (scale (mul3 a b c ⟨9,9,4⟩) case7Inverse409) (
  Nat.add (scale (mul3 a b c ⟨11,9,4⟩) case7Inverse410) (
  Nat.add (scale (mul3 a b c ⟨13,9,4⟩) case7Inverse411) (
  Nat.add (scale (mul3 a b c ⟨15,9,4⟩) case7Inverse412) (
  Nat.add (scale (mul3 a b c ⟨17,9,4⟩) case7Inverse413) (
  Nat.add (scale (mul3 a b c ⟨19,9,4⟩) case7Inverse414) (
  Nat.add (scale (mul3 a b c ⟨1,11,4⟩) case7Inverse415) (
  Nat.add (scale (mul3 a b c ⟨3,11,4⟩) case7Inverse416) (
  Nat.add (scale (mul3 a b c ⟨5,11,4⟩) case7Inverse417) (
  Nat.add (scale (mul3 a b c ⟨7,11,4⟩) case7Inverse418) (
  Nat.add (scale (mul3 a b c ⟨9,11,4⟩) case7Inverse419) (
  Nat.add (scale (mul3 a b c ⟨11,11,4⟩) case7Inverse420) (
  Nat.add (scale (mul3 a b c ⟨13,11,4⟩) case7Inverse421) (
  Nat.add (scale (mul3 a b c ⟨15,11,4⟩) case7Inverse422) (
  Nat.add (scale (mul3 a b c ⟨1,13,4⟩) case7Inverse423) (
  Nat.add (scale (mul3 a b c ⟨3,13,4⟩) case7Inverse424) (
  Nat.add (scale (mul3 a b c ⟨5,13,4⟩) case7Inverse425) (
  Nat.add (scale (mul3 a b c ⟨7,13,4⟩) case7Inverse426) (
  Nat.add (scale (mul3 a b c ⟨9,13,4⟩) case7Inverse427) (
  Nat.add (scale (mul3 a b c ⟨11,13,4⟩) case7Inverse428) (
  Nat.add (scale (mul3 a b c ⟨1,15,4⟩) case7Inverse429) (
  Nat.add (scale (mul3 a b c ⟨3,15,4⟩) case7Inverse430) (
  Nat.add (scale (mul3 a b c ⟨5,15,4⟩) case7Inverse431) (
    case7Dot432 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot336 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨11,11,3⟩) case7Inverse336) (
  Nat.add (scale (mul3 a b c ⟨13,11,3⟩) case7Inverse337) (
  Nat.add (scale (mul3 a b c ⟨15,11,3⟩) case7Inverse338) (
  Nat.add (scale (mul3 a b c ⟨1,13,3⟩) case7Inverse339) (
  Nat.add (scale (mul3 a b c ⟨3,13,3⟩) case7Inverse340) (
  Nat.add (scale (mul3 a b c ⟨5,13,3⟩) case7Inverse341) (
  Nat.add (scale (mul3 a b c ⟨7,13,3⟩) case7Inverse342) (
  Nat.add (scale (mul3 a b c ⟨9,13,3⟩) case7Inverse343) (
  Nat.add (scale (mul3 a b c ⟨11,13,3⟩) case7Inverse344) (
  Nat.add (scale (mul3 a b c ⟨1,15,3⟩) case7Inverse345) (
  Nat.add (scale (mul3 a b c ⟨3,15,3⟩) case7Inverse346) (
  Nat.add (scale (mul3 a b c ⟨5,15,3⟩) case7Inverse347) (
  Nat.add (scale (mul3 a b c ⟨7,15,3⟩) case7Inverse348) (
  Nat.add (scale (mul3 a b c ⟨1,1,4⟩) case7Inverse349) (
  Nat.add (scale (mul3 a b c ⟨3,1,4⟩) case7Inverse350) (
  Nat.add (scale (mul3 a b c ⟨5,1,4⟩) case7Inverse351) (
  Nat.add (scale (mul3 a b c ⟨7,1,4⟩) case7Inverse352) (
  Nat.add (scale (mul3 a b c ⟨9,1,4⟩) case7Inverse353) (
  Nat.add (scale (mul3 a b c ⟨11,1,4⟩) case7Inverse354) (
  Nat.add (scale (mul3 a b c ⟨13,1,4⟩) case7Inverse355) (
  Nat.add (scale (mul3 a b c ⟨15,1,4⟩) case7Inverse356) (
  Nat.add (scale (mul3 a b c ⟨17,1,4⟩) case7Inverse357) (
  Nat.add (scale (mul3 a b c ⟨19,1,4⟩) case7Inverse358) (
  Nat.add (scale (mul3 a b c ⟨21,1,4⟩) case7Inverse359) (
  Nat.add (scale (mul3 a b c ⟨23,1,4⟩) case7Inverse360) (
  Nat.add (scale (mul3 a b c ⟨25,1,4⟩) case7Inverse361) (
  Nat.add (scale (mul3 a b c ⟨27,1,4⟩) case7Inverse362) (
  Nat.add (scale (mul3 a b c ⟨29,1,4⟩) case7Inverse363) (
  Nat.add (scale (mul3 a b c ⟨31,1,4⟩) case7Inverse364) (
  Nat.add (scale (mul3 a b c ⟨33,1,4⟩) case7Inverse365) (
  Nat.add (scale (mul3 a b c ⟨1,3,4⟩) case7Inverse366) (
  Nat.add (scale (mul3 a b c ⟨3,3,4⟩) case7Inverse367) (
  Nat.add (scale (mul3 a b c ⟨5,3,4⟩) case7Inverse368) (
  Nat.add (scale (mul3 a b c ⟨7,3,4⟩) case7Inverse369) (
  Nat.add (scale (mul3 a b c ⟨9,3,4⟩) case7Inverse370) (
  Nat.add (scale (mul3 a b c ⟨11,3,4⟩) case7Inverse371) (
  Nat.add (scale (mul3 a b c ⟨13,3,4⟩) case7Inverse372) (
  Nat.add (scale (mul3 a b c ⟨15,3,4⟩) case7Inverse373) (
  Nat.add (scale (mul3 a b c ⟨17,3,4⟩) case7Inverse374) (
  Nat.add (scale (mul3 a b c ⟨19,3,4⟩) case7Inverse375) (
  Nat.add (scale (mul3 a b c ⟨21,3,4⟩) case7Inverse376) (
  Nat.add (scale (mul3 a b c ⟨23,3,4⟩) case7Inverse377) (
  Nat.add (scale (mul3 a b c ⟨25,3,4⟩) case7Inverse378) (
  Nat.add (scale (mul3 a b c ⟨27,3,4⟩) case7Inverse379) (
  Nat.add (scale (mul3 a b c ⟨29,3,4⟩) case7Inverse380) (
  Nat.add (scale (mul3 a b c ⟨1,5,4⟩) case7Inverse381) (
  Nat.add (scale (mul3 a b c ⟨3,5,4⟩) case7Inverse382) (
  Nat.add (scale (mul3 a b c ⟨5,5,4⟩) case7Inverse383) (
    case7Dot384 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot288 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨15,3,3⟩) case7Inverse288) (
  Nat.add (scale (mul3 a b c ⟨17,3,3⟩) case7Inverse289) (
  Nat.add (scale (mul3 a b c ⟨19,3,3⟩) case7Inverse290) (
  Nat.add (scale (mul3 a b c ⟨21,3,3⟩) case7Inverse291) (
  Nat.add (scale (mul3 a b c ⟨23,3,3⟩) case7Inverse292) (
  Nat.add (scale (mul3 a b c ⟨25,3,3⟩) case7Inverse293) (
  Nat.add (scale (mul3 a b c ⟨27,3,3⟩) case7Inverse294) (
  Nat.add (scale (mul3 a b c ⟨29,3,3⟩) case7Inverse295) (
  Nat.add (scale (mul3 a b c ⟨1,5,3⟩) case7Inverse296) (
  Nat.add (scale (mul3 a b c ⟨3,5,3⟩) case7Inverse297) (
  Nat.add (scale (mul3 a b c ⟨5,5,3⟩) case7Inverse298) (
  Nat.add (scale (mul3 a b c ⟨7,5,3⟩) case7Inverse299) (
  Nat.add (scale (mul3 a b c ⟨9,5,3⟩) case7Inverse300) (
  Nat.add (scale (mul3 a b c ⟨11,5,3⟩) case7Inverse301) (
  Nat.add (scale (mul3 a b c ⟨13,5,3⟩) case7Inverse302) (
  Nat.add (scale (mul3 a b c ⟨15,5,3⟩) case7Inverse303) (
  Nat.add (scale (mul3 a b c ⟨17,5,3⟩) case7Inverse304) (
  Nat.add (scale (mul3 a b c ⟨19,5,3⟩) case7Inverse305) (
  Nat.add (scale (mul3 a b c ⟨21,5,3⟩) case7Inverse306) (
  Nat.add (scale (mul3 a b c ⟨23,5,3⟩) case7Inverse307) (
  Nat.add (scale (mul3 a b c ⟨25,5,3⟩) case7Inverse308) (
  Nat.add (scale (mul3 a b c ⟨1,7,3⟩) case7Inverse309) (
  Nat.add (scale (mul3 a b c ⟨3,7,3⟩) case7Inverse310) (
  Nat.add (scale (mul3 a b c ⟨5,7,3⟩) case7Inverse311) (
  Nat.add (scale (mul3 a b c ⟨7,7,3⟩) case7Inverse312) (
  Nat.add (scale (mul3 a b c ⟨9,7,3⟩) case7Inverse313) (
  Nat.add (scale (mul3 a b c ⟨11,7,3⟩) case7Inverse314) (
  Nat.add (scale (mul3 a b c ⟨13,7,3⟩) case7Inverse315) (
  Nat.add (scale (mul3 a b c ⟨15,7,3⟩) case7Inverse316) (
  Nat.add (scale (mul3 a b c ⟨17,7,3⟩) case7Inverse317) (
  Nat.add (scale (mul3 a b c ⟨19,7,3⟩) case7Inverse318) (
  Nat.add (scale (mul3 a b c ⟨21,7,3⟩) case7Inverse319) (
  Nat.add (scale (mul3 a b c ⟨23,7,3⟩) case7Inverse320) (
  Nat.add (scale (mul3 a b c ⟨1,9,3⟩) case7Inverse321) (
  Nat.add (scale (mul3 a b c ⟨3,9,3⟩) case7Inverse322) (
  Nat.add (scale (mul3 a b c ⟨5,9,3⟩) case7Inverse323) (
  Nat.add (scale (mul3 a b c ⟨7,9,3⟩) case7Inverse324) (
  Nat.add (scale (mul3 a b c ⟨9,9,3⟩) case7Inverse325) (
  Nat.add (scale (mul3 a b c ⟨11,9,3⟩) case7Inverse326) (
  Nat.add (scale (mul3 a b c ⟨13,9,3⟩) case7Inverse327) (
  Nat.add (scale (mul3 a b c ⟨15,9,3⟩) case7Inverse328) (
  Nat.add (scale (mul3 a b c ⟨17,9,3⟩) case7Inverse329) (
  Nat.add (scale (mul3 a b c ⟨19,9,3⟩) case7Inverse330) (
  Nat.add (scale (mul3 a b c ⟨1,11,3⟩) case7Inverse331) (
  Nat.add (scale (mul3 a b c ⟨3,11,3⟩) case7Inverse332) (
  Nat.add (scale (mul3 a b c ⟨5,11,3⟩) case7Inverse333) (
  Nat.add (scale (mul3 a b c ⟨7,11,3⟩) case7Inverse334) (
  Nat.add (scale (mul3 a b c ⟨9,11,3⟩) case7Inverse335) (
    case7Dot336 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot240 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨9,9,2⟩) case7Inverse240) (
  Nat.add (scale (mul3 a b c ⟨11,9,2⟩) case7Inverse241) (
  Nat.add (scale (mul3 a b c ⟨13,9,2⟩) case7Inverse242) (
  Nat.add (scale (mul3 a b c ⟨15,9,2⟩) case7Inverse243) (
  Nat.add (scale (mul3 a b c ⟨17,9,2⟩) case7Inverse244) (
  Nat.add (scale (mul3 a b c ⟨19,9,2⟩) case7Inverse245) (
  Nat.add (scale (mul3 a b c ⟨1,11,2⟩) case7Inverse246) (
  Nat.add (scale (mul3 a b c ⟨3,11,2⟩) case7Inverse247) (
  Nat.add (scale (mul3 a b c ⟨5,11,2⟩) case7Inverse248) (
  Nat.add (scale (mul3 a b c ⟨7,11,2⟩) case7Inverse249) (
  Nat.add (scale (mul3 a b c ⟨9,11,2⟩) case7Inverse250) (
  Nat.add (scale (mul3 a b c ⟨11,11,2⟩) case7Inverse251) (
  Nat.add (scale (mul3 a b c ⟨13,11,2⟩) case7Inverse252) (
  Nat.add (scale (mul3 a b c ⟨15,11,2⟩) case7Inverse253) (
  Nat.add (scale (mul3 a b c ⟨1,13,2⟩) case7Inverse254) (
  Nat.add (scale (mul3 a b c ⟨3,13,2⟩) case7Inverse255) (
  Nat.add (scale (mul3 a b c ⟨5,13,2⟩) case7Inverse256) (
  Nat.add (scale (mul3 a b c ⟨7,13,2⟩) case7Inverse257) (
  Nat.add (scale (mul3 a b c ⟨9,13,2⟩) case7Inverse258) (
  Nat.add (scale (mul3 a b c ⟨11,13,2⟩) case7Inverse259) (
  Nat.add (scale (mul3 a b c ⟨1,15,2⟩) case7Inverse260) (
  Nat.add (scale (mul3 a b c ⟨3,15,2⟩) case7Inverse261) (
  Nat.add (scale (mul3 a b c ⟨5,15,2⟩) case7Inverse262) (
  Nat.add (scale (mul3 a b c ⟨7,15,2⟩) case7Inverse263) (
  Nat.add (scale (mul3 a b c ⟨1,1,3⟩) case7Inverse264) (
  Nat.add (scale (mul3 a b c ⟨3,1,3⟩) case7Inverse265) (
  Nat.add (scale (mul3 a b c ⟨5,1,3⟩) case7Inverse266) (
  Nat.add (scale (mul3 a b c ⟨7,1,3⟩) case7Inverse267) (
  Nat.add (scale (mul3 a b c ⟨9,1,3⟩) case7Inverse268) (
  Nat.add (scale (mul3 a b c ⟨11,1,3⟩) case7Inverse269) (
  Nat.add (scale (mul3 a b c ⟨13,1,3⟩) case7Inverse270) (
  Nat.add (scale (mul3 a b c ⟨15,1,3⟩) case7Inverse271) (
  Nat.add (scale (mul3 a b c ⟨17,1,3⟩) case7Inverse272) (
  Nat.add (scale (mul3 a b c ⟨19,1,3⟩) case7Inverse273) (
  Nat.add (scale (mul3 a b c ⟨21,1,3⟩) case7Inverse274) (
  Nat.add (scale (mul3 a b c ⟨23,1,3⟩) case7Inverse275) (
  Nat.add (scale (mul3 a b c ⟨25,1,3⟩) case7Inverse276) (
  Nat.add (scale (mul3 a b c ⟨27,1,3⟩) case7Inverse277) (
  Nat.add (scale (mul3 a b c ⟨29,1,3⟩) case7Inverse278) (
  Nat.add (scale (mul3 a b c ⟨31,1,3⟩) case7Inverse279) (
  Nat.add (scale (mul3 a b c ⟨33,1,3⟩) case7Inverse280) (
  Nat.add (scale (mul3 a b c ⟨1,3,3⟩) case7Inverse281) (
  Nat.add (scale (mul3 a b c ⟨3,3,3⟩) case7Inverse282) (
  Nat.add (scale (mul3 a b c ⟨5,3,3⟩) case7Inverse283) (
  Nat.add (scale (mul3 a b c ⟨7,3,3⟩) case7Inverse284) (
  Nat.add (scale (mul3 a b c ⟨9,3,3⟩) case7Inverse285) (
  Nat.add (scale (mul3 a b c ⟨11,3,3⟩) case7Inverse286) (
  Nat.add (scale (mul3 a b c ⟨13,3,3⟩) case7Inverse287) (
    case7Dot288 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot192 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨29,1,2⟩) case7Inverse192) (
  Nat.add (scale (mul3 a b c ⟨31,1,2⟩) case7Inverse193) (
  Nat.add (scale (mul3 a b c ⟨33,1,2⟩) case7Inverse194) (
  Nat.add (scale (mul3 a b c ⟨1,3,2⟩) case7Inverse195) (
  Nat.add (scale (mul3 a b c ⟨3,3,2⟩) case7Inverse196) (
  Nat.add (scale (mul3 a b c ⟨5,3,2⟩) case7Inverse197) (
  Nat.add (scale (mul3 a b c ⟨7,3,2⟩) case7Inverse198) (
  Nat.add (scale (mul3 a b c ⟨9,3,2⟩) case7Inverse199) (
  Nat.add (scale (mul3 a b c ⟨11,3,2⟩) case7Inverse200) (
  Nat.add (scale (mul3 a b c ⟨13,3,2⟩) case7Inverse201) (
  Nat.add (scale (mul3 a b c ⟨15,3,2⟩) case7Inverse202) (
  Nat.add (scale (mul3 a b c ⟨17,3,2⟩) case7Inverse203) (
  Nat.add (scale (mul3 a b c ⟨19,3,2⟩) case7Inverse204) (
  Nat.add (scale (mul3 a b c ⟨21,3,2⟩) case7Inverse205) (
  Nat.add (scale (mul3 a b c ⟨23,3,2⟩) case7Inverse206) (
  Nat.add (scale (mul3 a b c ⟨25,3,2⟩) case7Inverse207) (
  Nat.add (scale (mul3 a b c ⟨27,3,2⟩) case7Inverse208) (
  Nat.add (scale (mul3 a b c ⟨29,3,2⟩) case7Inverse209) (
  Nat.add (scale (mul3 a b c ⟨1,5,2⟩) case7Inverse210) (
  Nat.add (scale (mul3 a b c ⟨3,5,2⟩) case7Inverse211) (
  Nat.add (scale (mul3 a b c ⟨5,5,2⟩) case7Inverse212) (
  Nat.add (scale (mul3 a b c ⟨7,5,2⟩) case7Inverse213) (
  Nat.add (scale (mul3 a b c ⟨9,5,2⟩) case7Inverse214) (
  Nat.add (scale (mul3 a b c ⟨11,5,2⟩) case7Inverse215) (
  Nat.add (scale (mul3 a b c ⟨13,5,2⟩) case7Inverse216) (
  Nat.add (scale (mul3 a b c ⟨15,5,2⟩) case7Inverse217) (
  Nat.add (scale (mul3 a b c ⟨17,5,2⟩) case7Inverse218) (
  Nat.add (scale (mul3 a b c ⟨19,5,2⟩) case7Inverse219) (
  Nat.add (scale (mul3 a b c ⟨21,5,2⟩) case7Inverse220) (
  Nat.add (scale (mul3 a b c ⟨23,5,2⟩) case7Inverse221) (
  Nat.add (scale (mul3 a b c ⟨25,5,2⟩) case7Inverse222) (
  Nat.add (scale (mul3 a b c ⟨27,5,2⟩) case7Inverse223) (
  Nat.add (scale (mul3 a b c ⟨1,7,2⟩) case7Inverse224) (
  Nat.add (scale (mul3 a b c ⟨3,7,2⟩) case7Inverse225) (
  Nat.add (scale (mul3 a b c ⟨5,7,2⟩) case7Inverse226) (
  Nat.add (scale (mul3 a b c ⟨7,7,2⟩) case7Inverse227) (
  Nat.add (scale (mul3 a b c ⟨9,7,2⟩) case7Inverse228) (
  Nat.add (scale (mul3 a b c ⟨11,7,2⟩) case7Inverse229) (
  Nat.add (scale (mul3 a b c ⟨13,7,2⟩) case7Inverse230) (
  Nat.add (scale (mul3 a b c ⟨15,7,2⟩) case7Inverse231) (
  Nat.add (scale (mul3 a b c ⟨17,7,2⟩) case7Inverse232) (
  Nat.add (scale (mul3 a b c ⟨19,7,2⟩) case7Inverse233) (
  Nat.add (scale (mul3 a b c ⟨21,7,2⟩) case7Inverse234) (
  Nat.add (scale (mul3 a b c ⟨23,7,2⟩) case7Inverse235) (
  Nat.add (scale (mul3 a b c ⟨1,9,2⟩) case7Inverse236) (
  Nat.add (scale (mul3 a b c ⟨3,9,2⟩) case7Inverse237) (
  Nat.add (scale (mul3 a b c ⟨5,9,2⟩) case7Inverse238) (
  Nat.add (scale (mul3 a b c ⟨7,9,2⟩) case7Inverse239) (
    case7Dot240 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot144 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨15,7,1⟩) case7Inverse144) (
  Nat.add (scale (mul3 a b c ⟨17,7,1⟩) case7Inverse145) (
  Nat.add (scale (mul3 a b c ⟨19,7,1⟩) case7Inverse146) (
  Nat.add (scale (mul3 a b c ⟨21,7,1⟩) case7Inverse147) (
  Nat.add (scale (mul3 a b c ⟨23,7,1⟩) case7Inverse148) (
  Nat.add (scale (mul3 a b c ⟨1,9,1⟩) case7Inverse149) (
  Nat.add (scale (mul3 a b c ⟨3,9,1⟩) case7Inverse150) (
  Nat.add (scale (mul3 a b c ⟨5,9,1⟩) case7Inverse151) (
  Nat.add (scale (mul3 a b c ⟨7,9,1⟩) case7Inverse152) (
  Nat.add (scale (mul3 a b c ⟨9,9,1⟩) case7Inverse153) (
  Nat.add (scale (mul3 a b c ⟨11,9,1⟩) case7Inverse154) (
  Nat.add (scale (mul3 a b c ⟨13,9,1⟩) case7Inverse155) (
  Nat.add (scale (mul3 a b c ⟨15,9,1⟩) case7Inverse156) (
  Nat.add (scale (mul3 a b c ⟨17,9,1⟩) case7Inverse157) (
  Nat.add (scale (mul3 a b c ⟨19,9,1⟩) case7Inverse158) (
  Nat.add (scale (mul3 a b c ⟨1,11,1⟩) case7Inverse159) (
  Nat.add (scale (mul3 a b c ⟨3,11,1⟩) case7Inverse160) (
  Nat.add (scale (mul3 a b c ⟨5,11,1⟩) case7Inverse161) (
  Nat.add (scale (mul3 a b c ⟨7,11,1⟩) case7Inverse162) (
  Nat.add (scale (mul3 a b c ⟨9,11,1⟩) case7Inverse163) (
  Nat.add (scale (mul3 a b c ⟨11,11,1⟩) case7Inverse164) (
  Nat.add (scale (mul3 a b c ⟨13,11,1⟩) case7Inverse165) (
  Nat.add (scale (mul3 a b c ⟨15,11,1⟩) case7Inverse166) (
  Nat.add (scale (mul3 a b c ⟨1,13,1⟩) case7Inverse167) (
  Nat.add (scale (mul3 a b c ⟨3,13,1⟩) case7Inverse168) (
  Nat.add (scale (mul3 a b c ⟨5,13,1⟩) case7Inverse169) (
  Nat.add (scale (mul3 a b c ⟨7,13,1⟩) case7Inverse170) (
  Nat.add (scale (mul3 a b c ⟨9,13,1⟩) case7Inverse171) (
  Nat.add (scale (mul3 a b c ⟨11,13,1⟩) case7Inverse172) (
  Nat.add (scale (mul3 a b c ⟨1,15,1⟩) case7Inverse173) (
  Nat.add (scale (mul3 a b c ⟨3,15,1⟩) case7Inverse174) (
  Nat.add (scale (mul3 a b c ⟨5,15,1⟩) case7Inverse175) (
  Nat.add (scale (mul3 a b c ⟨7,15,1⟩) case7Inverse176) (
  Nat.add (scale (mul3 a b c ⟨9,15,1⟩) case7Inverse177) (
  Nat.add (scale (mul3 a b c ⟨1,1,2⟩) case7Inverse178) (
  Nat.add (scale (mul3 a b c ⟨3,1,2⟩) case7Inverse179) (
  Nat.add (scale (mul3 a b c ⟨5,1,2⟩) case7Inverse180) (
  Nat.add (scale (mul3 a b c ⟨7,1,2⟩) case7Inverse181) (
  Nat.add (scale (mul3 a b c ⟨9,1,2⟩) case7Inverse182) (
  Nat.add (scale (mul3 a b c ⟨11,1,2⟩) case7Inverse183) (
  Nat.add (scale (mul3 a b c ⟨13,1,2⟩) case7Inverse184) (
  Nat.add (scale (mul3 a b c ⟨15,1,2⟩) case7Inverse185) (
  Nat.add (scale (mul3 a b c ⟨17,1,2⟩) case7Inverse186) (
  Nat.add (scale (mul3 a b c ⟨19,1,2⟩) case7Inverse187) (
  Nat.add (scale (mul3 a b c ⟨21,1,2⟩) case7Inverse188) (
  Nat.add (scale (mul3 a b c ⟨23,1,2⟩) case7Inverse189) (
  Nat.add (scale (mul3 a b c ⟨25,1,2⟩) case7Inverse190) (
  Nat.add (scale (mul3 a b c ⟨27,1,2⟩) case7Inverse191) (
    case7Dot192 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot96 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨13,1,1⟩) case7Inverse96) (
  Nat.add (scale (mul3 a b c ⟨15,1,1⟩) case7Inverse97) (
  Nat.add (scale (mul3 a b c ⟨17,1,1⟩) case7Inverse98) (
  Nat.add (scale (mul3 a b c ⟨19,1,1⟩) case7Inverse99) (
  Nat.add (scale (mul3 a b c ⟨21,1,1⟩) case7Inverse100) (
  Nat.add (scale (mul3 a b c ⟨23,1,1⟩) case7Inverse101) (
  Nat.add (scale (mul3 a b c ⟨25,1,1⟩) case7Inverse102) (
  Nat.add (scale (mul3 a b c ⟨27,1,1⟩) case7Inverse103) (
  Nat.add (scale (mul3 a b c ⟨29,1,1⟩) case7Inverse104) (
  Nat.add (scale (mul3 a b c ⟨31,1,1⟩) case7Inverse105) (
  Nat.add (scale (mul3 a b c ⟨33,1,1⟩) case7Inverse106) (
  Nat.add (scale (mul3 a b c ⟨1,3,1⟩) case7Inverse107) (
  Nat.add (scale (mul3 a b c ⟨3,3,1⟩) case7Inverse108) (
  Nat.add (scale (mul3 a b c ⟨5,3,1⟩) case7Inverse109) (
  Nat.add (scale (mul3 a b c ⟨7,3,1⟩) case7Inverse110) (
  Nat.add (scale (mul3 a b c ⟨9,3,1⟩) case7Inverse111) (
  Nat.add (scale (mul3 a b c ⟨11,3,1⟩) case7Inverse112) (
  Nat.add (scale (mul3 a b c ⟨13,3,1⟩) case7Inverse113) (
  Nat.add (scale (mul3 a b c ⟨15,3,1⟩) case7Inverse114) (
  Nat.add (scale (mul3 a b c ⟨17,3,1⟩) case7Inverse115) (
  Nat.add (scale (mul3 a b c ⟨19,3,1⟩) case7Inverse116) (
  Nat.add (scale (mul3 a b c ⟨21,3,1⟩) case7Inverse117) (
  Nat.add (scale (mul3 a b c ⟨23,3,1⟩) case7Inverse118) (
  Nat.add (scale (mul3 a b c ⟨25,3,1⟩) case7Inverse119) (
  Nat.add (scale (mul3 a b c ⟨27,3,1⟩) case7Inverse120) (
  Nat.add (scale (mul3 a b c ⟨29,3,1⟩) case7Inverse121) (
  Nat.add (scale (mul3 a b c ⟨31,3,1⟩) case7Inverse122) (
  Nat.add (scale (mul3 a b c ⟨1,5,1⟩) case7Inverse123) (
  Nat.add (scale (mul3 a b c ⟨3,5,1⟩) case7Inverse124) (
  Nat.add (scale (mul3 a b c ⟨5,5,1⟩) case7Inverse125) (
  Nat.add (scale (mul3 a b c ⟨7,5,1⟩) case7Inverse126) (
  Nat.add (scale (mul3 a b c ⟨9,5,1⟩) case7Inverse127) (
  Nat.add (scale (mul3 a b c ⟨11,5,1⟩) case7Inverse128) (
  Nat.add (scale (mul3 a b c ⟨13,5,1⟩) case7Inverse129) (
  Nat.add (scale (mul3 a b c ⟨15,5,1⟩) case7Inverse130) (
  Nat.add (scale (mul3 a b c ⟨17,5,1⟩) case7Inverse131) (
  Nat.add (scale (mul3 a b c ⟨19,5,1⟩) case7Inverse132) (
  Nat.add (scale (mul3 a b c ⟨21,5,1⟩) case7Inverse133) (
  Nat.add (scale (mul3 a b c ⟨23,5,1⟩) case7Inverse134) (
  Nat.add (scale (mul3 a b c ⟨25,5,1⟩) case7Inverse135) (
  Nat.add (scale (mul3 a b c ⟨27,5,1⟩) case7Inverse136) (
  Nat.add (scale (mul3 a b c ⟨1,7,1⟩) case7Inverse137) (
  Nat.add (scale (mul3 a b c ⟨3,7,1⟩) case7Inverse138) (
  Nat.add (scale (mul3 a b c ⟨5,7,1⟩) case7Inverse139) (
  Nat.add (scale (mul3 a b c ⟨7,7,1⟩) case7Inverse140) (
  Nat.add (scale (mul3 a b c ⟨9,7,1⟩) case7Inverse141) (
  Nat.add (scale (mul3 a b c ⟨11,7,1⟩) case7Inverse142) (
  Nat.add (scale (mul3 a b c ⟨13,7,1⟩) case7Inverse143) (
    case7Dot144 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot48 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨1,7,0⟩) case7Inverse48) (
  Nat.add (scale (mul3 a b c ⟨3,7,0⟩) case7Inverse49) (
  Nat.add (scale (mul3 a b c ⟨5,7,0⟩) case7Inverse50) (
  Nat.add (scale (mul3 a b c ⟨7,7,0⟩) case7Inverse51) (
  Nat.add (scale (mul3 a b c ⟨9,7,0⟩) case7Inverse52) (
  Nat.add (scale (mul3 a b c ⟨11,7,0⟩) case7Inverse53) (
  Nat.add (scale (mul3 a b c ⟨13,7,0⟩) case7Inverse54) (
  Nat.add (scale (mul3 a b c ⟨15,7,0⟩) case7Inverse55) (
  Nat.add (scale (mul3 a b c ⟨17,7,0⟩) case7Inverse56) (
  Nat.add (scale (mul3 a b c ⟨19,7,0⟩) case7Inverse57) (
  Nat.add (scale (mul3 a b c ⟨21,7,0⟩) case7Inverse58) (
  Nat.add (scale (mul3 a b c ⟨23,7,0⟩) case7Inverse59) (
  Nat.add (scale (mul3 a b c ⟨1,9,0⟩) case7Inverse60) (
  Nat.add (scale (mul3 a b c ⟨3,9,0⟩) case7Inverse61) (
  Nat.add (scale (mul3 a b c ⟨5,9,0⟩) case7Inverse62) (
  Nat.add (scale (mul3 a b c ⟨7,9,0⟩) case7Inverse63) (
  Nat.add (scale (mul3 a b c ⟨9,9,0⟩) case7Inverse64) (
  Nat.add (scale (mul3 a b c ⟨11,9,0⟩) case7Inverse65) (
  Nat.add (scale (mul3 a b c ⟨13,9,0⟩) case7Inverse66) (
  Nat.add (scale (mul3 a b c ⟨15,9,0⟩) case7Inverse67) (
  Nat.add (scale (mul3 a b c ⟨17,9,0⟩) case7Inverse68) (
  Nat.add (scale (mul3 a b c ⟨19,9,0⟩) case7Inverse69) (
  Nat.add (scale (mul3 a b c ⟨1,11,0⟩) case7Inverse70) (
  Nat.add (scale (mul3 a b c ⟨3,11,0⟩) case7Inverse71) (
  Nat.add (scale (mul3 a b c ⟨5,11,0⟩) case7Inverse72) (
  Nat.add (scale (mul3 a b c ⟨7,11,0⟩) case7Inverse73) (
  Nat.add (scale (mul3 a b c ⟨9,11,0⟩) case7Inverse74) (
  Nat.add (scale (mul3 a b c ⟨11,11,0⟩) case7Inverse75) (
  Nat.add (scale (mul3 a b c ⟨13,11,0⟩) case7Inverse76) (
  Nat.add (scale (mul3 a b c ⟨15,11,0⟩) case7Inverse77) (
  Nat.add (scale (mul3 a b c ⟨1,13,0⟩) case7Inverse78) (
  Nat.add (scale (mul3 a b c ⟨3,13,0⟩) case7Inverse79) (
  Nat.add (scale (mul3 a b c ⟨5,13,0⟩) case7Inverse80) (
  Nat.add (scale (mul3 a b c ⟨7,13,0⟩) case7Inverse81) (
  Nat.add (scale (mul3 a b c ⟨9,13,0⟩) case7Inverse82) (
  Nat.add (scale (mul3 a b c ⟨11,13,0⟩) case7Inverse83) (
  Nat.add (scale (mul3 a b c ⟨13,13,0⟩) case7Inverse84) (
  Nat.add (scale (mul3 a b c ⟨1,15,0⟩) case7Inverse85) (
  Nat.add (scale (mul3 a b c ⟨3,15,0⟩) case7Inverse86) (
  Nat.add (scale (mul3 a b c ⟨5,15,0⟩) case7Inverse87) (
  Nat.add (scale (mul3 a b c ⟨7,15,0⟩) case7Inverse88) (
  Nat.add (scale (mul3 a b c ⟨9,15,0⟩) case7Inverse89) (
  Nat.add (scale (mul3 a b c ⟨1,1,1⟩) case7Inverse90) (
  Nat.add (scale (mul3 a b c ⟨3,1,1⟩) case7Inverse91) (
  Nat.add (scale (mul3 a b c ⟨5,1,1⟩) case7Inverse92) (
  Nat.add (scale (mul3 a b c ⟨7,1,1⟩) case7Inverse93) (
  Nat.add (scale (mul3 a b c ⟨9,1,1⟩) case7Inverse94) (
  Nat.add (scale (mul3 a b c ⟨11,1,1⟩) case7Inverse95) (
    case7Dot96 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case7Dot0 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨1,1,0⟩) case7Inverse0) (
  Nat.add (scale (mul3 a b c ⟨3,1,0⟩) case7Inverse1) (
  Nat.add (scale (mul3 a b c ⟨5,1,0⟩) case7Inverse2) (
  Nat.add (scale (mul3 a b c ⟨7,1,0⟩) case7Inverse3) (
  Nat.add (scale (mul3 a b c ⟨9,1,0⟩) case7Inverse4) (
  Nat.add (scale (mul3 a b c ⟨11,1,0⟩) case7Inverse5) (
  Nat.add (scale (mul3 a b c ⟨13,1,0⟩) case7Inverse6) (
  Nat.add (scale (mul3 a b c ⟨15,1,0⟩) case7Inverse7) (
  Nat.add (scale (mul3 a b c ⟨17,1,0⟩) case7Inverse8) (
  Nat.add (scale (mul3 a b c ⟨19,1,0⟩) case7Inverse9) (
  Nat.add (scale (mul3 a b c ⟨21,1,0⟩) case7Inverse10) (
  Nat.add (scale (mul3 a b c ⟨23,1,0⟩) case7Inverse11) (
  Nat.add (scale (mul3 a b c ⟨25,1,0⟩) case7Inverse12) (
  Nat.add (scale (mul3 a b c ⟨27,1,0⟩) case7Inverse13) (
  Nat.add (scale (mul3 a b c ⟨29,1,0⟩) case7Inverse14) (
  Nat.add (scale (mul3 a b c ⟨31,1,0⟩) case7Inverse15) (
  Nat.add (scale (mul3 a b c ⟨33,1,0⟩) case7Inverse16) (
  Nat.add (scale (mul3 a b c ⟨35,1,0⟩) case7Inverse17) (
  Nat.add (scale (mul3 a b c ⟨1,3,0⟩) case7Inverse18) (
  Nat.add (scale (mul3 a b c ⟨3,3,0⟩) case7Inverse19) (
  Nat.add (scale (mul3 a b c ⟨5,3,0⟩) case7Inverse20) (
  Nat.add (scale (mul3 a b c ⟨7,3,0⟩) case7Inverse21) (
  Nat.add (scale (mul3 a b c ⟨9,3,0⟩) case7Inverse22) (
  Nat.add (scale (mul3 a b c ⟨11,3,0⟩) case7Inverse23) (
  Nat.add (scale (mul3 a b c ⟨13,3,0⟩) case7Inverse24) (
  Nat.add (scale (mul3 a b c ⟨15,3,0⟩) case7Inverse25) (
  Nat.add (scale (mul3 a b c ⟨17,3,0⟩) case7Inverse26) (
  Nat.add (scale (mul3 a b c ⟨19,3,0⟩) case7Inverse27) (
  Nat.add (scale (mul3 a b c ⟨21,3,0⟩) case7Inverse28) (
  Nat.add (scale (mul3 a b c ⟨23,3,0⟩) case7Inverse29) (
  Nat.add (scale (mul3 a b c ⟨25,3,0⟩) case7Inverse30) (
  Nat.add (scale (mul3 a b c ⟨27,3,0⟩) case7Inverse31) (
  Nat.add (scale (mul3 a b c ⟨29,3,0⟩) case7Inverse32) (
  Nat.add (scale (mul3 a b c ⟨31,3,0⟩) case7Inverse33) (
  Nat.add (scale (mul3 a b c ⟨1,5,0⟩) case7Inverse34) (
  Nat.add (scale (mul3 a b c ⟨3,5,0⟩) case7Inverse35) (
  Nat.add (scale (mul3 a b c ⟨5,5,0⟩) case7Inverse36) (
  Nat.add (scale (mul3 a b c ⟨7,5,0⟩) case7Inverse37) (
  Nat.add (scale (mul3 a b c ⟨9,5,0⟩) case7Inverse38) (
  Nat.add (scale (mul3 a b c ⟨11,5,0⟩) case7Inverse39) (
  Nat.add (scale (mul3 a b c ⟨13,5,0⟩) case7Inverse40) (
  Nat.add (scale (mul3 a b c ⟨15,5,0⟩) case7Inverse41) (
  Nat.add (scale (mul3 a b c ⟨17,5,0⟩) case7Inverse42) (
  Nat.add (scale (mul3 a b c ⟨19,5,0⟩) case7Inverse43) (
  Nat.add (scale (mul3 a b c ⟨21,5,0⟩) case7Inverse44) (
  Nat.add (scale (mul3 a b c ⟨23,5,0⟩) case7Inverse45) (
  Nat.add (scale (mul3 a b c ⟨25,5,0⟩) case7Inverse46) (
  Nat.add (scale (mul3 a b c ⟨27,5,0⟩) case7Inverse47) (
    case7Dot48 a b c))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem case7Dot_eq (a b c : ℕ) :
    dot a b c case7PivLow case7NPacked = case7Dot0 a b c := by rfl

theorem case7PivFits : case7PivLow.all fits = true := by decide +kernel

theorem case7InverseBounds : case7NPacked.all (bound 1601) = true := by decide +kernel

theorem case7Product {i : ℕ} {r : RowSpec53}
    (he : product 1601 i (case7Dot0 (table 64 (U r)) (table 32 (V 7 r)) (table 32 (S 21 r))) = true) :
    checkLimbsB 32 4294967296 1009 1601 i 0
      (spComb 0 (case7PivLow.map (entryMod53 1009 21 7 r)) case7NPacked) = true := by
  apply product_dot case7PivFits
  rwa [case7Dot_eq]


open Packed53

theorem case7BatchSplit {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

theorem case7ProductAt {start len : ℕ} {ys : List RowSpec53}
    (h : (case7Rows.drop start).take len = ys)
    (j : ℕ) (hj : j < len) (r : RowSpec53)
    (hr : ys.getD j ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩ = r)
    {a b e : ℕ}
    (hu : table 64 (U r) = a)
    (hv : table 32 (V 7 r) = b)
    (hs : table 32 (S 21 r) = e)
    (he : product 1601 (start + j) (case7Dot0 a b e) = true) :
    checkLimbsB 32 4294967296 1009 1601 (start + j) 0
      (spComb 0 (case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD (start + j) ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))) case7NPacked) = true := by
  apply case7Product
  rw [← h, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj, List.getElem?_drop,
      ← List.getD_eq_getElem?_getD] at hr
  rw [hr, hu, hv, hs]
  exact he

set_option maxRecDepth 5000 in
theorem case7Segment0 : (case7Rows.drop 0).take 160 = case7Rows_p0 := by rfl
set_option maxRecDepth 5000 in
theorem case7Segment1 : (case7Rows.drop 160).take 160 = case7Rows_p1 := by rfl
set_option maxRecDepth 5000 in
theorem case7Segment2 : (case7Rows.drop 320).take 160 = case7Rows_p2 := by rfl
set_option maxRecDepth 5000 in
theorem case7Segment3 : (case7Rows.drop 480).take 160 = case7Rows_p3 := by rfl
set_option maxRecDepth 5000 in
theorem case7Segment4 : (case7Rows.drop 640).take 160 = case7Rows_p4 := by rfl
set_option maxRecDepth 5000 in
theorem case7Segment5 : (case7Rows.drop 800).take 160 = case7Rows_p5 := by rfl
set_option maxRecDepth 5000 in
theorem case7Segment6 : (case7Rows.drop 960).take 160 = case7Rows_p6 := by rfl
set_option maxRecDepth 5000 in
theorem case7Segment7 : (case7Rows.drop 1120).take 160 = case7Rows_p7 := by rfl
set_option maxRecDepth 5000 in
theorem case7Segment8 : (case7Rows.drop 1280).take 160 = case7Rows_p8 := by rfl
set_option maxRecDepth 5000 in
theorem case7Segment9 : (case7Rows.drop 1440).take 160 = case7Rows_p9 := by rfl
set_option maxRecDepth 5000 in
theorem case7Segment10 : (case7Rows.drop 1600).take 1 = case7Rows_p10 := by rfl
theorem case7Factor0_0 : table 64 (U ⟨0, 1, 0, false, 0, 0, 0, 1, 0⟩) = 0x400 := by decide +kernel
theorem case7Factor1_0 : table 32 (V 7 ⟨0, 1, 0, false, 0, 0, 0, 1, 0⟩) = 0x401 := by decide +kernel
theorem case7Factor2_0 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 0⟩) = 0x1 := by decide +kernel
theorem case7Factor2_1 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 1⟩) = 0x400 := by decide +kernel
theorem case7Factor2_2 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 2⟩) = 0x100000 := by decide +kernel
theorem case7Factor2_3 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 3⟩) = 0x40000000 := by decide +kernel
theorem case7Factor2_4 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 4⟩) = 0x10000000000 := by decide +kernel
theorem case7Factor2_5 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 5⟩) = 0x4000000000000 := by decide +kernel
theorem case7Factor2_6 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 6⟩) = 0x1000000000000000 := by decide +kernel
theorem case7Factor2_7 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 7⟩) = 0x400000000000000000 := by decide +kernel
theorem case7Factor2_8 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 8⟩) = 0x100000000000000000000 := by decide +kernel
theorem case7Factor2_9 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 9⟩) = 0x40000000000000000000000 := by decide +kernel
theorem case7Factor2_10 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 10⟩) = 0x10000000000000000000000000 := by decide +kernel
theorem case7Factor2_11 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 11⟩) = 0x4000000000000000000000000000 := by decide +kernel
theorem case7Factor2_12 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 12⟩) = 0x1000000000000000000000000000000 := by decide +kernel
theorem case7Factor2_13 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 13⟩) = 0x400000000000000000000000000000000 := by decide +kernel
theorem case7Factor2_14 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 14⟩) = 0x100000000000000000000000000000000000 := by decide +kernel
theorem case7Factor2_15 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 15⟩) = 0x40000000000000000000000000000000000000 := by decide +kernel
theorem case7Factor2_16 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 16⟩) = 0x10000000000000000000000000000000000000000 := by decide +kernel
theorem case7Factor2_17 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 17⟩) = 0x4000000000000000000000000000000000000000000 := by decide +kernel
theorem case7Factor2_18 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 18⟩) = 0x1000000000000000000000000000000000000000000000 := by decide +kernel
theorem case7Factor2_19 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 19⟩) = 0x400000000000000000000000000000000000000000000000 := by decide +kernel
theorem case7Factor2_20 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 20⟩) = 0x100000000000000000000000000000000000000000000000000 := by decide +kernel
theorem case7Factor2_21 : table 32 (S 21 ⟨0, 1, 0, false, 0, 0, 0, 1, 21⟩) = 0x40000000000000000000000000000000000000000000000000000 := by decide +kernel
theorem case7Factor1_22 : table 32 (V 7 ⟨0, 1, 1, false, 1, 1, -16, 1, 0⟩) = 0x100401c07 := by decide +kernel
theorem case7Factor2_22 : table 32 (S 21 ⟨0, 1, 1, false, 1, 1, -16, 1, 0⟩) = 0xdaa40f36f762a5ed36ffe08465d96329dafe5d80f65fa95d9438cafe9d7fe6a3dc43c0ed500f8401 := by decide +kernel
theorem case7Factor2_23 : table 32 (S 21 ⟨0, 1, 1, false, 1, 1, -16, 1, 1⟩) = 0xaffaacdbae36b0d0116b9649c621391d58e76a7183d3a33ec2e510d69139f629cbf301c03d100400 := by decide +kernel
theorem case7Factor2_24 : table 32 (S 21 ⟨0, 1, 1, false, 1, 1, -16, 1, 2⟩) = 0x674de87819ef834fb895c4514bf0a1bc8e6c10b4545b88a5c3f3c52e238d501126660ff040100000 := by decide +kernel
theorem case7Factor2_25 : table 32 (S 21 ⟨0, 1, 1, false, 1, 1, -16, 1, 3⟩) = 0x4517790a15753d78e4e218b7e1d93ec425402dc42db83987699f693b16054bf3287bb10040000000 := by decide +kernel
theorem case7Factor2_26 : table 32 (S 21 ⟨0, 1, 1, false, 1, 1, -16, 1, 4⟩) = 0x9f12b924f9524a7e324c962892737dcb62ae42d81726a8df8689d03e3e5ee7f2de84010000000000 := by decide +kernel
theorem case7Factor2_27 : table 32 (S 21 ⟨0, 1, 1, false, 1, 1, -16, 1, 5⟩) = 0xa0de39f4e4af11ae6b5e5a851500e1485caa4ebad34af846cd5c32dde6a452f91004000000000000 := by decide +kernel
theorem case7Factor2_28 : table 32 (S 21 ⟨0, 1, 1, false, 1, 1, -16, 1, 6⟩) = 0xf589e1764041278e15b7cbf4546e731a7c84a38cebb820a2e0f6b2901469e0401000000000000000 := by decide +kernel
theorem case7Factor2_29 : table 32 (S 21 ⟨0, 1, 1, false, 1, 1, -16, 1, 7⟩) = 0xf733f1401fb12f0afde8931c9da12c2c6690afe89cc507d989f5f6821f7100400000000000000000 := by decide +kernel
theorem case7Factor2_30 : table 32 (S 21 ⟨0, 1, 1, false, 1, 2, -32, 1, 0⟩) = 0xdda9ac7dc0f8e38b8e40f7dbac98a41e518bb163931683c418bd25f718aff315cda0e18440ff4401 := by decide +kernel
theorem case7Factor2_31 : table 32 (S 21 ⟨0, 1, 1, false, 2, 1, -8, 1, 0⟩) = 0xc4d18f3a7b4ad55931afcf60fcc418fba77c919471abc6844a3cd5c7363d8bf2d8443c7c440fa401 := by decide +kernel
theorem case7Factor2_32 : table 32 (S 21 ⟨0, 1, 1, false, 2, 1, -8, 1, 1⟩) = 0x983c83f52c1f899ab6d5037357e3b5de95acb8c966b19f0b82c863e1c1b4a18934b3d3303e100400 := by decide +kernel
theorem case7Factor2_33 : table 32 (S 21 ⟨0, 1, 1, true, 1, 1, 8, 1, 0⟩) = 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001 := by decide +kernel
theorem case7Factor2_34 : table 32 (S 21 ⟨0, 1, 1, true, 1, 1, 8, 1, 1⟩) = 0x980293f6c51fb58ab51c034bc7e03cdea97cbb28668d8f086fc85b31c23da1b5e4b01e3001000400 := by decide +kernel
theorem case7Factor2_35 : table 32 (S 21 ⟨0, 1, 1, true, 1, 1, 8, 1, 2⟩) = 0x20f00adef37274182c9c241f39db3cbb507cb8fd98ea836702dbe300e236f9f8412d800600100000 := by decide +kernel
theorem case7Factor2_36 : table 32 (S 21 ⟨0, 1, 1, true, 1, 1, 8, 1, 3⟩) = 0xda780e33866cb4148c8f1fa48bbe6df8750be6385d554a19e9b120bac68614896a00200040000000 := by decide +kernel
theorem case7Factor2_37 : table 32 (S 21 ⟨0, 1, 1, true, 1, 1, 8, 1, 4⟩) = 0xdeaf4f780bcf97a226f452e57f7ba1fa786631e3428f35206a2c4d1ed4a4bffc00a0010000000000 := by decide +kernel
theorem case7Factor1_38 : table 32 (V 7 ⟨0, 1, 2, false, 1, 1, -16, 1, 0⟩) = 0x40100601805415 := by decide +kernel
theorem case7Factor2_49 : table 32 (S 21 ⟨0, 1, 2, true, 1, 1, 8, 1, 5⟩) = 0xd577fd9e643846bbc57a21140a87d1fb80dd0c2cb6539dc4df40b797c5a453c30004000000000000 := by decide +kernel
theorem case7Factor1_50 : table 32 (V 7 ⟨0, 1, 3, false, 1, 1, -16, 1, 0⟩) = 0x10040140500f03c08c23 := by decide +kernel
theorem case7Factor2_60 : table 32 (S 21 ⟨0, 1, 3, true, 1, 1, 8, 1, 6⟩) = 0x6913feb029f68ec8da108ab12e07e7dc9e7737a7459764ee04c55ec9db0f0e001000000000000000 := by decide +kernel
theorem case7Factor2_61 : table 32 (S 21 ⟨0, 1, 3, true, 2, 1, 4, 1, 0⟩) = 0x18018019fa9dd9a97d941970eaf0af4a04a82d7f5705744a3de10e1cb7c03c03c03d001001001001 := by decide +kernel
theorem case7Factor1_62 : table 32 (V 7 ⟨0, 1, 4, false, 1, 1, -16, 1, 0⟩) = 0x4010040100280a01405008c23 := by decide +kernel
theorem case7Factor2_71 : table 32 (S 21 ⟨0, 1, 4, true, 1, 1, 8, 1, 7⟩) = 0xad1a94eb959bb25271caf9691f4df6726f1874cb5c676a7b089d7844784000400000000000000000 := by decide +kernel
theorem case7Factor2_72 : table 32 (S 21 ⟨0, 1, 4, true, 1, 2, 16, 1, 0⟩) = 0x21e40092f799e5e292ff1bc469ed63d29af16980061fa66994c38af1297f15e3d387c00f10004001 := by decide +kernel
theorem case7Factor2_74 : table 32 (S 21 ⟨0, 1, 4, true, 2, 1, 4, 1, 1⟩) = 0xba0b489203f528702996d0509a236b6354d7260b4a32960ac67243a8e38f6905a43d000c00800400 := by decide +kernel
theorem case7Factor1_75 : table 32 (V 7 ⟨0, 1, 5, true, 1, 1, 8, 1, 0⟩) = 0x3c0fc030060180280a00f03c05415 := by decide +kernel
theorem case7Factor2_83 : table 32 (S 21 ⟨0, 1, 5, true, 1, 1, 8, 1, 8⟩) = 0xbf2a12ac9fce5fb2abcdfb9a68c67e647c50d6e2e869c3f1b7b775e1200100000000000000000000 := by decide +kernel
theorem case7Factor2_85 : table 32 (S 21 ⟨0, 1, 5, true, 1, 2, 16, 1, 1⟩) = 0xafc47cd843368e40128696755622b81d6637698083eb733d2fe52e4692b8f6155bf0f0c002000400 := by decide +kernel
theorem case7Factor2_86 : table 32 (S 21 ⟨0, 1, 5, true, 1, 2, 16, 1, 2⟩) = 0x950de74c190cc3400c95381143d4a13fce63b4b4a81b8721c3088521a78dac5129620f0c00100000 := by decide +kernel
theorem case7Factor2_89 : table 32 (S 21 ⟨0, 1, 5, true, 2, 1, 4, 1, 2⟩) = 0xc1094e365b2788207b938344198fafa044de495e81aac90ed44ff368e29f4ef2da00600300100000 := by decide +kernel
theorem case7Factor1_90 : table 32 (V 7 ⟨0, 1, 6, true, 1, 1, 8, 1, 0⟩) = 0xf03c0781ec030040100140500601801c07 := by decide +kernel
theorem case7Factor2_99 : table 32 (S 21 ⟨0, 1, 6, true, 1, 1, 8, 1, 9⟩) = 0x2f23a2c3758017be37e99d81acc30bc906a60452c258882a817b4500040000000000000000000000 := by decide +kernel
theorem case7Factor2_103 : table 32 (S 21 ⟨0, 1, 6, true, 1, 2, 16, 1, 3⟩) = 0x4527a909dc7501a8e70f188731dab3c419d02e2d2d86e984889f55eb15ec4bcbf878400040000000 := by decide +kernel
theorem case7Factor2_104 : table 32 (S 21 ⟨0, 1, 6, true, 1, 2, 16, 1, 4⟩) = 0x5d52b6a0f9aa0a71964c66689d577d3122a186d8e566a6eb867290318a5e14b2d140010000000000 := by decide +kernel
theorem case7Factor2_108 : table 32 (S 21 ⟨0, 1, 6, true, 2, 1, 4, 1, 3⟩) = 0x2e009c4322285048c8a428b0d88f8ece1b79f848626acc3d0bf9224fb348de10f280100040000000 := by decide +kernel
theorem case7Factor1_109 : table 32 (V 7 ⟨0, 1, 7, false, 0, 0, 0, 1, 0⟩) = 0x3c0f00f03c03c0f4010010040040100100400401 := by decide +kernel
theorem case7Factor0_131 : table 64 (U ⟨0, 3, 0, false, 1, 1, -16, 1, 0⟩) = 0x40000000 := by decide +kernel
theorem case7Factor2_140 : table 32 (S 21 ⟨0, 3, 0, false, 1, 2, -32, 1, 1⟩) = 0x74afbdd2693242b44a41132436859244d5bf794758d5b4e3e89bdf88dac9688bb1d0620b7b100400 := by decide +kernel
theorem case7Factor2_141 : table 32 (S 21 ⟨0, 3, 0, false, 1, 2, -32, 1, 2⟩) = 0x37c8f5cb1c13217a3b90192272e6dcc1b4640736140a66fac7bcb2caba972595c3d45ae440100000 := by decide +kernel
theorem case7Factor2_207 : table 32 (S 21 ⟨0, 3, 7, true, 1, 3, 24, 1, 0⟩) = 0x3cba71467a99d942e52e6c7d9fc02a3f9af0f1fbe21766d35b3daff12ba05dd8a97738b0e4006001 := by decide +kernel
theorem case7Factor0_209 : table 64 (U ⟨0, 5, 0, false, 1, 1, -16, 1, 0⟩) = 0x4000000000000 := by decide +kernel
theorem case7Factor0_254 : table 64 (U ⟨0, 7, 0, false, 1, 1, -16, 1, 0⟩) = 0x400000000000000000 := by decide +kernel
theorem case7Factor0_276 : table 64 (U ⟨0, 9, 0, false, 1, 1, -16, 1, 0⟩) = 0x40000000000000000000000 := by decide +kernel
theorem case7Factor0_284 : table 64 (U ⟨0, 11, 7, true, 1, 1, 8, 1, 0⟩) = 0x4000000000000000000000000000 := by decide +kernel
theorem case7Factor0_285 : table 64 (U ⟨1, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 := by decide +kernel
theorem case7Factor2_330 : table 32 (S 21 ⟨1, 0, 2, false, 1, 1, 24, 1, 1⟩) = 0xb759c38043ccb0679d2e727dbdc8231d44788d528d432113a65b6e4463d6b925b1532ab3c3000400 := by decide +kernel
theorem case7Factor2_331 : table 32 (S 21 ⟨1, 0, 2, false, 1, 1, 24, 1, 2⟩) = 0x5314d74d6159d15bb1b7bd26dda0a12ab77d5de45dddc044ac089875ffae954fc01dad1200100000 := by decide +kernel
theorem case7Factor2_332 : table 32 (S 21 ⟨1, 0, 2, false, 1, 1, 24, 1, 3⟩) = 0x67a7a0c69476efd49febb56a51db1de34550d3df5aaf066488be65cca2479300eb2c600040000000 := by decide +kernel
theorem case7Factor2_333 : table 32 (S 21 ⟨1, 0, 2, false, 1, 1, 24, 1, 4⟩) = 0x5d768bb52a5cd9474d3a1b689e25fda40ea6b1b7c8b9f6e909a30028aca7846381e0010000000000 := by decide +kernel
theorem case7Factor2_334 : table 32 (S 21 ⟨1, 0, 2, false, 1, 1, 24, 1, 5⟩) = 0xbf5ca1ca99c072e8c6d55abbbe7e5e1494a143b8bef42ac56266065e28f1f9490004000000000000 := by decide +kernel
theorem case7Factor2_335 : table 32 (S 21 ⟨1, 0, 2, false, 1, 1, 24, 1, 6⟩) = 0x323a04f829f19d289b7c897419fb2090f055d6110fa7bff30045f5d8be12a001000000000000000 := by decide +kernel
theorem case7Factor2_336 : table 32 (S 21 ⟨1, 0, 2, false, 2, 1, 12, 1, 0⟩) = 0x3c7b152dc0b1b8412efb792c9a20367f67776674b5689f4df634a0a8917e321619aa2cb3c9003001 := by decide +kernel
theorem case7Factor2_337 : table 32 (S 21 ⟨1, 0, 2, false, 2, 1, 12, 1, 1⟩) = 0x8b51dd2c5153ade46053fc821f45ade9ba929f5a3a4d761f6ae5b366e4f716a9beb5a6c01800400 := by decide +kernel
theorem case7Factor2_338 : table 32 (S 21 ⟨1, 0, 2, true, 1, 1, -12, 1, 0⟩) = 0xc03b1a99c04af84e9afb836c95a4367d2778627447289079f6c7e0a7357eca56161e2c48890f9401 := by decide +kernel
theorem case7Factor2_339 : table 32 (S 21 ⟨1, 0, 2, true, 1, 1, -12, 1, 1⟩) = 0x88a0dd12c15044e45ec3ff6f1f797dea37929fca39a4761fbae63e66da271548be8976c3d900400 := by decide +kernel
theorem case7Factor2_340 : table 32 (S 21 ⟨1, 0, 2, true, 1, 1, -12, 1, 2⟩) = 0x7388f4e8a7e5b021802182d6e1033cd38e5468bb1ed15c149220825da32322d0cdcb60f340100000 := by decide +kernel
theorem case7Factor2_341 : table 32 (S 21 ⟨1, 0, 2, true, 1, 1, -12, 1, 3⟩) = 0xc9471435f0db34044c94c5085bbe531a6ab60e905e0f4f2608760d861ec3486f36bfc10040000000 := by decide +kernel
theorem case7Factor2_342 : table 32 (S 21 ⟨1, 0, 2, true, 1, 1, -12, 1, 4⟩) = 0x1ddf88e44e8ed12e76b4022575760df38e4c09efe4f65aa597949d9d0a420f08eed4010000000000 := by decide +kernel
theorem case7Factor2_343 : table 32 (S 21 ⟨1, 0, 2, true, 1, 1, -12, 1, 5⟩) = 0xe2583d630810f066c5ba2107b2ef65416f2a8b8e936b83ec0d9f6936cc60fbba9004000000000000 := by decide +kernel
theorem case7Factor2_344 : table 32 (S 21 ⟨1, 0, 2, true, 1, 1, -12, 1, 6⟩) = 0x798f40ce897221328210f400d81f66b080438382b6f9ad950907ed5243ede7401000000000000000 := by decide +kernel
theorem case7Factor2_345 : table 32 (S 21 ⟨1, 0, 2, true, 2, 1, -6, 1, 0⟩) = 0x82c517aef75ebb280ef3b2c31282868d44a513bb025f7bd42afab4a312808d8f24a11fc6424fac01 := by decide +kernel
theorem case7Factor2_346 : table 32 (S 21 ⟨1, 0, 2, true, 2, 1, -6, 1, 1⟩) = 0x7b65ccd9ee4f511b24071d9ed704c96371316c90789fc88b9d2d7b7b2decab6ff6a8911b3e500400 := by decide +kernel
theorem case7Factor2_359 : table 32 (S 21 ⟨1, 0, 3, true, 1, 1, -12, 1, 7⟩) = 0x7e28beff2fdfd322701f52dde9436026e404cf263dad957396d4dee22f9100400000000000000000 := by decide +kernel
theorem case7Factor2_362 : table 32 (S 21 ⟨1, 0, 3, true, 2, 1, -6, 1, 2⟩) = 0x464de19192268bc941971e387957afe5b3335f3dc3f1b73c4daca24312d22890dd8cd8f7c0100000 := by decide +kernel
theorem case7Factor2_374 : table 32 (S 21 ⟨1, 0, 4, true, 1, 1, -12, 1, 8⟩) = 0xdcd3d8ba62451fb37fe11c66b3eb7c59fafef1ec79261b7f046adaae140100000000000000000000 := by decide +kernel
theorem case7Factor2_375 : table 32 (S 21 ⟨1, 0, 4, true, 1, 2, -24, 1, 0⟩) = 0xbffa7e827a62994ce12e903d90042abcdafed5fb1a5768f75bbeeffe9fa09e98a653384ba40f6401 := by decide +kernel
theorem case7Factor2_376 : table 32 (S 21 ⟨1, 0, 4, true, 1, 2, -24, 1, 1⟩) = 0xb7655383aecc8eb79ec372416dcbce1d7aa88e9f8d7bf1104b5b50d4601bb9196150c7b3fc100400 := by decide +kernel
theorem case7Factor2_380 : table 32 (S 21 ⟨1, 0, 4, true, 2, 1, -6, 1, 3⟩) = 0x453e8d6c5caada6af7c0d955688c4223919f988ced1dfa7ae6a613d251b0f12d55a3d90040000000 := by decide +kernel
theorem case7Factor2_391 : table 32 (S 21 ⟨1, 0, 5, true, 1, 1, -12, 1, 9⟩) = 0x30f53630ba801a4653ceab5f3b800d317879459c01b27face9d67790040000000000000000000000 := by decide +kernel
theorem case7Factor2_394 : table 32 (S 21 ⟨1, 0, 5, true, 1, 2, -24, 1, 2⟩) = 0xa954d87961a2915415b73f66d224a1d1f77269e49e9dcf80acf3d879cbae670fcfa9adea40100000 := by decide +kernel
theorem case7Factor2_395 : table 32 (S 21 ⟨1, 0, 5, true, 1, 2, -24, 1, 3⟩) = 0x679770c55d76cf449c06b554c1d8d4e379c0d0125a90166769be595ca1aa933e3b2f910040000000 := by decide +kernel
theorem case7Factor2_400 : table 32 (S 21 ⟨1, 0, 5, true, 2, 1, -6, 1, 4⟩) = 0xabf7da6ee951810eeca9715e6d4ec6909c794efd85d47e0bd71cd72f33978021cf4c010000000000 := by decide +kernel
theorem case7Factor0_445 : table 64 (U ⟨1, 1, 0, false, 0, 0, 0, 1, 0⟩) = 0xfafbe71ed0588ae9382a63f7d8763aabc289c667b1d31dd033d1e3e1c1d96f643b414323f3384c4aae8af7e4d153e1731f3682333ac4e84e0fe2c2698f69fc31682944b4780f700c0140200300400400 := by decide +kernel
theorem case7Factor2_474 : table 32 (S 21 ⟨1, 1, 1, false, 1, 1, 24, 1, 7⟩) = 0x36a926560e9237aafc0be9a64cd0f736f728e40968a0d12b7e7cc548b0c000400000000000000000 := by decide +kernel
theorem case7Factor2_475 : table 32 (S 21 ⟨1, 1, 1, false, 1, 2, 48, 1, 0⟩) = 0xea9e2f46a003acb1e1fb712568bd7150d182b97e0cbc8d74514f5968adc5907e82f44398d1e0c001 := by decide +kernel
theorem case7Factor2_549 : table 32 (S 21 ⟨1, 1, 6, true, 1, 2, -24, 1, 4⟩) = 0x9f3684112a9f9948793ae12891a1fd584ea915b733f9f8dd0959402718a778238de4010000000000 := by decide +kernel
theorem case7Factor0_576 : table 64 (U ⟨1, 2, 0, false, 1, 1, 24, 1, 0⟩) = 0xe53dcc0e12163c62f049d39e1f4ec502dea6d79898498a0d283a54e1bf3cae2336aa2cb1fbb350452fa007f28ea62392e4bad2a046885d62e3fb02247b19f50bdee55a58f30fa80f0140180180100000 := by decide +kernel
theorem case7Factor2_584 : table 32 (S 21 ⟨1, 2, 0, false, 1, 1, 24, 1, 8⟩) = 0xc42fa2341a39607a67103d8ed4382b52413e1b4497a7aae0f49b2b73600100000000000000000000 := by decide +kernel
theorem case7Factor2_586 : table 32 (S 21 ⟨1, 2, 0, false, 1, 2, 48, 1, 1⟩) = 0xcc0314f5882185d8def69f4beab99644c696e32062bbb0b3096b9f90a644ec87d53daad686000400 := by decide +kernel
theorem case7Factor2_587 : table 32 (S 21 ⟨1, 2, 0, false, 1, 2, 48, 1, 2⟩) = 0x3fecf9ff63bbd3462a4529de338edc7b7a5ba87d971347fa323fccd942f5ebbed0e2c32400100000 := by decide +kernel
theorem case7Factor2_588 : table 32 (S 21 ⟨1, 2, 0, false, 1, 2, 48, 1, 3⟩) = 0xafd504d66bbcad421547a93e013e54d81b85d36384d6a1440b13e743f5ee51c70d28c00040000000 := by decide +kernel
theorem case7Factor2_673 : table 32 (S 21 ⟨1, 2, 7, true, 1, 2, -24, 1, 5⟩) = 0xbf6271c958c04c38c51c5a836e7d9314aa714039becafac68f6638ce2b00f9761004000000000000 := by decide +kernel
theorem case7Factor2_674 : table 32 (S 21 ⟨1, 2, 7, true, 1, 3, -36, 1, 0⟩) = 0xe5dfb11bb762bae23bb55497f9ea579d1aff2782e82f70fef3f0286e9fbb7e82a29e80bfd1ff3401 := by decide +kernel
theorem case7Factor2_675 : table 32 (S 21 ⟨1, 2, 7, true, 1, 3, -36, 1, 1⟩) = 0x91852543ae3469981828b873f75dc41d52120ed247b72b79a50ad0d82c0c49bea2b429d77a900400 := by decide +kernel
theorem case7Factor0_679 : table 64 (U ⟨1, 3, 0, false, 1, 1, 24, 1, 0⟩) = 0x8e31f03aefd13b05ea91669d5bca0f40b7d3929706dba6503667e21364c74015f74dcc5eed1bdd59918234333013102876aae86c7a2d17edcbcbbe5e0e73e3fa81d9ce152f0f8c0a00a0080040000000 := by decide +kernel
theorem case7Factor0_757 : table 64 (U ⟨1, 4, 0, false, 1, 1, 24, 1, 0⟩) = 0x380d9979b0c9db4076b7a1c592b14786f404b944a366219e110e6fd44a1e23f8936d807ef869026c04fe9d9e14393e2b6e11ca431b12cfdf7590d4e493b79cda53d9d43fb46f4603c028010000000000 := by decide +kernel
theorem case7Factor0_817 : table 64 (U ⟨1, 5, 0, false, 1, 1, 24, 1, 0⟩) = 0xe5b579d65be2ee4d724bf4dbda049dccbea5780dac620b546283779cb087fb43269012412b00e2d7588b5a6042e83d09cc319d522c8221d0fe6f476fa2779869dc4cfe9fbdc01500c004000000000000 := by decide +kernel
theorem case7Factor0_862 : table 64 (U ⟨1, 6, 0, false, 1, 1, 24, 1, 0⟩) = 0x6470e917e689b9206ed9dd2d488abb6f4e2ecdd3e08b1b7f372567f68a86516821be27a2bde74f6fbfd254fe77592bb091f26de43629adc9b91f4431b1797ade66a494da807003801000000000000000 := by decide +kernel
theorem case7Factor0_894 : table 64 (U ⟨1, 7, 0, false, 1, 1, 24, 1, 0⟩) = 0xf6065c0586e8600bac0910cb0ce2370f5a63c988bd31a85968989ea092c0ad81a739cce4bcb3f0bfb44d67119f859a630560737b6459ad4f0ce1dc23a817dd50773afc02401000400000000000000000 := by decide +kernel
theorem case7Factor0_916 : table 64 (U ⟨1, 8, 0, false, 1, 1, 24, 1, 0⟩) = 0x6849e31d99bb66fecdd53260557f85693f05fdf4dc62401d48d90bd915bb5eea99984d1583ee4b62906ae1d75c28d7716d7673504fa3163b608b054f541e2ce3594dcb40480100000000000000000000 := by decide +kernel
theorem case7Factor0_930 : table 64 (U ⟨1, 9, 0, false, 1, 1, 24, 1, 0⟩) = 0x185daa0a6dec4a19a242ad4585d6e9a6d4e783e70ed049de90e1d65e04e3e947ebf5582061acd5e272586a058b1d17723b7d363db7cb5f4e591d650574df1556ef370140040000000000000000000000 := by decide +kernel
theorem case7Factor0_938 : table 64 (U ⟨1, 10, 0, false, 1, 1, 24, 1, 0⟩) = 0x2855cd7a71d4558da68c790c66874d1657ef01e5355e1e988b9cc879d2c1dff790fb64da8a82cb5932392a047b7f23bb3f9a586b418672a5482237b53c77143908058010000000000000000000000000 := by decide +kernel
theorem case7Factor0_942 : table 64 (U ⟨1, 11, 7, true, 1, 1, -12, 1, 0⟩) = 0x55bee120e430ba685dbef798c7b9491e36ef22eac0c911b9ea6d28f8199bbffb46ed24b39138a759d05d06828b901fbe1def11cc28a5d46608bfc216a2f7e4e018004000000000000000000000000000 := by decide +kernel
theorem case7Factor0_943 : table 64 (U ⟨2, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x8708747a4024024026f76ea6765a5ea40a40a6ff6f06f4604682a7b66d635574ab2daf5a05a83d8018018019fa9dd9a97d941970eaf0af4a04a82d7f5705744a3de10e1cb7c03c03c03d001001001001 := by decide +kernel
theorem case7Factor2_987 : table 32 (S 21 ⟨2, 0, 2, false, 1, 1, -96, 1, 0⟩) = 0xf60f282fb7640a4b27a0a5d93af11f7ae67e31c5360fa97f38910245ebaeca9b10183f27487e4401 := by decide +kernel
theorem case7Factor2_988 : table 32 (S 21 ⟨2, 0, 2, false, 1, 1, -96, 1, 1⟩) = 0x6de2b5406562178fab092f109f5ae3928c89f9adb4daa9bb8a632f1659aa010244ee746573100400 := by decide +kernel
theorem case7Factor2_989 : table 32 (S 21 ⟨2, 0, 2, false, 1, 1, -96, 1, 2⟩) = 0x6becf01bb07f961fcee836c83032fdeeb91cee32a13ed31669880ce30101fbb18c72ab440100000 := by decide +kernel
theorem case7Factor2_990 : table 32 (S 21 ⟨2, 0, 2, false, 1, 1, -96, 1, 3⟩) = 0x9b607e5fc22f9ac9f8a4bb98fa537f0aab27a380914ef339a60b1500c1502ec71556710040000000 := by decide +kernel
theorem case7Factor2_991 : table 32 (S 21 ⟨2, 0, 2, false, 1, 1, -96, 1, 4⟩) = 0xb9d4e68141d9c6f041d00625be4cd2bccb2c3532a12d1d8c84e7078bd17670807844010000000000 := by decide +kernel
theorem case7Factor2_992 : table 32 (S 21 ⟨2, 0, 2, false, 1, 1, -96, 1, 5⟩) = 0xd71dea2db6fad1d4b93d8abe7dcbea11d866cf522440688725421f7daed0cc5b1004000000000000 := by decide +kernel
theorem case7Factor2_993 : table 32 (S 21 ⟨2, 0, 2, false, 1, 1, -96, 1, 6⟩) = 0xc50e418fd5c2a7c780c64a8cf7823d389280dad303e578de10bc87111ef154401000000000000000 := by decide +kernel
theorem case7Factor2_994 : table 32 (S 21 ⟨2, 0, 2, false, 2, 1, -48, 1, 0⟩) = 0x11de2082a0f8ecbde5fb8b65670971ab918d0d7eeffc825051ad196719c56c3e8cd0436391ef0401 := by decide +kernel
theorem case7Factor2_995 : table 32 (S 21 ⟨2, 0, 2, false, 2, 1, -48, 1, 1⟩) = 0xcc3c04f66921b948dcfb9f733aba5b44f886e0d1628360b0e86b9f80a5adecb7453e47d6b9100400 := by decide +kernel
theorem case7Factor2_1000 : table 32 (S 21 ⟨2, 0, 2, true, 1, 1, 48, 1, 4⟩) = 0x92b24b00e9d4d6845814a4fab1991c12299e386ad5714480edb388097e8e310fe3c0010000000000 := by decide +kernel
theorem case7Factor2_1001 : table 32 (S 21 ⟨2, 0, 2, true, 1, 1, 48, 1, 5⟩) = 0xbacbcba946e9c2119152abcf7f7d207f4f9bf134568c9ccb94ddccd5cb97f0520004000000000000 := by decide +kernel
theorem case7Factor2_1002 : table 32 (S 21 ⟨2, 0, 2, true, 1, 1, 48, 1, 6⟩) = 0x9eebfe1fe8a34610feda1abaffc00f47112320fafbce34befd883b9dabb154001000000000000000 := by decide +kernel
theorem case7Factor2_1017 : table 32 (S 21 ⟨2, 0, 3, true, 1, 1, 48, 1, 7⟩) = 0xc9f4b3ee52398ea6f7aca208d0b57b05ce273e3c0da5eaf164e66a03398000400000000000000000 := by decide +kernel
theorem case7Factor2_1032 : table 32 (S 21 ⟨2, 0, 4, true, 1, 1, 48, 1, 8⟩) = 0x9aab1df325084b967fa706d781c232c551db1c6cdd0d812b6de72fa6c00100000000000000000000 := by decide +kernel
theorem case7Factor2_1033 : table 32 (S 21 ⟨2, 0, 4, true, 1, 2, 96, 1, 0⟩) = 0x64f279bb7984a44a3a0569934d51f81a67195c5c64fa64b386b4249dfae31db1fac3fd508718001 := by decide +kernel
theorem case7Factor2_1034 : table 32 (S 21 ⟨2, 0, 4, true, 1, 2, 96, 1, 1⟩) = 0x6ddc65438c62279fa8e82f2e8f590e92b299fa44b4e479b8676310065a47013cd4ed7d654c000400 := by decide +kernel
theorem case7Factor2_1049 : table 32 (S 21 ⟨2, 0, 5, true, 1, 1, 48, 1, 9⟩) = 0x20e6bac1b78ad2e58c48101f2f3d98ea99d330025a003788df94de00040000000000000000000000 := by decide +kernel
theorem case7Factor2_1052 : table 32 (S 21 ⟨2, 0, 5, true, 1, 2, 96, 1, 2⟩) = 0xf5fec0c5bbf4b96dc8ee792c8cc72f1dab9dfae3d253e2956663c0c19410dcfb17032a4800100000 := by decide +kernel
theorem case7Factor2_1053 : table 32 (S 21 ⟨2, 0, 5, true, 1, 2, 96, 1, 3⟩) = 0x9b5eae5c2f2fa459fb4dbba62a50720a93f7a0719170233a4b0b2a10c2a12ef80555800040000000 := by decide +kernel
theorem case7Factor0_1103 : table 64 (U ⟨2, 1, 0, false, 0, 0, 0, 1, 0⟩) = 0x6c643cfa381aa0add618842dfd1f2f490203e87b2b3041ef020f86d6b60b89ba8cb3541eefd8d02dba0b489203f528702996d0509a236b6354d7260b4a32960ac67243a8e38f6905a43d000c00800400 := by decide +kernel
theorem case7Factor2_1132 : table 32 (S 21 ⟨2, 1, 1, false, 1, 1, -96, 1, 7⟩) = 0x48488df45548f968cd2d863a4b1ba65cd1bdeef3b0c7d652cc98aa6ce0f100400000000000000000 := by decide +kernel
theorem case7Factor2_1133 : table 32 (S 21 ⟨2, 1, 1, false, 1, 2, -192, 1, 0⟩) = 0xbe9d5303f03de1ccc401be9d5303f03de1ccc401be9d5303f03de1ccc401be9d5303f03de1ccc401 := by decide +kernel
theorem case7Factor2_1207 : table 32 (S 21 ⟨2, 1, 6, true, 1, 2, 96, 1, 4⟩) = 0x4294e945412286ff85d0f665b178d23f8b2391325b6d123884154783f5768bc07780010000000000 := by decide +kernel
theorem case7Factor0_1234 : table 64 (U ⟨2, 2, 0, false, 1, 1, -96, 1, 0⟩) = 0x915f92ac99421b823692865c7e4611cc0c47ac5cf772b2b163cfba91ff8e169259ccc4c1dfb3bb25c1094e365b2788207b938344198fafa044de495e81aac90ed44ff368e29f4ef2da00600300100000 := by decide +kernel
theorem case7Factor2_1242 : table 32 (S 21 ⟨2, 2, 0, false, 1, 1, -96, 1, 8⟩) = 0x83e3e2da02cf0404da57275b7ab9a7888ef36595d86c3a4f93aa0152440100000000000000000000 := by decide +kernel
theorem case7Factor2_1244 : table 32 (S 21 ⟨2, 2, 0, false, 1, 2, -192, 1, 1⟩) = 0x676cbf535e718350647eae4bcf73882aa4404454f569ef93b2dfc620242a4008ffb3dc98e7100400 := by decide +kernel
theorem case7Factor2_1245 : table 32 (S 21 ⟨2, 2, 0, false, 1, 2, -192, 1, 2⟩) = 0x7a23e61d2e34d458d9242430a66eb374499b2b11f779617d4586c2d2f40ffb7e2710d56c40100000 := by decide +kernel
theorem case7Factor2_1246 : table 32 (S 21 ⟨2, 2, 0, false, 1, 2, -192, 1, 3⟩) = 0x89b738d670e2e1513c8f3dfe4c8449f24f8132368a86b0fc8a296760b696f3b8858cf10040000000 := by decide +kernel
theorem case7Factor2_1331 : table 32 (S 21 ⟨2, 2, 7, true, 1, 2, 96, 1, 5⟩) = 0xd7213a2e3bfaed44bab48a80adc80711e6b6cc9f247eb884cc421fadad21cc640004000000000000 := by decide +kernel
theorem case7Factor2_1332 : table 32 (S 21 ⟨2, 2, 7, true, 1, 3, 144, 1, 0⟩) = 0x8e03c9379a9870e913d92a34a28382c2667b936aec5c0e12fbb24369de74a25f68297e5862c24001 := by decide +kernel
theorem case7Factor2_1333 : table 32 (S 21 ⟨2, 2, 7, true, 1, 3, 144, 1, 1⟩) = 0xd4e057e38ce9bba667ed30dedae195928cbb73e2a69ecd19e49490097c9379c69e1593a4d2000400 := by decide +kernel
theorem case7Factor0_1337 : table 64 (U ⟨2, 3, 0, false, 1, 1, -96, 1, 0⟩) = 0x80dfb150eb3d6c462baf97922964124c710cfab1e991b462e2f6b01a64bfc3b6f0fcdbd9957c3df32e009c4322285048c8a428b0d88f8ece1b79f848626acc3d0bf9224fb348de10f280100040000000 := by decide +kernel
theorem case7Factor0_1415 : table 64 (U ⟨2, 4, 0, false, 1, 1, -96, 1, 0⟩) = 0xa7925ca6885869c8f59c72222b9faae4d1d1d06d0b8c1b7ef46fda8302f53d85e412ffb6c61535cf50b4342476baa72043ccb0de63b454ce3554ca3388cda1bfca7c9ecdc6ff378f0050010000000000 := by decide +kernel
theorem case7Factor0_1475 : table 64 (U ⟨2, 5, 0, false, 1, 1, -96, 1, 0⟩) = 0x73e236dcc83598772d08f0564a51b3de49741426fbec4bb9f7039928b7bfe9fc76b5a4a9e8ad13522124513eebbd51dce3cccdf4925d0d9aaba18888a386d7e184776f1f462d54018004000000000000 := by decide +kernel
theorem case7Factor0_1520 : table 64 (U ⟨2, 6, 0, false, 1, 1, -96, 1, 0⟩) = 0x308a4ac07af69917aa31e377f4dfd2c2c9df5fe17d6c13c5b7d7f6852f54b82bb8f0261716d9fec023d8b13f4ac2b70039095b77a6d42ad85260c6dfc24a72a3badb11b52dc007001000000000000000 := by decide +kernel
theorem case7Factor0_1552 : table 64 (U ⟨2, 7, 0, false, 1, 1, -96, 1, 0⟩) = 0x74d48e5fbc7c418610d1d08ed79b7645e17e07d91e75fa532cba3d1a69ca6cfaf56549cc16d6d3ae713032b45513c3480b339abad1f815c787ec22ff7d9500ab0db76699002000400000000000000000 := by decide +kernel
theorem case7Factor0_1574 : table 64 (U ⟨2, 8, 0, false, 1, 1, -96, 1, 0⟩) = 0x8d730b6cc42c71b58b193caf61112cbe935d7ad6e330006c38d17ce1349d6cf72dee85b2b4c19b1f54f852db0daa09d28f4d4d753eabda0bee1bafec9da4221a5375ad00900100000000000000000000 := by decide +kernel
theorem case7Factor0_1588 : table 64 (U ⟨2, 9, 0, false, 1, 1, -96, 1, 0⟩) = 0xa6cd7dc0ab7dfa8a2ad15d198156bfb9b613f4864dc8a460380e4177ae4cc6edff2b4607c313bf659f7afece2275e471a7385f5839ae99a4de56dc6f9cf0166fc3dc0280040000000000000000000000 := by decide +kernel
theorem case7Factor0_1596 : table 64 (U ⟨2, 10, 0, false, 1, 1, -96, 1, 0⟩) = 0xd499b21fe8dc6e7c310b389cb958e2dc1003f51a3d5173f031fbcf62fc9956293a9ecda919988da831f37f486ca69110a935f7c97df135687e0dfcc4a27d32382f0b0010000000000000000000000000 := by decide +kernel
theorem case7Factor0_1600 : table 64 (U ⟨2, 11, 7, true, 1, 1, 48, 1, 0⟩) = 0xf498a4f64aaafe28b945455cbb487ccd08df55ab89940047e97df35a5b7421f6e4ba8dbbe4e41cd4be2e53070a070bfc6b6e3830737de38267fec7b0518593bc30004000000000000000000000000000 := by decide +kernel

end
end Conjectures.Erdos.P931
