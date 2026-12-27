module
public import Erdos931.FiveThree.Case3.FiveThreeCase3N0
public import Erdos931.FiveThree.Case3.FiveThreeCase3N1
public import Erdos931.FiveThree.Case3.FiveThreeCase3N2
public import Erdos931.FiveThree.Case3.FiveThreeCase3N3
public import Erdos931.FiveThree.Case3.FiveThreeCase3N4

@[expose] public section
namespace Conjectures.Erdos.P931
noncomputable section
def case3NTree_0_2 : List ℕ := case3NShard_0 ++ case3NShard_1
theorem case3NTree_0_2_len : case3NTree_0_2.length = 660 := by simp only [case3NTree_0_2, List.length_append, case3NShard_0_length, case3NShard_1_length]
def case3NTree_3_5 : List ℕ := case3NShard_3 ++ case3NShard_4
theorem case3NTree_3_5_len : case3NTree_3_5.length = 659 := by simp only [case3NTree_3_5, List.length_append, case3NShard_3_length, case3NShard_4_length]
def case3NTree_2_5 : List ℕ := case3NShard_2 ++ case3NTree_3_5
theorem case3NTree_2_5_len : case3NTree_2_5.length = 989 := by simp only [case3NTree_2_5, List.length_append, case3NShard_2_length, case3NTree_3_5_len]
def case3NTree_0_5 : List ℕ := case3NTree_0_2 ++ case3NTree_2_5
theorem case3NTree_0_5_len : case3NTree_0_5.length = 1649 := by simp only [case3NTree_0_5, List.length_append, case3NTree_0_2_len, case3NTree_2_5_len]
abbrev case3NPacked : List ℕ := case3NTree_0_5
theorem case3NPacked_length : case3NPacked.length = 1649 := case3NTree_0_5_len
def case3N : List (List ℕ) := case3NPacked.map (fun x => (List.range 1649).map (getLimb 32 x))
theorem case3N_length : case3N.length = 1649 := by simp [case3N, case3NPacked_length]

open Packed53

/- Specialize dot to this case once. The equality below checks all coordinates,
inverse rows, and their order by definitional equality. -/
noncomputable def case3Dot1632 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨15,3,21⟩) case3Inverse1632) (
  Nat.add (scale (mul3 a b c ⟨1,5,21⟩) case3Inverse1633) (
  Nat.add (scale (mul3 a b c ⟨3,5,21⟩) case3Inverse1634) (
  Nat.add (scale (mul3 a b c ⟨5,5,21⟩) case3Inverse1635) (
  Nat.add (scale (mul3 a b c ⟨7,5,21⟩) case3Inverse1636) (
  Nat.add (scale (mul3 a b c ⟨9,5,21⟩) case3Inverse1637) (
  Nat.add (scale (mul3 a b c ⟨11,5,21⟩) case3Inverse1638) (
  Nat.add (scale (mul3 a b c ⟨13,5,21⟩) case3Inverse1639) (
  Nat.add (scale (mul3 a b c ⟨1,7,21⟩) case3Inverse1640) (
  Nat.add (scale (mul3 a b c ⟨3,7,21⟩) case3Inverse1641) (
  Nat.add (scale (mul3 a b c ⟨5,7,21⟩) case3Inverse1642) (
  Nat.add (scale (mul3 a b c ⟨7,7,21⟩) case3Inverse1643) (
  Nat.add (scale (mul3 a b c ⟨9,7,21⟩) case3Inverse1644) (
  Nat.add (scale (mul3 a b c ⟨1,9,21⟩) case3Inverse1645) (
  Nat.add (scale (mul3 a b c ⟨3,9,21⟩) case3Inverse1646) (
  Nat.add (scale (mul3 a b c ⟨5,9,21⟩) case3Inverse1647) (
  Nat.add (scale (mul3 a b c ⟨7,9,21⟩) case3Inverse1648) (
    0)))))))))))))))))

noncomputable def case3Dot1584 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨19,1,20⟩) case3Inverse1584) (
  Nat.add (scale (mul3 a b c ⟨1,3,20⟩) case3Inverse1585) (
  Nat.add (scale (mul3 a b c ⟨3,3,20⟩) case3Inverse1586) (
  Nat.add (scale (mul3 a b c ⟨5,3,20⟩) case3Inverse1587) (
  Nat.add (scale (mul3 a b c ⟨7,3,20⟩) case3Inverse1588) (
  Nat.add (scale (mul3 a b c ⟨9,3,20⟩) case3Inverse1589) (
  Nat.add (scale (mul3 a b c ⟨11,3,20⟩) case3Inverse1590) (
  Nat.add (scale (mul3 a b c ⟨13,3,20⟩) case3Inverse1591) (
  Nat.add (scale (mul3 a b c ⟨15,3,20⟩) case3Inverse1592) (
  Nat.add (scale (mul3 a b c ⟨17,3,20⟩) case3Inverse1593) (
  Nat.add (scale (mul3 a b c ⟨1,5,20⟩) case3Inverse1594) (
  Nat.add (scale (mul3 a b c ⟨3,5,20⟩) case3Inverse1595) (
  Nat.add (scale (mul3 a b c ⟨5,5,20⟩) case3Inverse1596) (
  Nat.add (scale (mul3 a b c ⟨7,5,20⟩) case3Inverse1597) (
  Nat.add (scale (mul3 a b c ⟨9,5,20⟩) case3Inverse1598) (
  Nat.add (scale (mul3 a b c ⟨11,5,20⟩) case3Inverse1599) (
  Nat.add (scale (mul3 a b c ⟨13,5,20⟩) case3Inverse1600) (
  Nat.add (scale (mul3 a b c ⟨1,7,20⟩) case3Inverse1601) (
  Nat.add (scale (mul3 a b c ⟨3,7,20⟩) case3Inverse1602) (
  Nat.add (scale (mul3 a b c ⟨5,7,20⟩) case3Inverse1603) (
  Nat.add (scale (mul3 a b c ⟨7,7,20⟩) case3Inverse1604) (
  Nat.add (scale (mul3 a b c ⟨9,7,20⟩) case3Inverse1605) (
  Nat.add (scale (mul3 a b c ⟨11,7,20⟩) case3Inverse1606) (
  Nat.add (scale (mul3 a b c ⟨1,9,20⟩) case3Inverse1607) (
  Nat.add (scale (mul3 a b c ⟨3,9,20⟩) case3Inverse1608) (
  Nat.add (scale (mul3 a b c ⟨5,9,20⟩) case3Inverse1609) (
  Nat.add (scale (mul3 a b c ⟨7,9,20⟩) case3Inverse1610) (
  Nat.add (scale (mul3 a b c ⟨1,11,20⟩) case3Inverse1611) (
  Nat.add (scale (mul3 a b c ⟨3,11,20⟩) case3Inverse1612) (
  Nat.add (scale (mul3 a b c ⟨5,11,20⟩) case3Inverse1613) (
  Nat.add (scale (mul3 a b c ⟨1,13,20⟩) case3Inverse1614) (
  Nat.add (scale (mul3 a b c ⟨1,1,21⟩) case3Inverse1615) (
  Nat.add (scale (mul3 a b c ⟨3,1,21⟩) case3Inverse1616) (
  Nat.add (scale (mul3 a b c ⟨5,1,21⟩) case3Inverse1617) (
  Nat.add (scale (mul3 a b c ⟨7,1,21⟩) case3Inverse1618) (
  Nat.add (scale (mul3 a b c ⟨9,1,21⟩) case3Inverse1619) (
  Nat.add (scale (mul3 a b c ⟨11,1,21⟩) case3Inverse1620) (
  Nat.add (scale (mul3 a b c ⟨13,1,21⟩) case3Inverse1621) (
  Nat.add (scale (mul3 a b c ⟨15,1,21⟩) case3Inverse1622) (
  Nat.add (scale (mul3 a b c ⟨17,1,21⟩) case3Inverse1623) (
  Nat.add (scale (mul3 a b c ⟨19,1,21⟩) case3Inverse1624) (
  Nat.add (scale (mul3 a b c ⟨1,3,21⟩) case3Inverse1625) (
  Nat.add (scale (mul3 a b c ⟨3,3,21⟩) case3Inverse1626) (
  Nat.add (scale (mul3 a b c ⟨5,3,21⟩) case3Inverse1627) (
  Nat.add (scale (mul3 a b c ⟨7,3,21⟩) case3Inverse1628) (
  Nat.add (scale (mul3 a b c ⟨9,3,21⟩) case3Inverse1629) (
  Nat.add (scale (mul3 a b c ⟨11,3,21⟩) case3Inverse1630) (
  Nat.add (scale (mul3 a b c ⟨13,3,21⟩) case3Inverse1631) (
    case3Dot1632 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot1536 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨11,1,19⟩) case3Inverse1536) (
  Nat.add (scale (mul3 a b c ⟨13,1,19⟩) case3Inverse1537) (
  Nat.add (scale (mul3 a b c ⟨15,1,19⟩) case3Inverse1538) (
  Nat.add (scale (mul3 a b c ⟨17,1,19⟩) case3Inverse1539) (
  Nat.add (scale (mul3 a b c ⟨19,1,19⟩) case3Inverse1540) (
  Nat.add (scale (mul3 a b c ⟨21,1,19⟩) case3Inverse1541) (
  Nat.add (scale (mul3 a b c ⟨1,3,19⟩) case3Inverse1542) (
  Nat.add (scale (mul3 a b c ⟨3,3,19⟩) case3Inverse1543) (
  Nat.add (scale (mul3 a b c ⟨5,3,19⟩) case3Inverse1544) (
  Nat.add (scale (mul3 a b c ⟨7,3,19⟩) case3Inverse1545) (
  Nat.add (scale (mul3 a b c ⟨9,3,19⟩) case3Inverse1546) (
  Nat.add (scale (mul3 a b c ⟨11,3,19⟩) case3Inverse1547) (
  Nat.add (scale (mul3 a b c ⟨13,3,19⟩) case3Inverse1548) (
  Nat.add (scale (mul3 a b c ⟨15,3,19⟩) case3Inverse1549) (
  Nat.add (scale (mul3 a b c ⟨17,3,19⟩) case3Inverse1550) (
  Nat.add (scale (mul3 a b c ⟨1,5,19⟩) case3Inverse1551) (
  Nat.add (scale (mul3 a b c ⟨3,5,19⟩) case3Inverse1552) (
  Nat.add (scale (mul3 a b c ⟨5,5,19⟩) case3Inverse1553) (
  Nat.add (scale (mul3 a b c ⟨7,5,19⟩) case3Inverse1554) (
  Nat.add (scale (mul3 a b c ⟨9,5,19⟩) case3Inverse1555) (
  Nat.add (scale (mul3 a b c ⟨11,5,19⟩) case3Inverse1556) (
  Nat.add (scale (mul3 a b c ⟨13,5,19⟩) case3Inverse1557) (
  Nat.add (scale (mul3 a b c ⟨15,5,19⟩) case3Inverse1558) (
  Nat.add (scale (mul3 a b c ⟨1,7,19⟩) case3Inverse1559) (
  Nat.add (scale (mul3 a b c ⟨3,7,19⟩) case3Inverse1560) (
  Nat.add (scale (mul3 a b c ⟨5,7,19⟩) case3Inverse1561) (
  Nat.add (scale (mul3 a b c ⟨7,7,19⟩) case3Inverse1562) (
  Nat.add (scale (mul3 a b c ⟨9,7,19⟩) case3Inverse1563) (
  Nat.add (scale (mul3 a b c ⟨11,7,19⟩) case3Inverse1564) (
  Nat.add (scale (mul3 a b c ⟨1,9,19⟩) case3Inverse1565) (
  Nat.add (scale (mul3 a b c ⟨3,9,19⟩) case3Inverse1566) (
  Nat.add (scale (mul3 a b c ⟨5,9,19⟩) case3Inverse1567) (
  Nat.add (scale (mul3 a b c ⟨7,9,19⟩) case3Inverse1568) (
  Nat.add (scale (mul3 a b c ⟨9,9,19⟩) case3Inverse1569) (
  Nat.add (scale (mul3 a b c ⟨1,11,19⟩) case3Inverse1570) (
  Nat.add (scale (mul3 a b c ⟨3,11,19⟩) case3Inverse1571) (
  Nat.add (scale (mul3 a b c ⟨5,11,19⟩) case3Inverse1572) (
  Nat.add (scale (mul3 a b c ⟨1,13,19⟩) case3Inverse1573) (
  Nat.add (scale (mul3 a b c ⟨3,13,19⟩) case3Inverse1574) (
  Nat.add (scale (mul3 a b c ⟨1,1,20⟩) case3Inverse1575) (
  Nat.add (scale (mul3 a b c ⟨3,1,20⟩) case3Inverse1576) (
  Nat.add (scale (mul3 a b c ⟨5,1,20⟩) case3Inverse1577) (
  Nat.add (scale (mul3 a b c ⟨7,1,20⟩) case3Inverse1578) (
  Nat.add (scale (mul3 a b c ⟨9,1,20⟩) case3Inverse1579) (
  Nat.add (scale (mul3 a b c ⟨11,1,20⟩) case3Inverse1580) (
  Nat.add (scale (mul3 a b c ⟨13,1,20⟩) case3Inverse1581) (
  Nat.add (scale (mul3 a b c ⟨15,1,20⟩) case3Inverse1582) (
  Nat.add (scale (mul3 a b c ⟨17,1,20⟩) case3Inverse1583) (
    case3Dot1584 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot1488 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨11,1,18⟩) case3Inverse1488) (
  Nat.add (scale (mul3 a b c ⟨13,1,18⟩) case3Inverse1489) (
  Nat.add (scale (mul3 a b c ⟨15,1,18⟩) case3Inverse1490) (
  Nat.add (scale (mul3 a b c ⟨17,1,18⟩) case3Inverse1491) (
  Nat.add (scale (mul3 a b c ⟨19,1,18⟩) case3Inverse1492) (
  Nat.add (scale (mul3 a b c ⟨21,1,18⟩) case3Inverse1493) (
  Nat.add (scale (mul3 a b c ⟨1,3,18⟩) case3Inverse1494) (
  Nat.add (scale (mul3 a b c ⟨3,3,18⟩) case3Inverse1495) (
  Nat.add (scale (mul3 a b c ⟨5,3,18⟩) case3Inverse1496) (
  Nat.add (scale (mul3 a b c ⟨7,3,18⟩) case3Inverse1497) (
  Nat.add (scale (mul3 a b c ⟨9,3,18⟩) case3Inverse1498) (
  Nat.add (scale (mul3 a b c ⟨11,3,18⟩) case3Inverse1499) (
  Nat.add (scale (mul3 a b c ⟨13,3,18⟩) case3Inverse1500) (
  Nat.add (scale (mul3 a b c ⟨15,3,18⟩) case3Inverse1501) (
  Nat.add (scale (mul3 a b c ⟨17,3,18⟩) case3Inverse1502) (
  Nat.add (scale (mul3 a b c ⟨19,3,18⟩) case3Inverse1503) (
  Nat.add (scale (mul3 a b c ⟨1,5,18⟩) case3Inverse1504) (
  Nat.add (scale (mul3 a b c ⟨3,5,18⟩) case3Inverse1505) (
  Nat.add (scale (mul3 a b c ⟨5,5,18⟩) case3Inverse1506) (
  Nat.add (scale (mul3 a b c ⟨7,5,18⟩) case3Inverse1507) (
  Nat.add (scale (mul3 a b c ⟨9,5,18⟩) case3Inverse1508) (
  Nat.add (scale (mul3 a b c ⟨11,5,18⟩) case3Inverse1509) (
  Nat.add (scale (mul3 a b c ⟨13,5,18⟩) case3Inverse1510) (
  Nat.add (scale (mul3 a b c ⟨15,5,18⟩) case3Inverse1511) (
  Nat.add (scale (mul3 a b c ⟨1,7,18⟩) case3Inverse1512) (
  Nat.add (scale (mul3 a b c ⟨3,7,18⟩) case3Inverse1513) (
  Nat.add (scale (mul3 a b c ⟨5,7,18⟩) case3Inverse1514) (
  Nat.add (scale (mul3 a b c ⟨7,7,18⟩) case3Inverse1515) (
  Nat.add (scale (mul3 a b c ⟨9,7,18⟩) case3Inverse1516) (
  Nat.add (scale (mul3 a b c ⟨11,7,18⟩) case3Inverse1517) (
  Nat.add (scale (mul3 a b c ⟨13,7,18⟩) case3Inverse1518) (
  Nat.add (scale (mul3 a b c ⟨1,9,18⟩) case3Inverse1519) (
  Nat.add (scale (mul3 a b c ⟨3,9,18⟩) case3Inverse1520) (
  Nat.add (scale (mul3 a b c ⟨5,9,18⟩) case3Inverse1521) (
  Nat.add (scale (mul3 a b c ⟨7,9,18⟩) case3Inverse1522) (
  Nat.add (scale (mul3 a b c ⟨9,9,18⟩) case3Inverse1523) (
  Nat.add (scale (mul3 a b c ⟨1,11,18⟩) case3Inverse1524) (
  Nat.add (scale (mul3 a b c ⟨3,11,18⟩) case3Inverse1525) (
  Nat.add (scale (mul3 a b c ⟨5,11,18⟩) case3Inverse1526) (
  Nat.add (scale (mul3 a b c ⟨7,11,18⟩) case3Inverse1527) (
  Nat.add (scale (mul3 a b c ⟨1,13,18⟩) case3Inverse1528) (
  Nat.add (scale (mul3 a b c ⟨3,13,18⟩) case3Inverse1529) (
  Nat.add (scale (mul3 a b c ⟨1,15,18⟩) case3Inverse1530) (
  Nat.add (scale (mul3 a b c ⟨1,1,19⟩) case3Inverse1531) (
  Nat.add (scale (mul3 a b c ⟨3,1,19⟩) case3Inverse1532) (
  Nat.add (scale (mul3 a b c ⟨5,1,19⟩) case3Inverse1533) (
  Nat.add (scale (mul3 a b c ⟨7,1,19⟩) case3Inverse1534) (
  Nat.add (scale (mul3 a b c ⟨9,1,19⟩) case3Inverse1535) (
    case3Dot1536 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot1440 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨19,1,17⟩) case3Inverse1440) (
  Nat.add (scale (mul3 a b c ⟨21,1,17⟩) case3Inverse1441) (
  Nat.add (scale (mul3 a b c ⟨23,1,17⟩) case3Inverse1442) (
  Nat.add (scale (mul3 a b c ⟨1,3,17⟩) case3Inverse1443) (
  Nat.add (scale (mul3 a b c ⟨3,3,17⟩) case3Inverse1444) (
  Nat.add (scale (mul3 a b c ⟨5,3,17⟩) case3Inverse1445) (
  Nat.add (scale (mul3 a b c ⟨7,3,17⟩) case3Inverse1446) (
  Nat.add (scale (mul3 a b c ⟨9,3,17⟩) case3Inverse1447) (
  Nat.add (scale (mul3 a b c ⟨11,3,17⟩) case3Inverse1448) (
  Nat.add (scale (mul3 a b c ⟨13,3,17⟩) case3Inverse1449) (
  Nat.add (scale (mul3 a b c ⟨15,3,17⟩) case3Inverse1450) (
  Nat.add (scale (mul3 a b c ⟨17,3,17⟩) case3Inverse1451) (
  Nat.add (scale (mul3 a b c ⟨19,3,17⟩) case3Inverse1452) (
  Nat.add (scale (mul3 a b c ⟨1,5,17⟩) case3Inverse1453) (
  Nat.add (scale (mul3 a b c ⟨3,5,17⟩) case3Inverse1454) (
  Nat.add (scale (mul3 a b c ⟨5,5,17⟩) case3Inverse1455) (
  Nat.add (scale (mul3 a b c ⟨7,5,17⟩) case3Inverse1456) (
  Nat.add (scale (mul3 a b c ⟨9,5,17⟩) case3Inverse1457) (
  Nat.add (scale (mul3 a b c ⟨11,5,17⟩) case3Inverse1458) (
  Nat.add (scale (mul3 a b c ⟨13,5,17⟩) case3Inverse1459) (
  Nat.add (scale (mul3 a b c ⟨15,5,17⟩) case3Inverse1460) (
  Nat.add (scale (mul3 a b c ⟨17,5,17⟩) case3Inverse1461) (
  Nat.add (scale (mul3 a b c ⟨1,7,17⟩) case3Inverse1462) (
  Nat.add (scale (mul3 a b c ⟨3,7,17⟩) case3Inverse1463) (
  Nat.add (scale (mul3 a b c ⟨5,7,17⟩) case3Inverse1464) (
  Nat.add (scale (mul3 a b c ⟨7,7,17⟩) case3Inverse1465) (
  Nat.add (scale (mul3 a b c ⟨9,7,17⟩) case3Inverse1466) (
  Nat.add (scale (mul3 a b c ⟨11,7,17⟩) case3Inverse1467) (
  Nat.add (scale (mul3 a b c ⟨13,7,17⟩) case3Inverse1468) (
  Nat.add (scale (mul3 a b c ⟨1,9,17⟩) case3Inverse1469) (
  Nat.add (scale (mul3 a b c ⟨3,9,17⟩) case3Inverse1470) (
  Nat.add (scale (mul3 a b c ⟨5,9,17⟩) case3Inverse1471) (
  Nat.add (scale (mul3 a b c ⟨7,9,17⟩) case3Inverse1472) (
  Nat.add (scale (mul3 a b c ⟨9,9,17⟩) case3Inverse1473) (
  Nat.add (scale (mul3 a b c ⟨11,9,17⟩) case3Inverse1474) (
  Nat.add (scale (mul3 a b c ⟨1,11,17⟩) case3Inverse1475) (
  Nat.add (scale (mul3 a b c ⟨3,11,17⟩) case3Inverse1476) (
  Nat.add (scale (mul3 a b c ⟨5,11,17⟩) case3Inverse1477) (
  Nat.add (scale (mul3 a b c ⟨7,11,17⟩) case3Inverse1478) (
  Nat.add (scale (mul3 a b c ⟨1,13,17⟩) case3Inverse1479) (
  Nat.add (scale (mul3 a b c ⟨3,13,17⟩) case3Inverse1480) (
  Nat.add (scale (mul3 a b c ⟨5,13,17⟩) case3Inverse1481) (
  Nat.add (scale (mul3 a b c ⟨1,15,17⟩) case3Inverse1482) (
  Nat.add (scale (mul3 a b c ⟨1,1,18⟩) case3Inverse1483) (
  Nat.add (scale (mul3 a b c ⟨3,1,18⟩) case3Inverse1484) (
  Nat.add (scale (mul3 a b c ⟨5,1,18⟩) case3Inverse1485) (
  Nat.add (scale (mul3 a b c ⟨7,1,18⟩) case3Inverse1486) (
  Nat.add (scale (mul3 a b c ⟨9,1,18⟩) case3Inverse1487) (
    case3Dot1488 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot1392 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨9,3,16⟩) case3Inverse1392) (
  Nat.add (scale (mul3 a b c ⟨11,3,16⟩) case3Inverse1393) (
  Nat.add (scale (mul3 a b c ⟨13,3,16⟩) case3Inverse1394) (
  Nat.add (scale (mul3 a b c ⟨15,3,16⟩) case3Inverse1395) (
  Nat.add (scale (mul3 a b c ⟨17,3,16⟩) case3Inverse1396) (
  Nat.add (scale (mul3 a b c ⟨19,3,16⟩) case3Inverse1397) (
  Nat.add (scale (mul3 a b c ⟨21,3,16⟩) case3Inverse1398) (
  Nat.add (scale (mul3 a b c ⟨1,5,16⟩) case3Inverse1399) (
  Nat.add (scale (mul3 a b c ⟨3,5,16⟩) case3Inverse1400) (
  Nat.add (scale (mul3 a b c ⟨5,5,16⟩) case3Inverse1401) (
  Nat.add (scale (mul3 a b c ⟨7,5,16⟩) case3Inverse1402) (
  Nat.add (scale (mul3 a b c ⟨9,5,16⟩) case3Inverse1403) (
  Nat.add (scale (mul3 a b c ⟨11,5,16⟩) case3Inverse1404) (
  Nat.add (scale (mul3 a b c ⟨13,5,16⟩) case3Inverse1405) (
  Nat.add (scale (mul3 a b c ⟨15,5,16⟩) case3Inverse1406) (
  Nat.add (scale (mul3 a b c ⟨17,5,16⟩) case3Inverse1407) (
  Nat.add (scale (mul3 a b c ⟨1,7,16⟩) case3Inverse1408) (
  Nat.add (scale (mul3 a b c ⟨3,7,16⟩) case3Inverse1409) (
  Nat.add (scale (mul3 a b c ⟨5,7,16⟩) case3Inverse1410) (
  Nat.add (scale (mul3 a b c ⟨7,7,16⟩) case3Inverse1411) (
  Nat.add (scale (mul3 a b c ⟨9,7,16⟩) case3Inverse1412) (
  Nat.add (scale (mul3 a b c ⟨11,7,16⟩) case3Inverse1413) (
  Nat.add (scale (mul3 a b c ⟨13,7,16⟩) case3Inverse1414) (
  Nat.add (scale (mul3 a b c ⟨15,7,16⟩) case3Inverse1415) (
  Nat.add (scale (mul3 a b c ⟨1,9,16⟩) case3Inverse1416) (
  Nat.add (scale (mul3 a b c ⟨3,9,16⟩) case3Inverse1417) (
  Nat.add (scale (mul3 a b c ⟨5,9,16⟩) case3Inverse1418) (
  Nat.add (scale (mul3 a b c ⟨7,9,16⟩) case3Inverse1419) (
  Nat.add (scale (mul3 a b c ⟨9,9,16⟩) case3Inverse1420) (
  Nat.add (scale (mul3 a b c ⟨11,9,16⟩) case3Inverse1421) (
  Nat.add (scale (mul3 a b c ⟨1,11,16⟩) case3Inverse1422) (
  Nat.add (scale (mul3 a b c ⟨3,11,16⟩) case3Inverse1423) (
  Nat.add (scale (mul3 a b c ⟨5,11,16⟩) case3Inverse1424) (
  Nat.add (scale (mul3 a b c ⟨7,11,16⟩) case3Inverse1425) (
  Nat.add (scale (mul3 a b c ⟨9,11,16⟩) case3Inverse1426) (
  Nat.add (scale (mul3 a b c ⟨1,13,16⟩) case3Inverse1427) (
  Nat.add (scale (mul3 a b c ⟨3,13,16⟩) case3Inverse1428) (
  Nat.add (scale (mul3 a b c ⟨5,13,16⟩) case3Inverse1429) (
  Nat.add (scale (mul3 a b c ⟨1,15,16⟩) case3Inverse1430) (
  Nat.add (scale (mul3 a b c ⟨1,1,17⟩) case3Inverse1431) (
  Nat.add (scale (mul3 a b c ⟨3,1,17⟩) case3Inverse1432) (
  Nat.add (scale (mul3 a b c ⟨5,1,17⟩) case3Inverse1433) (
  Nat.add (scale (mul3 a b c ⟨7,1,17⟩) case3Inverse1434) (
  Nat.add (scale (mul3 a b c ⟨9,1,17⟩) case3Inverse1435) (
  Nat.add (scale (mul3 a b c ⟨11,1,17⟩) case3Inverse1436) (
  Nat.add (scale (mul3 a b c ⟨13,1,17⟩) case3Inverse1437) (
  Nat.add (scale (mul3 a b c ⟨15,1,17⟩) case3Inverse1438) (
  Nat.add (scale (mul3 a b c ⟨17,1,17⟩) case3Inverse1439) (
    case3Dot1440 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot1344 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨7,5,15⟩) case3Inverse1344) (
  Nat.add (scale (mul3 a b c ⟨9,5,15⟩) case3Inverse1345) (
  Nat.add (scale (mul3 a b c ⟨11,5,15⟩) case3Inverse1346) (
  Nat.add (scale (mul3 a b c ⟨13,5,15⟩) case3Inverse1347) (
  Nat.add (scale (mul3 a b c ⟨15,5,15⟩) case3Inverse1348) (
  Nat.add (scale (mul3 a b c ⟨17,5,15⟩) case3Inverse1349) (
  Nat.add (scale (mul3 a b c ⟨19,5,15⟩) case3Inverse1350) (
  Nat.add (scale (mul3 a b c ⟨1,7,15⟩) case3Inverse1351) (
  Nat.add (scale (mul3 a b c ⟨3,7,15⟩) case3Inverse1352) (
  Nat.add (scale (mul3 a b c ⟨5,7,15⟩) case3Inverse1353) (
  Nat.add (scale (mul3 a b c ⟨7,7,15⟩) case3Inverse1354) (
  Nat.add (scale (mul3 a b c ⟨9,7,15⟩) case3Inverse1355) (
  Nat.add (scale (mul3 a b c ⟨11,7,15⟩) case3Inverse1356) (
  Nat.add (scale (mul3 a b c ⟨13,7,15⟩) case3Inverse1357) (
  Nat.add (scale (mul3 a b c ⟨15,7,15⟩) case3Inverse1358) (
  Nat.add (scale (mul3 a b c ⟨1,9,15⟩) case3Inverse1359) (
  Nat.add (scale (mul3 a b c ⟨3,9,15⟩) case3Inverse1360) (
  Nat.add (scale (mul3 a b c ⟨5,9,15⟩) case3Inverse1361) (
  Nat.add (scale (mul3 a b c ⟨7,9,15⟩) case3Inverse1362) (
  Nat.add (scale (mul3 a b c ⟨9,9,15⟩) case3Inverse1363) (
  Nat.add (scale (mul3 a b c ⟨11,9,15⟩) case3Inverse1364) (
  Nat.add (scale (mul3 a b c ⟨13,9,15⟩) case3Inverse1365) (
  Nat.add (scale (mul3 a b c ⟨1,11,15⟩) case3Inverse1366) (
  Nat.add (scale (mul3 a b c ⟨3,11,15⟩) case3Inverse1367) (
  Nat.add (scale (mul3 a b c ⟨5,11,15⟩) case3Inverse1368) (
  Nat.add (scale (mul3 a b c ⟨7,11,15⟩) case3Inverse1369) (
  Nat.add (scale (mul3 a b c ⟨9,11,15⟩) case3Inverse1370) (
  Nat.add (scale (mul3 a b c ⟨1,13,15⟩) case3Inverse1371) (
  Nat.add (scale (mul3 a b c ⟨3,13,15⟩) case3Inverse1372) (
  Nat.add (scale (mul3 a b c ⟨5,13,15⟩) case3Inverse1373) (
  Nat.add (scale (mul3 a b c ⟨1,15,15⟩) case3Inverse1374) (
  Nat.add (scale (mul3 a b c ⟨3,15,15⟩) case3Inverse1375) (
  Nat.add (scale (mul3 a b c ⟨1,1,16⟩) case3Inverse1376) (
  Nat.add (scale (mul3 a b c ⟨3,1,16⟩) case3Inverse1377) (
  Nat.add (scale (mul3 a b c ⟨5,1,16⟩) case3Inverse1378) (
  Nat.add (scale (mul3 a b c ⟨7,1,16⟩) case3Inverse1379) (
  Nat.add (scale (mul3 a b c ⟨9,1,16⟩) case3Inverse1380) (
  Nat.add (scale (mul3 a b c ⟨11,1,16⟩) case3Inverse1381) (
  Nat.add (scale (mul3 a b c ⟨13,1,16⟩) case3Inverse1382) (
  Nat.add (scale (mul3 a b c ⟨15,1,16⟩) case3Inverse1383) (
  Nat.add (scale (mul3 a b c ⟨17,1,16⟩) case3Inverse1384) (
  Nat.add (scale (mul3 a b c ⟨19,1,16⟩) case3Inverse1385) (
  Nat.add (scale (mul3 a b c ⟨21,1,16⟩) case3Inverse1386) (
  Nat.add (scale (mul3 a b c ⟨23,1,16⟩) case3Inverse1387) (
  Nat.add (scale (mul3 a b c ⟨1,3,16⟩) case3Inverse1388) (
  Nat.add (scale (mul3 a b c ⟨3,3,16⟩) case3Inverse1389) (
  Nat.add (scale (mul3 a b c ⟨5,3,16⟩) case3Inverse1390) (
  Nat.add (scale (mul3 a b c ⟨7,3,16⟩) case3Inverse1391) (
    case3Dot1392 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot1296 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨15,7,14⟩) case3Inverse1296) (
  Nat.add (scale (mul3 a b c ⟨17,7,14⟩) case3Inverse1297) (
  Nat.add (scale (mul3 a b c ⟨1,9,14⟩) case3Inverse1298) (
  Nat.add (scale (mul3 a b c ⟨3,9,14⟩) case3Inverse1299) (
  Nat.add (scale (mul3 a b c ⟨5,9,14⟩) case3Inverse1300) (
  Nat.add (scale (mul3 a b c ⟨7,9,14⟩) case3Inverse1301) (
  Nat.add (scale (mul3 a b c ⟨9,9,14⟩) case3Inverse1302) (
  Nat.add (scale (mul3 a b c ⟨11,9,14⟩) case3Inverse1303) (
  Nat.add (scale (mul3 a b c ⟨13,9,14⟩) case3Inverse1304) (
  Nat.add (scale (mul3 a b c ⟨1,11,14⟩) case3Inverse1305) (
  Nat.add (scale (mul3 a b c ⟨3,11,14⟩) case3Inverse1306) (
  Nat.add (scale (mul3 a b c ⟨5,11,14⟩) case3Inverse1307) (
  Nat.add (scale (mul3 a b c ⟨7,11,14⟩) case3Inverse1308) (
  Nat.add (scale (mul3 a b c ⟨9,11,14⟩) case3Inverse1309) (
  Nat.add (scale (mul3 a b c ⟨1,13,14⟩) case3Inverse1310) (
  Nat.add (scale (mul3 a b c ⟨3,13,14⟩) case3Inverse1311) (
  Nat.add (scale (mul3 a b c ⟨5,13,14⟩) case3Inverse1312) (
  Nat.add (scale (mul3 a b c ⟨7,13,14⟩) case3Inverse1313) (
  Nat.add (scale (mul3 a b c ⟨1,15,14⟩) case3Inverse1314) (
  Nat.add (scale (mul3 a b c ⟨3,15,14⟩) case3Inverse1315) (
  Nat.add (scale (mul3 a b c ⟨1,17,14⟩) case3Inverse1316) (
  Nat.add (scale (mul3 a b c ⟨1,1,15⟩) case3Inverse1317) (
  Nat.add (scale (mul3 a b c ⟨3,1,15⟩) case3Inverse1318) (
  Nat.add (scale (mul3 a b c ⟨5,1,15⟩) case3Inverse1319) (
  Nat.add (scale (mul3 a b c ⟨7,1,15⟩) case3Inverse1320) (
  Nat.add (scale (mul3 a b c ⟨9,1,15⟩) case3Inverse1321) (
  Nat.add (scale (mul3 a b c ⟨11,1,15⟩) case3Inverse1322) (
  Nat.add (scale (mul3 a b c ⟨13,1,15⟩) case3Inverse1323) (
  Nat.add (scale (mul3 a b c ⟨15,1,15⟩) case3Inverse1324) (
  Nat.add (scale (mul3 a b c ⟨17,1,15⟩) case3Inverse1325) (
  Nat.add (scale (mul3 a b c ⟨19,1,15⟩) case3Inverse1326) (
  Nat.add (scale (mul3 a b c ⟨21,1,15⟩) case3Inverse1327) (
  Nat.add (scale (mul3 a b c ⟨23,1,15⟩) case3Inverse1328) (
  Nat.add (scale (mul3 a b c ⟨25,1,15⟩) case3Inverse1329) (
  Nat.add (scale (mul3 a b c ⟨1,3,15⟩) case3Inverse1330) (
  Nat.add (scale (mul3 a b c ⟨3,3,15⟩) case3Inverse1331) (
  Nat.add (scale (mul3 a b c ⟨5,3,15⟩) case3Inverse1332) (
  Nat.add (scale (mul3 a b c ⟨7,3,15⟩) case3Inverse1333) (
  Nat.add (scale (mul3 a b c ⟨9,3,15⟩) case3Inverse1334) (
  Nat.add (scale (mul3 a b c ⟨11,3,15⟩) case3Inverse1335) (
  Nat.add (scale (mul3 a b c ⟨13,3,15⟩) case3Inverse1336) (
  Nat.add (scale (mul3 a b c ⟨15,3,15⟩) case3Inverse1337) (
  Nat.add (scale (mul3 a b c ⟨17,3,15⟩) case3Inverse1338) (
  Nat.add (scale (mul3 a b c ⟨19,3,15⟩) case3Inverse1339) (
  Nat.add (scale (mul3 a b c ⟨21,3,15⟩) case3Inverse1340) (
  Nat.add (scale (mul3 a b c ⟨1,5,15⟩) case3Inverse1341) (
  Nat.add (scale (mul3 a b c ⟨3,5,15⟩) case3Inverse1342) (
  Nat.add (scale (mul3 a b c ⟨5,5,15⟩) case3Inverse1343) (
    case3Dot1344 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot1248 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨5,13,13⟩) case3Inverse1248) (
  Nat.add (scale (mul3 a b c ⟨7,13,13⟩) case3Inverse1249) (
  Nat.add (scale (mul3 a b c ⟨1,15,13⟩) case3Inverse1250) (
  Nat.add (scale (mul3 a b c ⟨3,15,13⟩) case3Inverse1251) (
  Nat.add (scale (mul3 a b c ⟨5,15,13⟩) case3Inverse1252) (
  Nat.add (scale (mul3 a b c ⟨1,17,13⟩) case3Inverse1253) (
  Nat.add (scale (mul3 a b c ⟨1,1,14⟩) case3Inverse1254) (
  Nat.add (scale (mul3 a b c ⟨3,1,14⟩) case3Inverse1255) (
  Nat.add (scale (mul3 a b c ⟨5,1,14⟩) case3Inverse1256) (
  Nat.add (scale (mul3 a b c ⟨7,1,14⟩) case3Inverse1257) (
  Nat.add (scale (mul3 a b c ⟨9,1,14⟩) case3Inverse1258) (
  Nat.add (scale (mul3 a b c ⟨11,1,14⟩) case3Inverse1259) (
  Nat.add (scale (mul3 a b c ⟨13,1,14⟩) case3Inverse1260) (
  Nat.add (scale (mul3 a b c ⟨15,1,14⟩) case3Inverse1261) (
  Nat.add (scale (mul3 a b c ⟨17,1,14⟩) case3Inverse1262) (
  Nat.add (scale (mul3 a b c ⟨19,1,14⟩) case3Inverse1263) (
  Nat.add (scale (mul3 a b c ⟨21,1,14⟩) case3Inverse1264) (
  Nat.add (scale (mul3 a b c ⟨23,1,14⟩) case3Inverse1265) (
  Nat.add (scale (mul3 a b c ⟨25,1,14⟩) case3Inverse1266) (
  Nat.add (scale (mul3 a b c ⟨1,3,14⟩) case3Inverse1267) (
  Nat.add (scale (mul3 a b c ⟨3,3,14⟩) case3Inverse1268) (
  Nat.add (scale (mul3 a b c ⟨5,3,14⟩) case3Inverse1269) (
  Nat.add (scale (mul3 a b c ⟨7,3,14⟩) case3Inverse1270) (
  Nat.add (scale (mul3 a b c ⟨9,3,14⟩) case3Inverse1271) (
  Nat.add (scale (mul3 a b c ⟨11,3,14⟩) case3Inverse1272) (
  Nat.add (scale (mul3 a b c ⟨13,3,14⟩) case3Inverse1273) (
  Nat.add (scale (mul3 a b c ⟨15,3,14⟩) case3Inverse1274) (
  Nat.add (scale (mul3 a b c ⟨17,3,14⟩) case3Inverse1275) (
  Nat.add (scale (mul3 a b c ⟨19,3,14⟩) case3Inverse1276) (
  Nat.add (scale (mul3 a b c ⟨21,3,14⟩) case3Inverse1277) (
  Nat.add (scale (mul3 a b c ⟨23,3,14⟩) case3Inverse1278) (
  Nat.add (scale (mul3 a b c ⟨1,5,14⟩) case3Inverse1279) (
  Nat.add (scale (mul3 a b c ⟨3,5,14⟩) case3Inverse1280) (
  Nat.add (scale (mul3 a b c ⟨5,5,14⟩) case3Inverse1281) (
  Nat.add (scale (mul3 a b c ⟨7,5,14⟩) case3Inverse1282) (
  Nat.add (scale (mul3 a b c ⟨9,5,14⟩) case3Inverse1283) (
  Nat.add (scale (mul3 a b c ⟨11,5,14⟩) case3Inverse1284) (
  Nat.add (scale (mul3 a b c ⟨13,5,14⟩) case3Inverse1285) (
  Nat.add (scale (mul3 a b c ⟨15,5,14⟩) case3Inverse1286) (
  Nat.add (scale (mul3 a b c ⟨17,5,14⟩) case3Inverse1287) (
  Nat.add (scale (mul3 a b c ⟨19,5,14⟩) case3Inverse1288) (
  Nat.add (scale (mul3 a b c ⟨1,7,14⟩) case3Inverse1289) (
  Nat.add (scale (mul3 a b c ⟨3,7,14⟩) case3Inverse1290) (
  Nat.add (scale (mul3 a b c ⟨5,7,14⟩) case3Inverse1291) (
  Nat.add (scale (mul3 a b c ⟨7,7,14⟩) case3Inverse1292) (
  Nat.add (scale (mul3 a b c ⟨9,7,14⟩) case3Inverse1293) (
  Nat.add (scale (mul3 a b c ⟨11,7,14⟩) case3Inverse1294) (
  Nat.add (scale (mul3 a b c ⟨13,7,14⟩) case3Inverse1295) (
    case3Dot1296 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot1200 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨27,1,13⟩) case3Inverse1200) (
  Nat.add (scale (mul3 a b c ⟨1,3,13⟩) case3Inverse1201) (
  Nat.add (scale (mul3 a b c ⟨3,3,13⟩) case3Inverse1202) (
  Nat.add (scale (mul3 a b c ⟨5,3,13⟩) case3Inverse1203) (
  Nat.add (scale (mul3 a b c ⟨7,3,13⟩) case3Inverse1204) (
  Nat.add (scale (mul3 a b c ⟨9,3,13⟩) case3Inverse1205) (
  Nat.add (scale (mul3 a b c ⟨11,3,13⟩) case3Inverse1206) (
  Nat.add (scale (mul3 a b c ⟨13,3,13⟩) case3Inverse1207) (
  Nat.add (scale (mul3 a b c ⟨15,3,13⟩) case3Inverse1208) (
  Nat.add (scale (mul3 a b c ⟨17,3,13⟩) case3Inverse1209) (
  Nat.add (scale (mul3 a b c ⟨19,3,13⟩) case3Inverse1210) (
  Nat.add (scale (mul3 a b c ⟨21,3,13⟩) case3Inverse1211) (
  Nat.add (scale (mul3 a b c ⟨23,3,13⟩) case3Inverse1212) (
  Nat.add (scale (mul3 a b c ⟨1,5,13⟩) case3Inverse1213) (
  Nat.add (scale (mul3 a b c ⟨3,5,13⟩) case3Inverse1214) (
  Nat.add (scale (mul3 a b c ⟨5,5,13⟩) case3Inverse1215) (
  Nat.add (scale (mul3 a b c ⟨7,5,13⟩) case3Inverse1216) (
  Nat.add (scale (mul3 a b c ⟨9,5,13⟩) case3Inverse1217) (
  Nat.add (scale (mul3 a b c ⟨11,5,13⟩) case3Inverse1218) (
  Nat.add (scale (mul3 a b c ⟨13,5,13⟩) case3Inverse1219) (
  Nat.add (scale (mul3 a b c ⟨15,5,13⟩) case3Inverse1220) (
  Nat.add (scale (mul3 a b c ⟨17,5,13⟩) case3Inverse1221) (
  Nat.add (scale (mul3 a b c ⟨19,5,13⟩) case3Inverse1222) (
  Nat.add (scale (mul3 a b c ⟨21,5,13⟩) case3Inverse1223) (
  Nat.add (scale (mul3 a b c ⟨1,7,13⟩) case3Inverse1224) (
  Nat.add (scale (mul3 a b c ⟨3,7,13⟩) case3Inverse1225) (
  Nat.add (scale (mul3 a b c ⟨5,7,13⟩) case3Inverse1226) (
  Nat.add (scale (mul3 a b c ⟨7,7,13⟩) case3Inverse1227) (
  Nat.add (scale (mul3 a b c ⟨9,7,13⟩) case3Inverse1228) (
  Nat.add (scale (mul3 a b c ⟨11,7,13⟩) case3Inverse1229) (
  Nat.add (scale (mul3 a b c ⟨13,7,13⟩) case3Inverse1230) (
  Nat.add (scale (mul3 a b c ⟨15,7,13⟩) case3Inverse1231) (
  Nat.add (scale (mul3 a b c ⟨17,7,13⟩) case3Inverse1232) (
  Nat.add (scale (mul3 a b c ⟨1,9,13⟩) case3Inverse1233) (
  Nat.add (scale (mul3 a b c ⟨3,9,13⟩) case3Inverse1234) (
  Nat.add (scale (mul3 a b c ⟨5,9,13⟩) case3Inverse1235) (
  Nat.add (scale (mul3 a b c ⟨7,9,13⟩) case3Inverse1236) (
  Nat.add (scale (mul3 a b c ⟨9,9,13⟩) case3Inverse1237) (
  Nat.add (scale (mul3 a b c ⟨11,9,13⟩) case3Inverse1238) (
  Nat.add (scale (mul3 a b c ⟨13,9,13⟩) case3Inverse1239) (
  Nat.add (scale (mul3 a b c ⟨1,11,13⟩) case3Inverse1240) (
  Nat.add (scale (mul3 a b c ⟨3,11,13⟩) case3Inverse1241) (
  Nat.add (scale (mul3 a b c ⟨5,11,13⟩) case3Inverse1242) (
  Nat.add (scale (mul3 a b c ⟨7,11,13⟩) case3Inverse1243) (
  Nat.add (scale (mul3 a b c ⟨9,11,13⟩) case3Inverse1244) (
  Nat.add (scale (mul3 a b c ⟨11,11,13⟩) case3Inverse1245) (
  Nat.add (scale (mul3 a b c ⟨1,13,13⟩) case3Inverse1246) (
  Nat.add (scale (mul3 a b c ⟨3,13,13⟩) case3Inverse1247) (
    case3Dot1248 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot1152 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨17,5,12⟩) case3Inverse1152) (
  Nat.add (scale (mul3 a b c ⟨19,5,12⟩) case3Inverse1153) (
  Nat.add (scale (mul3 a b c ⟨21,5,12⟩) case3Inverse1154) (
  Nat.add (scale (mul3 a b c ⟨1,7,12⟩) case3Inverse1155) (
  Nat.add (scale (mul3 a b c ⟨3,7,12⟩) case3Inverse1156) (
  Nat.add (scale (mul3 a b c ⟨5,7,12⟩) case3Inverse1157) (
  Nat.add (scale (mul3 a b c ⟨7,7,12⟩) case3Inverse1158) (
  Nat.add (scale (mul3 a b c ⟨9,7,12⟩) case3Inverse1159) (
  Nat.add (scale (mul3 a b c ⟨11,7,12⟩) case3Inverse1160) (
  Nat.add (scale (mul3 a b c ⟨13,7,12⟩) case3Inverse1161) (
  Nat.add (scale (mul3 a b c ⟨15,7,12⟩) case3Inverse1162) (
  Nat.add (scale (mul3 a b c ⟨17,7,12⟩) case3Inverse1163) (
  Nat.add (scale (mul3 a b c ⟨1,9,12⟩) case3Inverse1164) (
  Nat.add (scale (mul3 a b c ⟨3,9,12⟩) case3Inverse1165) (
  Nat.add (scale (mul3 a b c ⟨5,9,12⟩) case3Inverse1166) (
  Nat.add (scale (mul3 a b c ⟨7,9,12⟩) case3Inverse1167) (
  Nat.add (scale (mul3 a b c ⟨9,9,12⟩) case3Inverse1168) (
  Nat.add (scale (mul3 a b c ⟨11,9,12⟩) case3Inverse1169) (
  Nat.add (scale (mul3 a b c ⟨13,9,12⟩) case3Inverse1170) (
  Nat.add (scale (mul3 a b c ⟨15,9,12⟩) case3Inverse1171) (
  Nat.add (scale (mul3 a b c ⟨1,11,12⟩) case3Inverse1172) (
  Nat.add (scale (mul3 a b c ⟨3,11,12⟩) case3Inverse1173) (
  Nat.add (scale (mul3 a b c ⟨5,11,12⟩) case3Inverse1174) (
  Nat.add (scale (mul3 a b c ⟨7,11,12⟩) case3Inverse1175) (
  Nat.add (scale (mul3 a b c ⟨9,11,12⟩) case3Inverse1176) (
  Nat.add (scale (mul3 a b c ⟨11,11,12⟩) case3Inverse1177) (
  Nat.add (scale (mul3 a b c ⟨1,13,12⟩) case3Inverse1178) (
  Nat.add (scale (mul3 a b c ⟨3,13,12⟩) case3Inverse1179) (
  Nat.add (scale (mul3 a b c ⟨5,13,12⟩) case3Inverse1180) (
  Nat.add (scale (mul3 a b c ⟨7,13,12⟩) case3Inverse1181) (
  Nat.add (scale (mul3 a b c ⟨9,13,12⟩) case3Inverse1182) (
  Nat.add (scale (mul3 a b c ⟨1,15,12⟩) case3Inverse1183) (
  Nat.add (scale (mul3 a b c ⟨3,15,12⟩) case3Inverse1184) (
  Nat.add (scale (mul3 a b c ⟨5,15,12⟩) case3Inverse1185) (
  Nat.add (scale (mul3 a b c ⟨1,17,12⟩) case3Inverse1186) (
  Nat.add (scale (mul3 a b c ⟨1,1,13⟩) case3Inverse1187) (
  Nat.add (scale (mul3 a b c ⟨3,1,13⟩) case3Inverse1188) (
  Nat.add (scale (mul3 a b c ⟨5,1,13⟩) case3Inverse1189) (
  Nat.add (scale (mul3 a b c ⟨7,1,13⟩) case3Inverse1190) (
  Nat.add (scale (mul3 a b c ⟨9,1,13⟩) case3Inverse1191) (
  Nat.add (scale (mul3 a b c ⟨11,1,13⟩) case3Inverse1192) (
  Nat.add (scale (mul3 a b c ⟨13,1,13⟩) case3Inverse1193) (
  Nat.add (scale (mul3 a b c ⟨15,1,13⟩) case3Inverse1194) (
  Nat.add (scale (mul3 a b c ⟨17,1,13⟩) case3Inverse1195) (
  Nat.add (scale (mul3 a b c ⟨19,1,13⟩) case3Inverse1196) (
  Nat.add (scale (mul3 a b c ⟨21,1,13⟩) case3Inverse1197) (
  Nat.add (scale (mul3 a b c ⟨23,1,13⟩) case3Inverse1198) (
  Nat.add (scale (mul3 a b c ⟨25,1,13⟩) case3Inverse1199) (
    case3Dot1200 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot1104 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨9,11,11⟩) case3Inverse1104) (
  Nat.add (scale (mul3 a b c ⟨11,11,11⟩) case3Inverse1105) (
  Nat.add (scale (mul3 a b c ⟨13,11,11⟩) case3Inverse1106) (
  Nat.add (scale (mul3 a b c ⟨1,13,11⟩) case3Inverse1107) (
  Nat.add (scale (mul3 a b c ⟨3,13,11⟩) case3Inverse1108) (
  Nat.add (scale (mul3 a b c ⟨5,13,11⟩) case3Inverse1109) (
  Nat.add (scale (mul3 a b c ⟨7,13,11⟩) case3Inverse1110) (
  Nat.add (scale (mul3 a b c ⟨9,13,11⟩) case3Inverse1111) (
  Nat.add (scale (mul3 a b c ⟨1,15,11⟩) case3Inverse1112) (
  Nat.add (scale (mul3 a b c ⟨3,15,11⟩) case3Inverse1113) (
  Nat.add (scale (mul3 a b c ⟨5,15,11⟩) case3Inverse1114) (
  Nat.add (scale (mul3 a b c ⟨1,17,11⟩) case3Inverse1115) (
  Nat.add (scale (mul3 a b c ⟨3,17,11⟩) case3Inverse1116) (
  Nat.add (scale (mul3 a b c ⟨1,1,12⟩) case3Inverse1117) (
  Nat.add (scale (mul3 a b c ⟨3,1,12⟩) case3Inverse1118) (
  Nat.add (scale (mul3 a b c ⟨5,1,12⟩) case3Inverse1119) (
  Nat.add (scale (mul3 a b c ⟨7,1,12⟩) case3Inverse1120) (
  Nat.add (scale (mul3 a b c ⟨9,1,12⟩) case3Inverse1121) (
  Nat.add (scale (mul3 a b c ⟨11,1,12⟩) case3Inverse1122) (
  Nat.add (scale (mul3 a b c ⟨13,1,12⟩) case3Inverse1123) (
  Nat.add (scale (mul3 a b c ⟨15,1,12⟩) case3Inverse1124) (
  Nat.add (scale (mul3 a b c ⟨17,1,12⟩) case3Inverse1125) (
  Nat.add (scale (mul3 a b c ⟨19,1,12⟩) case3Inverse1126) (
  Nat.add (scale (mul3 a b c ⟨21,1,12⟩) case3Inverse1127) (
  Nat.add (scale (mul3 a b c ⟨23,1,12⟩) case3Inverse1128) (
  Nat.add (scale (mul3 a b c ⟨25,1,12⟩) case3Inverse1129) (
  Nat.add (scale (mul3 a b c ⟨27,1,12⟩) case3Inverse1130) (
  Nat.add (scale (mul3 a b c ⟨1,3,12⟩) case3Inverse1131) (
  Nat.add (scale (mul3 a b c ⟨3,3,12⟩) case3Inverse1132) (
  Nat.add (scale (mul3 a b c ⟨5,3,12⟩) case3Inverse1133) (
  Nat.add (scale (mul3 a b c ⟨7,3,12⟩) case3Inverse1134) (
  Nat.add (scale (mul3 a b c ⟨9,3,12⟩) case3Inverse1135) (
  Nat.add (scale (mul3 a b c ⟨11,3,12⟩) case3Inverse1136) (
  Nat.add (scale (mul3 a b c ⟨13,3,12⟩) case3Inverse1137) (
  Nat.add (scale (mul3 a b c ⟨15,3,12⟩) case3Inverse1138) (
  Nat.add (scale (mul3 a b c ⟨17,3,12⟩) case3Inverse1139) (
  Nat.add (scale (mul3 a b c ⟨19,3,12⟩) case3Inverse1140) (
  Nat.add (scale (mul3 a b c ⟨21,3,12⟩) case3Inverse1141) (
  Nat.add (scale (mul3 a b c ⟨23,3,12⟩) case3Inverse1142) (
  Nat.add (scale (mul3 a b c ⟨25,3,12⟩) case3Inverse1143) (
  Nat.add (scale (mul3 a b c ⟨1,5,12⟩) case3Inverse1144) (
  Nat.add (scale (mul3 a b c ⟨3,5,12⟩) case3Inverse1145) (
  Nat.add (scale (mul3 a b c ⟨5,5,12⟩) case3Inverse1146) (
  Nat.add (scale (mul3 a b c ⟨7,5,12⟩) case3Inverse1147) (
  Nat.add (scale (mul3 a b c ⟨9,5,12⟩) case3Inverse1148) (
  Nat.add (scale (mul3 a b c ⟨11,5,12⟩) case3Inverse1149) (
  Nat.add (scale (mul3 a b c ⟨13,5,12⟩) case3Inverse1150) (
  Nat.add (scale (mul3 a b c ⟨15,5,12⟩) case3Inverse1151) (
    case3Dot1152 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot1056 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨27,1,11⟩) case3Inverse1056) (
  Nat.add (scale (mul3 a b c ⟨29,1,11⟩) case3Inverse1057) (
  Nat.add (scale (mul3 a b c ⟨1,3,11⟩) case3Inverse1058) (
  Nat.add (scale (mul3 a b c ⟨3,3,11⟩) case3Inverse1059) (
  Nat.add (scale (mul3 a b c ⟨5,3,11⟩) case3Inverse1060) (
  Nat.add (scale (mul3 a b c ⟨7,3,11⟩) case3Inverse1061) (
  Nat.add (scale (mul3 a b c ⟨9,3,11⟩) case3Inverse1062) (
  Nat.add (scale (mul3 a b c ⟨11,3,11⟩) case3Inverse1063) (
  Nat.add (scale (mul3 a b c ⟨13,3,11⟩) case3Inverse1064) (
  Nat.add (scale (mul3 a b c ⟨15,3,11⟩) case3Inverse1065) (
  Nat.add (scale (mul3 a b c ⟨17,3,11⟩) case3Inverse1066) (
  Nat.add (scale (mul3 a b c ⟨19,3,11⟩) case3Inverse1067) (
  Nat.add (scale (mul3 a b c ⟨21,3,11⟩) case3Inverse1068) (
  Nat.add (scale (mul3 a b c ⟨23,3,11⟩) case3Inverse1069) (
  Nat.add (scale (mul3 a b c ⟨25,3,11⟩) case3Inverse1070) (
  Nat.add (scale (mul3 a b c ⟨1,5,11⟩) case3Inverse1071) (
  Nat.add (scale (mul3 a b c ⟨3,5,11⟩) case3Inverse1072) (
  Nat.add (scale (mul3 a b c ⟨5,5,11⟩) case3Inverse1073) (
  Nat.add (scale (mul3 a b c ⟨7,5,11⟩) case3Inverse1074) (
  Nat.add (scale (mul3 a b c ⟨9,5,11⟩) case3Inverse1075) (
  Nat.add (scale (mul3 a b c ⟨11,5,11⟩) case3Inverse1076) (
  Nat.add (scale (mul3 a b c ⟨13,5,11⟩) case3Inverse1077) (
  Nat.add (scale (mul3 a b c ⟨15,5,11⟩) case3Inverse1078) (
  Nat.add (scale (mul3 a b c ⟨17,5,11⟩) case3Inverse1079) (
  Nat.add (scale (mul3 a b c ⟨19,5,11⟩) case3Inverse1080) (
  Nat.add (scale (mul3 a b c ⟨21,5,11⟩) case3Inverse1081) (
  Nat.add (scale (mul3 a b c ⟨1,7,11⟩) case3Inverse1082) (
  Nat.add (scale (mul3 a b c ⟨3,7,11⟩) case3Inverse1083) (
  Nat.add (scale (mul3 a b c ⟨5,7,11⟩) case3Inverse1084) (
  Nat.add (scale (mul3 a b c ⟨7,7,11⟩) case3Inverse1085) (
  Nat.add (scale (mul3 a b c ⟨9,7,11⟩) case3Inverse1086) (
  Nat.add (scale (mul3 a b c ⟨11,7,11⟩) case3Inverse1087) (
  Nat.add (scale (mul3 a b c ⟨13,7,11⟩) case3Inverse1088) (
  Nat.add (scale (mul3 a b c ⟨15,7,11⟩) case3Inverse1089) (
  Nat.add (scale (mul3 a b c ⟨17,7,11⟩) case3Inverse1090) (
  Nat.add (scale (mul3 a b c ⟨19,7,11⟩) case3Inverse1091) (
  Nat.add (scale (mul3 a b c ⟨1,9,11⟩) case3Inverse1092) (
  Nat.add (scale (mul3 a b c ⟨3,9,11⟩) case3Inverse1093) (
  Nat.add (scale (mul3 a b c ⟨5,9,11⟩) case3Inverse1094) (
  Nat.add (scale (mul3 a b c ⟨7,9,11⟩) case3Inverse1095) (
  Nat.add (scale (mul3 a b c ⟨9,9,11⟩) case3Inverse1096) (
  Nat.add (scale (mul3 a b c ⟨11,9,11⟩) case3Inverse1097) (
  Nat.add (scale (mul3 a b c ⟨13,9,11⟩) case3Inverse1098) (
  Nat.add (scale (mul3 a b c ⟨15,9,11⟩) case3Inverse1099) (
  Nat.add (scale (mul3 a b c ⟨1,11,11⟩) case3Inverse1100) (
  Nat.add (scale (mul3 a b c ⟨3,11,11⟩) case3Inverse1101) (
  Nat.add (scale (mul3 a b c ⟨5,11,11⟩) case3Inverse1102) (
  Nat.add (scale (mul3 a b c ⟨7,11,11⟩) case3Inverse1103) (
    case3Dot1104 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot1008 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨5,7,10⟩) case3Inverse1008) (
  Nat.add (scale (mul3 a b c ⟨7,7,10⟩) case3Inverse1009) (
  Nat.add (scale (mul3 a b c ⟨9,7,10⟩) case3Inverse1010) (
  Nat.add (scale (mul3 a b c ⟨11,7,10⟩) case3Inverse1011) (
  Nat.add (scale (mul3 a b c ⟨13,7,10⟩) case3Inverse1012) (
  Nat.add (scale (mul3 a b c ⟨15,7,10⟩) case3Inverse1013) (
  Nat.add (scale (mul3 a b c ⟨17,7,10⟩) case3Inverse1014) (
  Nat.add (scale (mul3 a b c ⟨19,7,10⟩) case3Inverse1015) (
  Nat.add (scale (mul3 a b c ⟨1,9,10⟩) case3Inverse1016) (
  Nat.add (scale (mul3 a b c ⟨3,9,10⟩) case3Inverse1017) (
  Nat.add (scale (mul3 a b c ⟨5,9,10⟩) case3Inverse1018) (
  Nat.add (scale (mul3 a b c ⟨7,9,10⟩) case3Inverse1019) (
  Nat.add (scale (mul3 a b c ⟨9,9,10⟩) case3Inverse1020) (
  Nat.add (scale (mul3 a b c ⟨11,9,10⟩) case3Inverse1021) (
  Nat.add (scale (mul3 a b c ⟨13,9,10⟩) case3Inverse1022) (
  Nat.add (scale (mul3 a b c ⟨15,9,10⟩) case3Inverse1023) (
  Nat.add (scale (mul3 a b c ⟨17,9,10⟩) case3Inverse1024) (
  Nat.add (scale (mul3 a b c ⟨1,11,10⟩) case3Inverse1025) (
  Nat.add (scale (mul3 a b c ⟨3,11,10⟩) case3Inverse1026) (
  Nat.add (scale (mul3 a b c ⟨5,11,10⟩) case3Inverse1027) (
  Nat.add (scale (mul3 a b c ⟨7,11,10⟩) case3Inverse1028) (
  Nat.add (scale (mul3 a b c ⟨9,11,10⟩) case3Inverse1029) (
  Nat.add (scale (mul3 a b c ⟨11,11,10⟩) case3Inverse1030) (
  Nat.add (scale (mul3 a b c ⟨13,11,10⟩) case3Inverse1031) (
  Nat.add (scale (mul3 a b c ⟨1,13,10⟩) case3Inverse1032) (
  Nat.add (scale (mul3 a b c ⟨3,13,10⟩) case3Inverse1033) (
  Nat.add (scale (mul3 a b c ⟨5,13,10⟩) case3Inverse1034) (
  Nat.add (scale (mul3 a b c ⟨7,13,10⟩) case3Inverse1035) (
  Nat.add (scale (mul3 a b c ⟨9,13,10⟩) case3Inverse1036) (
  Nat.add (scale (mul3 a b c ⟨1,15,10⟩) case3Inverse1037) (
  Nat.add (scale (mul3 a b c ⟨3,15,10⟩) case3Inverse1038) (
  Nat.add (scale (mul3 a b c ⟨5,15,10⟩) case3Inverse1039) (
  Nat.add (scale (mul3 a b c ⟨7,15,10⟩) case3Inverse1040) (
  Nat.add (scale (mul3 a b c ⟨1,17,10⟩) case3Inverse1041) (
  Nat.add (scale (mul3 a b c ⟨3,17,10⟩) case3Inverse1042) (
  Nat.add (scale (mul3 a b c ⟨1,1,11⟩) case3Inverse1043) (
  Nat.add (scale (mul3 a b c ⟨3,1,11⟩) case3Inverse1044) (
  Nat.add (scale (mul3 a b c ⟨5,1,11⟩) case3Inverse1045) (
  Nat.add (scale (mul3 a b c ⟨7,1,11⟩) case3Inverse1046) (
  Nat.add (scale (mul3 a b c ⟨9,1,11⟩) case3Inverse1047) (
  Nat.add (scale (mul3 a b c ⟨11,1,11⟩) case3Inverse1048) (
  Nat.add (scale (mul3 a b c ⟨13,1,11⟩) case3Inverse1049) (
  Nat.add (scale (mul3 a b c ⟨15,1,11⟩) case3Inverse1050) (
  Nat.add (scale (mul3 a b c ⟨17,1,11⟩) case3Inverse1051) (
  Nat.add (scale (mul3 a b c ⟨19,1,11⟩) case3Inverse1052) (
  Nat.add (scale (mul3 a b c ⟨21,1,11⟩) case3Inverse1053) (
  Nat.add (scale (mul3 a b c ⟨23,1,11⟩) case3Inverse1054) (
  Nat.add (scale (mul3 a b c ⟨25,1,11⟩) case3Inverse1055) (
    case3Dot1056 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot960 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨3,15,9⟩) case3Inverse960) (
  Nat.add (scale (mul3 a b c ⟨5,15,9⟩) case3Inverse961) (
  Nat.add (scale (mul3 a b c ⟨7,15,9⟩) case3Inverse962) (
  Nat.add (scale (mul3 a b c ⟨1,17,9⟩) case3Inverse963) (
  Nat.add (scale (mul3 a b c ⟨3,17,9⟩) case3Inverse964) (
  Nat.add (scale (mul3 a b c ⟨1,19,9⟩) case3Inverse965) (
  Nat.add (scale (mul3 a b c ⟨1,1,10⟩) case3Inverse966) (
  Nat.add (scale (mul3 a b c ⟨3,1,10⟩) case3Inverse967) (
  Nat.add (scale (mul3 a b c ⟨5,1,10⟩) case3Inverse968) (
  Nat.add (scale (mul3 a b c ⟨7,1,10⟩) case3Inverse969) (
  Nat.add (scale (mul3 a b c ⟨9,1,10⟩) case3Inverse970) (
  Nat.add (scale (mul3 a b c ⟨11,1,10⟩) case3Inverse971) (
  Nat.add (scale (mul3 a b c ⟨13,1,10⟩) case3Inverse972) (
  Nat.add (scale (mul3 a b c ⟨15,1,10⟩) case3Inverse973) (
  Nat.add (scale (mul3 a b c ⟨17,1,10⟩) case3Inverse974) (
  Nat.add (scale (mul3 a b c ⟨19,1,10⟩) case3Inverse975) (
  Nat.add (scale (mul3 a b c ⟨21,1,10⟩) case3Inverse976) (
  Nat.add (scale (mul3 a b c ⟨23,1,10⟩) case3Inverse977) (
  Nat.add (scale (mul3 a b c ⟨25,1,10⟩) case3Inverse978) (
  Nat.add (scale (mul3 a b c ⟨27,1,10⟩) case3Inverse979) (
  Nat.add (scale (mul3 a b c ⟨29,1,10⟩) case3Inverse980) (
  Nat.add (scale (mul3 a b c ⟨1,3,10⟩) case3Inverse981) (
  Nat.add (scale (mul3 a b c ⟨3,3,10⟩) case3Inverse982) (
  Nat.add (scale (mul3 a b c ⟨5,3,10⟩) case3Inverse983) (
  Nat.add (scale (mul3 a b c ⟨7,3,10⟩) case3Inverse984) (
  Nat.add (scale (mul3 a b c ⟨9,3,10⟩) case3Inverse985) (
  Nat.add (scale (mul3 a b c ⟨11,3,10⟩) case3Inverse986) (
  Nat.add (scale (mul3 a b c ⟨13,3,10⟩) case3Inverse987) (
  Nat.add (scale (mul3 a b c ⟨15,3,10⟩) case3Inverse988) (
  Nat.add (scale (mul3 a b c ⟨17,3,10⟩) case3Inverse989) (
  Nat.add (scale (mul3 a b c ⟨19,3,10⟩) case3Inverse990) (
  Nat.add (scale (mul3 a b c ⟨21,3,10⟩) case3Inverse991) (
  Nat.add (scale (mul3 a b c ⟨23,3,10⟩) case3Inverse992) (
  Nat.add (scale (mul3 a b c ⟨25,3,10⟩) case3Inverse993) (
  Nat.add (scale (mul3 a b c ⟨1,5,10⟩) case3Inverse994) (
  Nat.add (scale (mul3 a b c ⟨3,5,10⟩) case3Inverse995) (
  Nat.add (scale (mul3 a b c ⟨5,5,10⟩) case3Inverse996) (
  Nat.add (scale (mul3 a b c ⟨7,5,10⟩) case3Inverse997) (
  Nat.add (scale (mul3 a b c ⟨9,5,10⟩) case3Inverse998) (
  Nat.add (scale (mul3 a b c ⟨11,5,10⟩) case3Inverse999) (
  Nat.add (scale (mul3 a b c ⟨13,5,10⟩) case3Inverse1000) (
  Nat.add (scale (mul3 a b c ⟨15,5,10⟩) case3Inverse1001) (
  Nat.add (scale (mul3 a b c ⟨17,5,10⟩) case3Inverse1002) (
  Nat.add (scale (mul3 a b c ⟨19,5,10⟩) case3Inverse1003) (
  Nat.add (scale (mul3 a b c ⟨21,5,10⟩) case3Inverse1004) (
  Nat.add (scale (mul3 a b c ⟨23,5,10⟩) case3Inverse1005) (
  Nat.add (scale (mul3 a b c ⟨1,7,10⟩) case3Inverse1006) (
  Nat.add (scale (mul3 a b c ⟨3,7,10⟩) case3Inverse1007) (
    case3Dot1008 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot912 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨25,3,9⟩) case3Inverse912) (
  Nat.add (scale (mul3 a b c ⟨27,3,9⟩) case3Inverse913) (
  Nat.add (scale (mul3 a b c ⟨1,5,9⟩) case3Inverse914) (
  Nat.add (scale (mul3 a b c ⟨3,5,9⟩) case3Inverse915) (
  Nat.add (scale (mul3 a b c ⟨5,5,9⟩) case3Inverse916) (
  Nat.add (scale (mul3 a b c ⟨7,5,9⟩) case3Inverse917) (
  Nat.add (scale (mul3 a b c ⟨9,5,9⟩) case3Inverse918) (
  Nat.add (scale (mul3 a b c ⟨11,5,9⟩) case3Inverse919) (
  Nat.add (scale (mul3 a b c ⟨13,5,9⟩) case3Inverse920) (
  Nat.add (scale (mul3 a b c ⟨15,5,9⟩) case3Inverse921) (
  Nat.add (scale (mul3 a b c ⟨17,5,9⟩) case3Inverse922) (
  Nat.add (scale (mul3 a b c ⟨19,5,9⟩) case3Inverse923) (
  Nat.add (scale (mul3 a b c ⟨21,5,9⟩) case3Inverse924) (
  Nat.add (scale (mul3 a b c ⟨23,5,9⟩) case3Inverse925) (
  Nat.add (scale (mul3 a b c ⟨1,7,9⟩) case3Inverse926) (
  Nat.add (scale (mul3 a b c ⟨3,7,9⟩) case3Inverse927) (
  Nat.add (scale (mul3 a b c ⟨5,7,9⟩) case3Inverse928) (
  Nat.add (scale (mul3 a b c ⟨7,7,9⟩) case3Inverse929) (
  Nat.add (scale (mul3 a b c ⟨9,7,9⟩) case3Inverse930) (
  Nat.add (scale (mul3 a b c ⟨11,7,9⟩) case3Inverse931) (
  Nat.add (scale (mul3 a b c ⟨13,7,9⟩) case3Inverse932) (
  Nat.add (scale (mul3 a b c ⟨15,7,9⟩) case3Inverse933) (
  Nat.add (scale (mul3 a b c ⟨17,7,9⟩) case3Inverse934) (
  Nat.add (scale (mul3 a b c ⟨19,7,9⟩) case3Inverse935) (
  Nat.add (scale (mul3 a b c ⟨21,7,9⟩) case3Inverse936) (
  Nat.add (scale (mul3 a b c ⟨1,9,9⟩) case3Inverse937) (
  Nat.add (scale (mul3 a b c ⟨3,9,9⟩) case3Inverse938) (
  Nat.add (scale (mul3 a b c ⟨5,9,9⟩) case3Inverse939) (
  Nat.add (scale (mul3 a b c ⟨7,9,9⟩) case3Inverse940) (
  Nat.add (scale (mul3 a b c ⟨9,9,9⟩) case3Inverse941) (
  Nat.add (scale (mul3 a b c ⟨11,9,9⟩) case3Inverse942) (
  Nat.add (scale (mul3 a b c ⟨13,9,9⟩) case3Inverse943) (
  Nat.add (scale (mul3 a b c ⟨15,9,9⟩) case3Inverse944) (
  Nat.add (scale (mul3 a b c ⟨17,9,9⟩) case3Inverse945) (
  Nat.add (scale (mul3 a b c ⟨1,11,9⟩) case3Inverse946) (
  Nat.add (scale (mul3 a b c ⟨3,11,9⟩) case3Inverse947) (
  Nat.add (scale (mul3 a b c ⟨5,11,9⟩) case3Inverse948) (
  Nat.add (scale (mul3 a b c ⟨7,11,9⟩) case3Inverse949) (
  Nat.add (scale (mul3 a b c ⟨9,11,9⟩) case3Inverse950) (
  Nat.add (scale (mul3 a b c ⟨11,11,9⟩) case3Inverse951) (
  Nat.add (scale (mul3 a b c ⟨13,11,9⟩) case3Inverse952) (
  Nat.add (scale (mul3 a b c ⟨1,13,9⟩) case3Inverse953) (
  Nat.add (scale (mul3 a b c ⟨3,13,9⟩) case3Inverse954) (
  Nat.add (scale (mul3 a b c ⟨5,13,9⟩) case3Inverse955) (
  Nat.add (scale (mul3 a b c ⟨7,13,9⟩) case3Inverse956) (
  Nat.add (scale (mul3 a b c ⟨9,13,9⟩) case3Inverse957) (
  Nat.add (scale (mul3 a b c ⟨11,13,9⟩) case3Inverse958) (
  Nat.add (scale (mul3 a b c ⟨1,15,9⟩) case3Inverse959) (
    case3Dot960 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot864 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨3,11,8⟩) case3Inverse864) (
  Nat.add (scale (mul3 a b c ⟨5,11,8⟩) case3Inverse865) (
  Nat.add (scale (mul3 a b c ⟨7,11,8⟩) case3Inverse866) (
  Nat.add (scale (mul3 a b c ⟨9,11,8⟩) case3Inverse867) (
  Nat.add (scale (mul3 a b c ⟨11,11,8⟩) case3Inverse868) (
  Nat.add (scale (mul3 a b c ⟨13,11,8⟩) case3Inverse869) (
  Nat.add (scale (mul3 a b c ⟨15,11,8⟩) case3Inverse870) (
  Nat.add (scale (mul3 a b c ⟨1,13,8⟩) case3Inverse871) (
  Nat.add (scale (mul3 a b c ⟨3,13,8⟩) case3Inverse872) (
  Nat.add (scale (mul3 a b c ⟨5,13,8⟩) case3Inverse873) (
  Nat.add (scale (mul3 a b c ⟨7,13,8⟩) case3Inverse874) (
  Nat.add (scale (mul3 a b c ⟨9,13,8⟩) case3Inverse875) (
  Nat.add (scale (mul3 a b c ⟨11,13,8⟩) case3Inverse876) (
  Nat.add (scale (mul3 a b c ⟨1,15,8⟩) case3Inverse877) (
  Nat.add (scale (mul3 a b c ⟨3,15,8⟩) case3Inverse878) (
  Nat.add (scale (mul3 a b c ⟨5,15,8⟩) case3Inverse879) (
  Nat.add (scale (mul3 a b c ⟨7,15,8⟩) case3Inverse880) (
  Nat.add (scale (mul3 a b c ⟨1,17,8⟩) case3Inverse881) (
  Nat.add (scale (mul3 a b c ⟨3,17,8⟩) case3Inverse882) (
  Nat.add (scale (mul3 a b c ⟨5,17,8⟩) case3Inverse883) (
  Nat.add (scale (mul3 a b c ⟨1,19,8⟩) case3Inverse884) (
  Nat.add (scale (mul3 a b c ⟨1,1,9⟩) case3Inverse885) (
  Nat.add (scale (mul3 a b c ⟨3,1,9⟩) case3Inverse886) (
  Nat.add (scale (mul3 a b c ⟨5,1,9⟩) case3Inverse887) (
  Nat.add (scale (mul3 a b c ⟨7,1,9⟩) case3Inverse888) (
  Nat.add (scale (mul3 a b c ⟨9,1,9⟩) case3Inverse889) (
  Nat.add (scale (mul3 a b c ⟨11,1,9⟩) case3Inverse890) (
  Nat.add (scale (mul3 a b c ⟨13,1,9⟩) case3Inverse891) (
  Nat.add (scale (mul3 a b c ⟨15,1,9⟩) case3Inverse892) (
  Nat.add (scale (mul3 a b c ⟨17,1,9⟩) case3Inverse893) (
  Nat.add (scale (mul3 a b c ⟨19,1,9⟩) case3Inverse894) (
  Nat.add (scale (mul3 a b c ⟨21,1,9⟩) case3Inverse895) (
  Nat.add (scale (mul3 a b c ⟨23,1,9⟩) case3Inverse896) (
  Nat.add (scale (mul3 a b c ⟨25,1,9⟩) case3Inverse897) (
  Nat.add (scale (mul3 a b c ⟨27,1,9⟩) case3Inverse898) (
  Nat.add (scale (mul3 a b c ⟨29,1,9⟩) case3Inverse899) (
  Nat.add (scale (mul3 a b c ⟨1,3,9⟩) case3Inverse900) (
  Nat.add (scale (mul3 a b c ⟨3,3,9⟩) case3Inverse901) (
  Nat.add (scale (mul3 a b c ⟨5,3,9⟩) case3Inverse902) (
  Nat.add (scale (mul3 a b c ⟨7,3,9⟩) case3Inverse903) (
  Nat.add (scale (mul3 a b c ⟨9,3,9⟩) case3Inverse904) (
  Nat.add (scale (mul3 a b c ⟨11,3,9⟩) case3Inverse905) (
  Nat.add (scale (mul3 a b c ⟨13,3,9⟩) case3Inverse906) (
  Nat.add (scale (mul3 a b c ⟨15,3,9⟩) case3Inverse907) (
  Nat.add (scale (mul3 a b c ⟨17,3,9⟩) case3Inverse908) (
  Nat.add (scale (mul3 a b c ⟨19,3,9⟩) case3Inverse909) (
  Nat.add (scale (mul3 a b c ⟨21,3,9⟩) case3Inverse910) (
  Nat.add (scale (mul3 a b c ⟨23,3,9⟩) case3Inverse911) (
    case3Dot912 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot816 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨1,3,8⟩) case3Inverse816) (
  Nat.add (scale (mul3 a b c ⟨3,3,8⟩) case3Inverse817) (
  Nat.add (scale (mul3 a b c ⟨5,3,8⟩) case3Inverse818) (
  Nat.add (scale (mul3 a b c ⟨7,3,8⟩) case3Inverse819) (
  Nat.add (scale (mul3 a b c ⟨9,3,8⟩) case3Inverse820) (
  Nat.add (scale (mul3 a b c ⟨11,3,8⟩) case3Inverse821) (
  Nat.add (scale (mul3 a b c ⟨13,3,8⟩) case3Inverse822) (
  Nat.add (scale (mul3 a b c ⟨15,3,8⟩) case3Inverse823) (
  Nat.add (scale (mul3 a b c ⟨17,3,8⟩) case3Inverse824) (
  Nat.add (scale (mul3 a b c ⟨19,3,8⟩) case3Inverse825) (
  Nat.add (scale (mul3 a b c ⟨21,3,8⟩) case3Inverse826) (
  Nat.add (scale (mul3 a b c ⟨23,3,8⟩) case3Inverse827) (
  Nat.add (scale (mul3 a b c ⟨25,3,8⟩) case3Inverse828) (
  Nat.add (scale (mul3 a b c ⟨27,3,8⟩) case3Inverse829) (
  Nat.add (scale (mul3 a b c ⟨1,5,8⟩) case3Inverse830) (
  Nat.add (scale (mul3 a b c ⟨3,5,8⟩) case3Inverse831) (
  Nat.add (scale (mul3 a b c ⟨5,5,8⟩) case3Inverse832) (
  Nat.add (scale (mul3 a b c ⟨7,5,8⟩) case3Inverse833) (
  Nat.add (scale (mul3 a b c ⟨9,5,8⟩) case3Inverse834) (
  Nat.add (scale (mul3 a b c ⟨11,5,8⟩) case3Inverse835) (
  Nat.add (scale (mul3 a b c ⟨13,5,8⟩) case3Inverse836) (
  Nat.add (scale (mul3 a b c ⟨15,5,8⟩) case3Inverse837) (
  Nat.add (scale (mul3 a b c ⟨17,5,8⟩) case3Inverse838) (
  Nat.add (scale (mul3 a b c ⟨19,5,8⟩) case3Inverse839) (
  Nat.add (scale (mul3 a b c ⟨21,5,8⟩) case3Inverse840) (
  Nat.add (scale (mul3 a b c ⟨23,5,8⟩) case3Inverse841) (
  Nat.add (scale (mul3 a b c ⟨25,5,8⟩) case3Inverse842) (
  Nat.add (scale (mul3 a b c ⟨1,7,8⟩) case3Inverse843) (
  Nat.add (scale (mul3 a b c ⟨3,7,8⟩) case3Inverse844) (
  Nat.add (scale (mul3 a b c ⟨5,7,8⟩) case3Inverse845) (
  Nat.add (scale (mul3 a b c ⟨7,7,8⟩) case3Inverse846) (
  Nat.add (scale (mul3 a b c ⟨9,7,8⟩) case3Inverse847) (
  Nat.add (scale (mul3 a b c ⟨11,7,8⟩) case3Inverse848) (
  Nat.add (scale (mul3 a b c ⟨13,7,8⟩) case3Inverse849) (
  Nat.add (scale (mul3 a b c ⟨15,7,8⟩) case3Inverse850) (
  Nat.add (scale (mul3 a b c ⟨17,7,8⟩) case3Inverse851) (
  Nat.add (scale (mul3 a b c ⟨19,7,8⟩) case3Inverse852) (
  Nat.add (scale (mul3 a b c ⟨21,7,8⟩) case3Inverse853) (
  Nat.add (scale (mul3 a b c ⟨1,9,8⟩) case3Inverse854) (
  Nat.add (scale (mul3 a b c ⟨3,9,8⟩) case3Inverse855) (
  Nat.add (scale (mul3 a b c ⟨5,9,8⟩) case3Inverse856) (
  Nat.add (scale (mul3 a b c ⟨7,9,8⟩) case3Inverse857) (
  Nat.add (scale (mul3 a b c ⟨9,9,8⟩) case3Inverse858) (
  Nat.add (scale (mul3 a b c ⟨11,9,8⟩) case3Inverse859) (
  Nat.add (scale (mul3 a b c ⟨13,9,8⟩) case3Inverse860) (
  Nat.add (scale (mul3 a b c ⟨15,9,8⟩) case3Inverse861) (
  Nat.add (scale (mul3 a b c ⟨17,9,8⟩) case3Inverse862) (
  Nat.add (scale (mul3 a b c ⟨1,11,8⟩) case3Inverse863) (
    case3Dot864 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot768 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨3,9,7⟩) case3Inverse768) (
  Nat.add (scale (mul3 a b c ⟨5,9,7⟩) case3Inverse769) (
  Nat.add (scale (mul3 a b c ⟨7,9,7⟩) case3Inverse770) (
  Nat.add (scale (mul3 a b c ⟨9,9,7⟩) case3Inverse771) (
  Nat.add (scale (mul3 a b c ⟨11,9,7⟩) case3Inverse772) (
  Nat.add (scale (mul3 a b c ⟨13,9,7⟩) case3Inverse773) (
  Nat.add (scale (mul3 a b c ⟨15,9,7⟩) case3Inverse774) (
  Nat.add (scale (mul3 a b c ⟨17,9,7⟩) case3Inverse775) (
  Nat.add (scale (mul3 a b c ⟨19,9,7⟩) case3Inverse776) (
  Nat.add (scale (mul3 a b c ⟨1,11,7⟩) case3Inverse777) (
  Nat.add (scale (mul3 a b c ⟨3,11,7⟩) case3Inverse778) (
  Nat.add (scale (mul3 a b c ⟨5,11,7⟩) case3Inverse779) (
  Nat.add (scale (mul3 a b c ⟨7,11,7⟩) case3Inverse780) (
  Nat.add (scale (mul3 a b c ⟨9,11,7⟩) case3Inverse781) (
  Nat.add (scale (mul3 a b c ⟨11,11,7⟩) case3Inverse782) (
  Nat.add (scale (mul3 a b c ⟨13,11,7⟩) case3Inverse783) (
  Nat.add (scale (mul3 a b c ⟨15,11,7⟩) case3Inverse784) (
  Nat.add (scale (mul3 a b c ⟨1,13,7⟩) case3Inverse785) (
  Nat.add (scale (mul3 a b c ⟨3,13,7⟩) case3Inverse786) (
  Nat.add (scale (mul3 a b c ⟨5,13,7⟩) case3Inverse787) (
  Nat.add (scale (mul3 a b c ⟨7,13,7⟩) case3Inverse788) (
  Nat.add (scale (mul3 a b c ⟨9,13,7⟩) case3Inverse789) (
  Nat.add (scale (mul3 a b c ⟨11,13,7⟩) case3Inverse790) (
  Nat.add (scale (mul3 a b c ⟨1,15,7⟩) case3Inverse791) (
  Nat.add (scale (mul3 a b c ⟨3,15,7⟩) case3Inverse792) (
  Nat.add (scale (mul3 a b c ⟨5,15,7⟩) case3Inverse793) (
  Nat.add (scale (mul3 a b c ⟨7,15,7⟩) case3Inverse794) (
  Nat.add (scale (mul3 a b c ⟨9,15,7⟩) case3Inverse795) (
  Nat.add (scale (mul3 a b c ⟨1,17,7⟩) case3Inverse796) (
  Nat.add (scale (mul3 a b c ⟨3,17,7⟩) case3Inverse797) (
  Nat.add (scale (mul3 a b c ⟨5,17,7⟩) case3Inverse798) (
  Nat.add (scale (mul3 a b c ⟨1,19,7⟩) case3Inverse799) (
  Nat.add (scale (mul3 a b c ⟨1,1,8⟩) case3Inverse800) (
  Nat.add (scale (mul3 a b c ⟨3,1,8⟩) case3Inverse801) (
  Nat.add (scale (mul3 a b c ⟨5,1,8⟩) case3Inverse802) (
  Nat.add (scale (mul3 a b c ⟨7,1,8⟩) case3Inverse803) (
  Nat.add (scale (mul3 a b c ⟨9,1,8⟩) case3Inverse804) (
  Nat.add (scale (mul3 a b c ⟨11,1,8⟩) case3Inverse805) (
  Nat.add (scale (mul3 a b c ⟨13,1,8⟩) case3Inverse806) (
  Nat.add (scale (mul3 a b c ⟨15,1,8⟩) case3Inverse807) (
  Nat.add (scale (mul3 a b c ⟨17,1,8⟩) case3Inverse808) (
  Nat.add (scale (mul3 a b c ⟨19,1,8⟩) case3Inverse809) (
  Nat.add (scale (mul3 a b c ⟨21,1,8⟩) case3Inverse810) (
  Nat.add (scale (mul3 a b c ⟨23,1,8⟩) case3Inverse811) (
  Nat.add (scale (mul3 a b c ⟨25,1,8⟩) case3Inverse812) (
  Nat.add (scale (mul3 a b c ⟨27,1,8⟩) case3Inverse813) (
  Nat.add (scale (mul3 a b c ⟨29,1,8⟩) case3Inverse814) (
  Nat.add (scale (mul3 a b c ⟨31,1,8⟩) case3Inverse815) (
    case3Dot816 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot720 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨17,1,7⟩) case3Inverse720) (
  Nat.add (scale (mul3 a b c ⟨19,1,7⟩) case3Inverse721) (
  Nat.add (scale (mul3 a b c ⟨21,1,7⟩) case3Inverse722) (
  Nat.add (scale (mul3 a b c ⟨23,1,7⟩) case3Inverse723) (
  Nat.add (scale (mul3 a b c ⟨25,1,7⟩) case3Inverse724) (
  Nat.add (scale (mul3 a b c ⟨27,1,7⟩) case3Inverse725) (
  Nat.add (scale (mul3 a b c ⟨29,1,7⟩) case3Inverse726) (
  Nat.add (scale (mul3 a b c ⟨31,1,7⟩) case3Inverse727) (
  Nat.add (scale (mul3 a b c ⟨1,3,7⟩) case3Inverse728) (
  Nat.add (scale (mul3 a b c ⟨3,3,7⟩) case3Inverse729) (
  Nat.add (scale (mul3 a b c ⟨5,3,7⟩) case3Inverse730) (
  Nat.add (scale (mul3 a b c ⟨7,3,7⟩) case3Inverse731) (
  Nat.add (scale (mul3 a b c ⟨9,3,7⟩) case3Inverse732) (
  Nat.add (scale (mul3 a b c ⟨11,3,7⟩) case3Inverse733) (
  Nat.add (scale (mul3 a b c ⟨13,3,7⟩) case3Inverse734) (
  Nat.add (scale (mul3 a b c ⟨15,3,7⟩) case3Inverse735) (
  Nat.add (scale (mul3 a b c ⟨17,3,7⟩) case3Inverse736) (
  Nat.add (scale (mul3 a b c ⟨19,3,7⟩) case3Inverse737) (
  Nat.add (scale (mul3 a b c ⟨21,3,7⟩) case3Inverse738) (
  Nat.add (scale (mul3 a b c ⟨23,3,7⟩) case3Inverse739) (
  Nat.add (scale (mul3 a b c ⟨25,3,7⟩) case3Inverse740) (
  Nat.add (scale (mul3 a b c ⟨27,3,7⟩) case3Inverse741) (
  Nat.add (scale (mul3 a b c ⟨29,3,7⟩) case3Inverse742) (
  Nat.add (scale (mul3 a b c ⟨1,5,7⟩) case3Inverse743) (
  Nat.add (scale (mul3 a b c ⟨3,5,7⟩) case3Inverse744) (
  Nat.add (scale (mul3 a b c ⟨5,5,7⟩) case3Inverse745) (
  Nat.add (scale (mul3 a b c ⟨7,5,7⟩) case3Inverse746) (
  Nat.add (scale (mul3 a b c ⟨9,5,7⟩) case3Inverse747) (
  Nat.add (scale (mul3 a b c ⟨11,5,7⟩) case3Inverse748) (
  Nat.add (scale (mul3 a b c ⟨13,5,7⟩) case3Inverse749) (
  Nat.add (scale (mul3 a b c ⟨15,5,7⟩) case3Inverse750) (
  Nat.add (scale (mul3 a b c ⟨17,5,7⟩) case3Inverse751) (
  Nat.add (scale (mul3 a b c ⟨19,5,7⟩) case3Inverse752) (
  Nat.add (scale (mul3 a b c ⟨21,5,7⟩) case3Inverse753) (
  Nat.add (scale (mul3 a b c ⟨23,5,7⟩) case3Inverse754) (
  Nat.add (scale (mul3 a b c ⟨25,5,7⟩) case3Inverse755) (
  Nat.add (scale (mul3 a b c ⟨1,7,7⟩) case3Inverse756) (
  Nat.add (scale (mul3 a b c ⟨3,7,7⟩) case3Inverse757) (
  Nat.add (scale (mul3 a b c ⟨5,7,7⟩) case3Inverse758) (
  Nat.add (scale (mul3 a b c ⟨7,7,7⟩) case3Inverse759) (
  Nat.add (scale (mul3 a b c ⟨9,7,7⟩) case3Inverse760) (
  Nat.add (scale (mul3 a b c ⟨11,7,7⟩) case3Inverse761) (
  Nat.add (scale (mul3 a b c ⟨13,7,7⟩) case3Inverse762) (
  Nat.add (scale (mul3 a b c ⟨15,7,7⟩) case3Inverse763) (
  Nat.add (scale (mul3 a b c ⟨17,7,7⟩) case3Inverse764) (
  Nat.add (scale (mul3 a b c ⟨19,7,7⟩) case3Inverse765) (
  Nat.add (scale (mul3 a b c ⟨21,7,7⟩) case3Inverse766) (
  Nat.add (scale (mul3 a b c ⟨1,9,7⟩) case3Inverse767) (
    case3Dot768 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot672 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨15,7,6⟩) case3Inverse672) (
  Nat.add (scale (mul3 a b c ⟨17,7,6⟩) case3Inverse673) (
  Nat.add (scale (mul3 a b c ⟨19,7,6⟩) case3Inverse674) (
  Nat.add (scale (mul3 a b c ⟨21,7,6⟩) case3Inverse675) (
  Nat.add (scale (mul3 a b c ⟨23,7,6⟩) case3Inverse676) (
  Nat.add (scale (mul3 a b c ⟨1,9,6⟩) case3Inverse677) (
  Nat.add (scale (mul3 a b c ⟨3,9,6⟩) case3Inverse678) (
  Nat.add (scale (mul3 a b c ⟨5,9,6⟩) case3Inverse679) (
  Nat.add (scale (mul3 a b c ⟨7,9,6⟩) case3Inverse680) (
  Nat.add (scale (mul3 a b c ⟨9,9,6⟩) case3Inverse681) (
  Nat.add (scale (mul3 a b c ⟨11,9,6⟩) case3Inverse682) (
  Nat.add (scale (mul3 a b c ⟨13,9,6⟩) case3Inverse683) (
  Nat.add (scale (mul3 a b c ⟨15,9,6⟩) case3Inverse684) (
  Nat.add (scale (mul3 a b c ⟨17,9,6⟩) case3Inverse685) (
  Nat.add (scale (mul3 a b c ⟨19,9,6⟩) case3Inverse686) (
  Nat.add (scale (mul3 a b c ⟨1,11,6⟩) case3Inverse687) (
  Nat.add (scale (mul3 a b c ⟨3,11,6⟩) case3Inverse688) (
  Nat.add (scale (mul3 a b c ⟨5,11,6⟩) case3Inverse689) (
  Nat.add (scale (mul3 a b c ⟨7,11,6⟩) case3Inverse690) (
  Nat.add (scale (mul3 a b c ⟨9,11,6⟩) case3Inverse691) (
  Nat.add (scale (mul3 a b c ⟨11,11,6⟩) case3Inverse692) (
  Nat.add (scale (mul3 a b c ⟨13,11,6⟩) case3Inverse693) (
  Nat.add (scale (mul3 a b c ⟨15,11,6⟩) case3Inverse694) (
  Nat.add (scale (mul3 a b c ⟨1,13,6⟩) case3Inverse695) (
  Nat.add (scale (mul3 a b c ⟨3,13,6⟩) case3Inverse696) (
  Nat.add (scale (mul3 a b c ⟨5,13,6⟩) case3Inverse697) (
  Nat.add (scale (mul3 a b c ⟨7,13,6⟩) case3Inverse698) (
  Nat.add (scale (mul3 a b c ⟨9,13,6⟩) case3Inverse699) (
  Nat.add (scale (mul3 a b c ⟨11,13,6⟩) case3Inverse700) (
  Nat.add (scale (mul3 a b c ⟨13,13,6⟩) case3Inverse701) (
  Nat.add (scale (mul3 a b c ⟨1,15,6⟩) case3Inverse702) (
  Nat.add (scale (mul3 a b c ⟨3,15,6⟩) case3Inverse703) (
  Nat.add (scale (mul3 a b c ⟨5,15,6⟩) case3Inverse704) (
  Nat.add (scale (mul3 a b c ⟨7,15,6⟩) case3Inverse705) (
  Nat.add (scale (mul3 a b c ⟨9,15,6⟩) case3Inverse706) (
  Nat.add (scale (mul3 a b c ⟨1,17,6⟩) case3Inverse707) (
  Nat.add (scale (mul3 a b c ⟨3,17,6⟩) case3Inverse708) (
  Nat.add (scale (mul3 a b c ⟨5,17,6⟩) case3Inverse709) (
  Nat.add (scale (mul3 a b c ⟨1,19,6⟩) case3Inverse710) (
  Nat.add (scale (mul3 a b c ⟨3,19,6⟩) case3Inverse711) (
  Nat.add (scale (mul3 a b c ⟨1,1,7⟩) case3Inverse712) (
  Nat.add (scale (mul3 a b c ⟨3,1,7⟩) case3Inverse713) (
  Nat.add (scale (mul3 a b c ⟨5,1,7⟩) case3Inverse714) (
  Nat.add (scale (mul3 a b c ⟨7,1,7⟩) case3Inverse715) (
  Nat.add (scale (mul3 a b c ⟨9,1,7⟩) case3Inverse716) (
  Nat.add (scale (mul3 a b c ⟨11,1,7⟩) case3Inverse717) (
  Nat.add (scale (mul3 a b c ⟨13,1,7⟩) case3Inverse718) (
  Nat.add (scale (mul3 a b c ⟨15,1,7⟩) case3Inverse719) (
    case3Dot720 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot624 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨9,1,6⟩) case3Inverse624) (
  Nat.add (scale (mul3 a b c ⟨11,1,6⟩) case3Inverse625) (
  Nat.add (scale (mul3 a b c ⟨13,1,6⟩) case3Inverse626) (
  Nat.add (scale (mul3 a b c ⟨15,1,6⟩) case3Inverse627) (
  Nat.add (scale (mul3 a b c ⟨17,1,6⟩) case3Inverse628) (
  Nat.add (scale (mul3 a b c ⟨19,1,6⟩) case3Inverse629) (
  Nat.add (scale (mul3 a b c ⟨21,1,6⟩) case3Inverse630) (
  Nat.add (scale (mul3 a b c ⟨23,1,6⟩) case3Inverse631) (
  Nat.add (scale (mul3 a b c ⟨25,1,6⟩) case3Inverse632) (
  Nat.add (scale (mul3 a b c ⟨27,1,6⟩) case3Inverse633) (
  Nat.add (scale (mul3 a b c ⟨29,1,6⟩) case3Inverse634) (
  Nat.add (scale (mul3 a b c ⟨31,1,6⟩) case3Inverse635) (
  Nat.add (scale (mul3 a b c ⟨33,1,6⟩) case3Inverse636) (
  Nat.add (scale (mul3 a b c ⟨1,3,6⟩) case3Inverse637) (
  Nat.add (scale (mul3 a b c ⟨3,3,6⟩) case3Inverse638) (
  Nat.add (scale (mul3 a b c ⟨5,3,6⟩) case3Inverse639) (
  Nat.add (scale (mul3 a b c ⟨7,3,6⟩) case3Inverse640) (
  Nat.add (scale (mul3 a b c ⟨9,3,6⟩) case3Inverse641) (
  Nat.add (scale (mul3 a b c ⟨11,3,6⟩) case3Inverse642) (
  Nat.add (scale (mul3 a b c ⟨13,3,6⟩) case3Inverse643) (
  Nat.add (scale (mul3 a b c ⟨15,3,6⟩) case3Inverse644) (
  Nat.add (scale (mul3 a b c ⟨17,3,6⟩) case3Inverse645) (
  Nat.add (scale (mul3 a b c ⟨19,3,6⟩) case3Inverse646) (
  Nat.add (scale (mul3 a b c ⟨21,3,6⟩) case3Inverse647) (
  Nat.add (scale (mul3 a b c ⟨23,3,6⟩) case3Inverse648) (
  Nat.add (scale (mul3 a b c ⟨25,3,6⟩) case3Inverse649) (
  Nat.add (scale (mul3 a b c ⟨27,3,6⟩) case3Inverse650) (
  Nat.add (scale (mul3 a b c ⟨29,3,6⟩) case3Inverse651) (
  Nat.add (scale (mul3 a b c ⟨1,5,6⟩) case3Inverse652) (
  Nat.add (scale (mul3 a b c ⟨3,5,6⟩) case3Inverse653) (
  Nat.add (scale (mul3 a b c ⟨5,5,6⟩) case3Inverse654) (
  Nat.add (scale (mul3 a b c ⟨7,5,6⟩) case3Inverse655) (
  Nat.add (scale (mul3 a b c ⟨9,5,6⟩) case3Inverse656) (
  Nat.add (scale (mul3 a b c ⟨11,5,6⟩) case3Inverse657) (
  Nat.add (scale (mul3 a b c ⟨13,5,6⟩) case3Inverse658) (
  Nat.add (scale (mul3 a b c ⟨15,5,6⟩) case3Inverse659) (
  Nat.add (scale (mul3 a b c ⟨17,5,6⟩) case3Inverse660) (
  Nat.add (scale (mul3 a b c ⟨19,5,6⟩) case3Inverse661) (
  Nat.add (scale (mul3 a b c ⟨21,5,6⟩) case3Inverse662) (
  Nat.add (scale (mul3 a b c ⟨23,5,6⟩) case3Inverse663) (
  Nat.add (scale (mul3 a b c ⟨25,5,6⟩) case3Inverse664) (
  Nat.add (scale (mul3 a b c ⟨1,7,6⟩) case3Inverse665) (
  Nat.add (scale (mul3 a b c ⟨3,7,6⟩) case3Inverse666) (
  Nat.add (scale (mul3 a b c ⟨5,7,6⟩) case3Inverse667) (
  Nat.add (scale (mul3 a b c ⟨7,7,6⟩) case3Inverse668) (
  Nat.add (scale (mul3 a b c ⟨9,7,6⟩) case3Inverse669) (
  Nat.add (scale (mul3 a b c ⟨11,7,6⟩) case3Inverse670) (
  Nat.add (scale (mul3 a b c ⟨13,7,6⟩) case3Inverse671) (
    case3Dot672 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot576 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨11,7,5⟩) case3Inverse576) (
  Nat.add (scale (mul3 a b c ⟨13,7,5⟩) case3Inverse577) (
  Nat.add (scale (mul3 a b c ⟨15,7,5⟩) case3Inverse578) (
  Nat.add (scale (mul3 a b c ⟨17,7,5⟩) case3Inverse579) (
  Nat.add (scale (mul3 a b c ⟨19,7,5⟩) case3Inverse580) (
  Nat.add (scale (mul3 a b c ⟨21,7,5⟩) case3Inverse581) (
  Nat.add (scale (mul3 a b c ⟨23,7,5⟩) case3Inverse582) (
  Nat.add (scale (mul3 a b c ⟨1,9,5⟩) case3Inverse583) (
  Nat.add (scale (mul3 a b c ⟨3,9,5⟩) case3Inverse584) (
  Nat.add (scale (mul3 a b c ⟨5,9,5⟩) case3Inverse585) (
  Nat.add (scale (mul3 a b c ⟨7,9,5⟩) case3Inverse586) (
  Nat.add (scale (mul3 a b c ⟨9,9,5⟩) case3Inverse587) (
  Nat.add (scale (mul3 a b c ⟨11,9,5⟩) case3Inverse588) (
  Nat.add (scale (mul3 a b c ⟨13,9,5⟩) case3Inverse589) (
  Nat.add (scale (mul3 a b c ⟨15,9,5⟩) case3Inverse590) (
  Nat.add (scale (mul3 a b c ⟨17,9,5⟩) case3Inverse591) (
  Nat.add (scale (mul3 a b c ⟨19,9,5⟩) case3Inverse592) (
  Nat.add (scale (mul3 a b c ⟨1,11,5⟩) case3Inverse593) (
  Nat.add (scale (mul3 a b c ⟨3,11,5⟩) case3Inverse594) (
  Nat.add (scale (mul3 a b c ⟨5,11,5⟩) case3Inverse595) (
  Nat.add (scale (mul3 a b c ⟨7,11,5⟩) case3Inverse596) (
  Nat.add (scale (mul3 a b c ⟨9,11,5⟩) case3Inverse597) (
  Nat.add (scale (mul3 a b c ⟨11,11,5⟩) case3Inverse598) (
  Nat.add (scale (mul3 a b c ⟨13,11,5⟩) case3Inverse599) (
  Nat.add (scale (mul3 a b c ⟨15,11,5⟩) case3Inverse600) (
  Nat.add (scale (mul3 a b c ⟨17,11,5⟩) case3Inverse601) (
  Nat.add (scale (mul3 a b c ⟨1,13,5⟩) case3Inverse602) (
  Nat.add (scale (mul3 a b c ⟨3,13,5⟩) case3Inverse603) (
  Nat.add (scale (mul3 a b c ⟨5,13,5⟩) case3Inverse604) (
  Nat.add (scale (mul3 a b c ⟨7,13,5⟩) case3Inverse605) (
  Nat.add (scale (mul3 a b c ⟨9,13,5⟩) case3Inverse606) (
  Nat.add (scale (mul3 a b c ⟨11,13,5⟩) case3Inverse607) (
  Nat.add (scale (mul3 a b c ⟨13,13,5⟩) case3Inverse608) (
  Nat.add (scale (mul3 a b c ⟨1,15,5⟩) case3Inverse609) (
  Nat.add (scale (mul3 a b c ⟨3,15,5⟩) case3Inverse610) (
  Nat.add (scale (mul3 a b c ⟨5,15,5⟩) case3Inverse611) (
  Nat.add (scale (mul3 a b c ⟨7,15,5⟩) case3Inverse612) (
  Nat.add (scale (mul3 a b c ⟨9,15,5⟩) case3Inverse613) (
  Nat.add (scale (mul3 a b c ⟨1,17,5⟩) case3Inverse614) (
  Nat.add (scale (mul3 a b c ⟨3,17,5⟩) case3Inverse615) (
  Nat.add (scale (mul3 a b c ⟨5,17,5⟩) case3Inverse616) (
  Nat.add (scale (mul3 a b c ⟨7,17,5⟩) case3Inverse617) (
  Nat.add (scale (mul3 a b c ⟨1,19,5⟩) case3Inverse618) (
  Nat.add (scale (mul3 a b c ⟨3,19,5⟩) case3Inverse619) (
  Nat.add (scale (mul3 a b c ⟨1,1,6⟩) case3Inverse620) (
  Nat.add (scale (mul3 a b c ⟨3,1,6⟩) case3Inverse621) (
  Nat.add (scale (mul3 a b c ⟨5,1,6⟩) case3Inverse622) (
  Nat.add (scale (mul3 a b c ⟨7,1,6⟩) case3Inverse623) (
    case3Dot624 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot528 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨7,1,5⟩) case3Inverse528) (
  Nat.add (scale (mul3 a b c ⟨9,1,5⟩) case3Inverse529) (
  Nat.add (scale (mul3 a b c ⟨11,1,5⟩) case3Inverse530) (
  Nat.add (scale (mul3 a b c ⟨13,1,5⟩) case3Inverse531) (
  Nat.add (scale (mul3 a b c ⟨15,1,5⟩) case3Inverse532) (
  Nat.add (scale (mul3 a b c ⟨17,1,5⟩) case3Inverse533) (
  Nat.add (scale (mul3 a b c ⟨19,1,5⟩) case3Inverse534) (
  Nat.add (scale (mul3 a b c ⟨21,1,5⟩) case3Inverse535) (
  Nat.add (scale (mul3 a b c ⟨23,1,5⟩) case3Inverse536) (
  Nat.add (scale (mul3 a b c ⟨25,1,5⟩) case3Inverse537) (
  Nat.add (scale (mul3 a b c ⟨27,1,5⟩) case3Inverse538) (
  Nat.add (scale (mul3 a b c ⟨29,1,5⟩) case3Inverse539) (
  Nat.add (scale (mul3 a b c ⟨31,1,5⟩) case3Inverse540) (
  Nat.add (scale (mul3 a b c ⟨33,1,5⟩) case3Inverse541) (
  Nat.add (scale (mul3 a b c ⟨1,3,5⟩) case3Inverse542) (
  Nat.add (scale (mul3 a b c ⟨3,3,5⟩) case3Inverse543) (
  Nat.add (scale (mul3 a b c ⟨5,3,5⟩) case3Inverse544) (
  Nat.add (scale (mul3 a b c ⟨7,3,5⟩) case3Inverse545) (
  Nat.add (scale (mul3 a b c ⟨9,3,5⟩) case3Inverse546) (
  Nat.add (scale (mul3 a b c ⟨11,3,5⟩) case3Inverse547) (
  Nat.add (scale (mul3 a b c ⟨13,3,5⟩) case3Inverse548) (
  Nat.add (scale (mul3 a b c ⟨15,3,5⟩) case3Inverse549) (
  Nat.add (scale (mul3 a b c ⟨17,3,5⟩) case3Inverse550) (
  Nat.add (scale (mul3 a b c ⟨19,3,5⟩) case3Inverse551) (
  Nat.add (scale (mul3 a b c ⟨21,3,5⟩) case3Inverse552) (
  Nat.add (scale (mul3 a b c ⟨23,3,5⟩) case3Inverse553) (
  Nat.add (scale (mul3 a b c ⟨25,3,5⟩) case3Inverse554) (
  Nat.add (scale (mul3 a b c ⟨27,3,5⟩) case3Inverse555) (
  Nat.add (scale (mul3 a b c ⟨29,3,5⟩) case3Inverse556) (
  Nat.add (scale (mul3 a b c ⟨1,5,5⟩) case3Inverse557) (
  Nat.add (scale (mul3 a b c ⟨3,5,5⟩) case3Inverse558) (
  Nat.add (scale (mul3 a b c ⟨5,5,5⟩) case3Inverse559) (
  Nat.add (scale (mul3 a b c ⟨7,5,5⟩) case3Inverse560) (
  Nat.add (scale (mul3 a b c ⟨9,5,5⟩) case3Inverse561) (
  Nat.add (scale (mul3 a b c ⟨11,5,5⟩) case3Inverse562) (
  Nat.add (scale (mul3 a b c ⟨13,5,5⟩) case3Inverse563) (
  Nat.add (scale (mul3 a b c ⟨15,5,5⟩) case3Inverse564) (
  Nat.add (scale (mul3 a b c ⟨17,5,5⟩) case3Inverse565) (
  Nat.add (scale (mul3 a b c ⟨19,5,5⟩) case3Inverse566) (
  Nat.add (scale (mul3 a b c ⟨21,5,5⟩) case3Inverse567) (
  Nat.add (scale (mul3 a b c ⟨23,5,5⟩) case3Inverse568) (
  Nat.add (scale (mul3 a b c ⟨25,5,5⟩) case3Inverse569) (
  Nat.add (scale (mul3 a b c ⟨27,5,5⟩) case3Inverse570) (
  Nat.add (scale (mul3 a b c ⟨1,7,5⟩) case3Inverse571) (
  Nat.add (scale (mul3 a b c ⟨3,7,5⟩) case3Inverse572) (
  Nat.add (scale (mul3 a b c ⟨5,7,5⟩) case3Inverse573) (
  Nat.add (scale (mul3 a b c ⟨7,7,5⟩) case3Inverse574) (
  Nat.add (scale (mul3 a b c ⟨9,7,5⟩) case3Inverse575) (
    case3Dot576 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot480 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨13,7,4⟩) case3Inverse480) (
  Nat.add (scale (mul3 a b c ⟨15,7,4⟩) case3Inverse481) (
  Nat.add (scale (mul3 a b c ⟨17,7,4⟩) case3Inverse482) (
  Nat.add (scale (mul3 a b c ⟨19,7,4⟩) case3Inverse483) (
  Nat.add (scale (mul3 a b c ⟨21,7,4⟩) case3Inverse484) (
  Nat.add (scale (mul3 a b c ⟨23,7,4⟩) case3Inverse485) (
  Nat.add (scale (mul3 a b c ⟨1,9,4⟩) case3Inverse486) (
  Nat.add (scale (mul3 a b c ⟨3,9,4⟩) case3Inverse487) (
  Nat.add (scale (mul3 a b c ⟨5,9,4⟩) case3Inverse488) (
  Nat.add (scale (mul3 a b c ⟨7,9,4⟩) case3Inverse489) (
  Nat.add (scale (mul3 a b c ⟨9,9,4⟩) case3Inverse490) (
  Nat.add (scale (mul3 a b c ⟨11,9,4⟩) case3Inverse491) (
  Nat.add (scale (mul3 a b c ⟨13,9,4⟩) case3Inverse492) (
  Nat.add (scale (mul3 a b c ⟨15,9,4⟩) case3Inverse493) (
  Nat.add (scale (mul3 a b c ⟨17,9,4⟩) case3Inverse494) (
  Nat.add (scale (mul3 a b c ⟨19,9,4⟩) case3Inverse495) (
  Nat.add (scale (mul3 a b c ⟨21,9,4⟩) case3Inverse496) (
  Nat.add (scale (mul3 a b c ⟨1,11,4⟩) case3Inverse497) (
  Nat.add (scale (mul3 a b c ⟨3,11,4⟩) case3Inverse498) (
  Nat.add (scale (mul3 a b c ⟨5,11,4⟩) case3Inverse499) (
  Nat.add (scale (mul3 a b c ⟨7,11,4⟩) case3Inverse500) (
  Nat.add (scale (mul3 a b c ⟨9,11,4⟩) case3Inverse501) (
  Nat.add (scale (mul3 a b c ⟨11,11,4⟩) case3Inverse502) (
  Nat.add (scale (mul3 a b c ⟨13,11,4⟩) case3Inverse503) (
  Nat.add (scale (mul3 a b c ⟨15,11,4⟩) case3Inverse504) (
  Nat.add (scale (mul3 a b c ⟨17,11,4⟩) case3Inverse505) (
  Nat.add (scale (mul3 a b c ⟨1,13,4⟩) case3Inverse506) (
  Nat.add (scale (mul3 a b c ⟨3,13,4⟩) case3Inverse507) (
  Nat.add (scale (mul3 a b c ⟨5,13,4⟩) case3Inverse508) (
  Nat.add (scale (mul3 a b c ⟨7,13,4⟩) case3Inverse509) (
  Nat.add (scale (mul3 a b c ⟨9,13,4⟩) case3Inverse510) (
  Nat.add (scale (mul3 a b c ⟨11,13,4⟩) case3Inverse511) (
  Nat.add (scale (mul3 a b c ⟨13,13,4⟩) case3Inverse512) (
  Nat.add (scale (mul3 a b c ⟨1,15,4⟩) case3Inverse513) (
  Nat.add (scale (mul3 a b c ⟨3,15,4⟩) case3Inverse514) (
  Nat.add (scale (mul3 a b c ⟨5,15,4⟩) case3Inverse515) (
  Nat.add (scale (mul3 a b c ⟨7,15,4⟩) case3Inverse516) (
  Nat.add (scale (mul3 a b c ⟨9,15,4⟩) case3Inverse517) (
  Nat.add (scale (mul3 a b c ⟨11,15,4⟩) case3Inverse518) (
  Nat.add (scale (mul3 a b c ⟨1,17,4⟩) case3Inverse519) (
  Nat.add (scale (mul3 a b c ⟨3,17,4⟩) case3Inverse520) (
  Nat.add (scale (mul3 a b c ⟨5,17,4⟩) case3Inverse521) (
  Nat.add (scale (mul3 a b c ⟨7,17,4⟩) case3Inverse522) (
  Nat.add (scale (mul3 a b c ⟨1,19,4⟩) case3Inverse523) (
  Nat.add (scale (mul3 a b c ⟨3,19,4⟩) case3Inverse524) (
  Nat.add (scale (mul3 a b c ⟨1,1,5⟩) case3Inverse525) (
  Nat.add (scale (mul3 a b c ⟨3,1,5⟩) case3Inverse526) (
  Nat.add (scale (mul3 a b c ⟨5,1,5⟩) case3Inverse527) (
    case3Dot528 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot432 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨11,1,4⟩) case3Inverse432) (
  Nat.add (scale (mul3 a b c ⟨13,1,4⟩) case3Inverse433) (
  Nat.add (scale (mul3 a b c ⟨15,1,4⟩) case3Inverse434) (
  Nat.add (scale (mul3 a b c ⟨17,1,4⟩) case3Inverse435) (
  Nat.add (scale (mul3 a b c ⟨19,1,4⟩) case3Inverse436) (
  Nat.add (scale (mul3 a b c ⟨21,1,4⟩) case3Inverse437) (
  Nat.add (scale (mul3 a b c ⟨23,1,4⟩) case3Inverse438) (
  Nat.add (scale (mul3 a b c ⟨25,1,4⟩) case3Inverse439) (
  Nat.add (scale (mul3 a b c ⟨27,1,4⟩) case3Inverse440) (
  Nat.add (scale (mul3 a b c ⟨29,1,4⟩) case3Inverse441) (
  Nat.add (scale (mul3 a b c ⟨31,1,4⟩) case3Inverse442) (
  Nat.add (scale (mul3 a b c ⟨33,1,4⟩) case3Inverse443) (
  Nat.add (scale (mul3 a b c ⟨1,3,4⟩) case3Inverse444) (
  Nat.add (scale (mul3 a b c ⟨3,3,4⟩) case3Inverse445) (
  Nat.add (scale (mul3 a b c ⟨5,3,4⟩) case3Inverse446) (
  Nat.add (scale (mul3 a b c ⟨7,3,4⟩) case3Inverse447) (
  Nat.add (scale (mul3 a b c ⟨9,3,4⟩) case3Inverse448) (
  Nat.add (scale (mul3 a b c ⟨11,3,4⟩) case3Inverse449) (
  Nat.add (scale (mul3 a b c ⟨13,3,4⟩) case3Inverse450) (
  Nat.add (scale (mul3 a b c ⟨15,3,4⟩) case3Inverse451) (
  Nat.add (scale (mul3 a b c ⟨17,3,4⟩) case3Inverse452) (
  Nat.add (scale (mul3 a b c ⟨19,3,4⟩) case3Inverse453) (
  Nat.add (scale (mul3 a b c ⟨21,3,4⟩) case3Inverse454) (
  Nat.add (scale (mul3 a b c ⟨23,3,4⟩) case3Inverse455) (
  Nat.add (scale (mul3 a b c ⟨25,3,4⟩) case3Inverse456) (
  Nat.add (scale (mul3 a b c ⟨27,3,4⟩) case3Inverse457) (
  Nat.add (scale (mul3 a b c ⟨29,3,4⟩) case3Inverse458) (
  Nat.add (scale (mul3 a b c ⟨31,3,4⟩) case3Inverse459) (
  Nat.add (scale (mul3 a b c ⟨1,5,4⟩) case3Inverse460) (
  Nat.add (scale (mul3 a b c ⟨3,5,4⟩) case3Inverse461) (
  Nat.add (scale (mul3 a b c ⟨5,5,4⟩) case3Inverse462) (
  Nat.add (scale (mul3 a b c ⟨7,5,4⟩) case3Inverse463) (
  Nat.add (scale (mul3 a b c ⟨9,5,4⟩) case3Inverse464) (
  Nat.add (scale (mul3 a b c ⟨11,5,4⟩) case3Inverse465) (
  Nat.add (scale (mul3 a b c ⟨13,5,4⟩) case3Inverse466) (
  Nat.add (scale (mul3 a b c ⟨15,5,4⟩) case3Inverse467) (
  Nat.add (scale (mul3 a b c ⟨17,5,4⟩) case3Inverse468) (
  Nat.add (scale (mul3 a b c ⟨19,5,4⟩) case3Inverse469) (
  Nat.add (scale (mul3 a b c ⟨21,5,4⟩) case3Inverse470) (
  Nat.add (scale (mul3 a b c ⟨23,5,4⟩) case3Inverse471) (
  Nat.add (scale (mul3 a b c ⟨25,5,4⟩) case3Inverse472) (
  Nat.add (scale (mul3 a b c ⟨27,5,4⟩) case3Inverse473) (
  Nat.add (scale (mul3 a b c ⟨1,7,4⟩) case3Inverse474) (
  Nat.add (scale (mul3 a b c ⟨3,7,4⟩) case3Inverse475) (
  Nat.add (scale (mul3 a b c ⟨5,7,4⟩) case3Inverse476) (
  Nat.add (scale (mul3 a b c ⟨7,7,4⟩) case3Inverse477) (
  Nat.add (scale (mul3 a b c ⟨9,7,4⟩) case3Inverse478) (
  Nat.add (scale (mul3 a b c ⟨11,7,4⟩) case3Inverse479) (
    case3Dot480 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot384 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨23,7,3⟩) case3Inverse384) (
  Nat.add (scale (mul3 a b c ⟨25,7,3⟩) case3Inverse385) (
  Nat.add (scale (mul3 a b c ⟨1,9,3⟩) case3Inverse386) (
  Nat.add (scale (mul3 a b c ⟨3,9,3⟩) case3Inverse387) (
  Nat.add (scale (mul3 a b c ⟨5,9,3⟩) case3Inverse388) (
  Nat.add (scale (mul3 a b c ⟨7,9,3⟩) case3Inverse389) (
  Nat.add (scale (mul3 a b c ⟨9,9,3⟩) case3Inverse390) (
  Nat.add (scale (mul3 a b c ⟨11,9,3⟩) case3Inverse391) (
  Nat.add (scale (mul3 a b c ⟨13,9,3⟩) case3Inverse392) (
  Nat.add (scale (mul3 a b c ⟨15,9,3⟩) case3Inverse393) (
  Nat.add (scale (mul3 a b c ⟨17,9,3⟩) case3Inverse394) (
  Nat.add (scale (mul3 a b c ⟨19,9,3⟩) case3Inverse395) (
  Nat.add (scale (mul3 a b c ⟨21,9,3⟩) case3Inverse396) (
  Nat.add (scale (mul3 a b c ⟨1,11,3⟩) case3Inverse397) (
  Nat.add (scale (mul3 a b c ⟨3,11,3⟩) case3Inverse398) (
  Nat.add (scale (mul3 a b c ⟨5,11,3⟩) case3Inverse399) (
  Nat.add (scale (mul3 a b c ⟨7,11,3⟩) case3Inverse400) (
  Nat.add (scale (mul3 a b c ⟨9,11,3⟩) case3Inverse401) (
  Nat.add (scale (mul3 a b c ⟨11,11,3⟩) case3Inverse402) (
  Nat.add (scale (mul3 a b c ⟨13,11,3⟩) case3Inverse403) (
  Nat.add (scale (mul3 a b c ⟨15,11,3⟩) case3Inverse404) (
  Nat.add (scale (mul3 a b c ⟨17,11,3⟩) case3Inverse405) (
  Nat.add (scale (mul3 a b c ⟨1,13,3⟩) case3Inverse406) (
  Nat.add (scale (mul3 a b c ⟨3,13,3⟩) case3Inverse407) (
  Nat.add (scale (mul3 a b c ⟨5,13,3⟩) case3Inverse408) (
  Nat.add (scale (mul3 a b c ⟨7,13,3⟩) case3Inverse409) (
  Nat.add (scale (mul3 a b c ⟨9,13,3⟩) case3Inverse410) (
  Nat.add (scale (mul3 a b c ⟨11,13,3⟩) case3Inverse411) (
  Nat.add (scale (mul3 a b c ⟨13,13,3⟩) case3Inverse412) (
  Nat.add (scale (mul3 a b c ⟨15,13,3⟩) case3Inverse413) (
  Nat.add (scale (mul3 a b c ⟨1,15,3⟩) case3Inverse414) (
  Nat.add (scale (mul3 a b c ⟨3,15,3⟩) case3Inverse415) (
  Nat.add (scale (mul3 a b c ⟨5,15,3⟩) case3Inverse416) (
  Nat.add (scale (mul3 a b c ⟨7,15,3⟩) case3Inverse417) (
  Nat.add (scale (mul3 a b c ⟨9,15,3⟩) case3Inverse418) (
  Nat.add (scale (mul3 a b c ⟨11,15,3⟩) case3Inverse419) (
  Nat.add (scale (mul3 a b c ⟨1,17,3⟩) case3Inverse420) (
  Nat.add (scale (mul3 a b c ⟨3,17,3⟩) case3Inverse421) (
  Nat.add (scale (mul3 a b c ⟨5,17,3⟩) case3Inverse422) (
  Nat.add (scale (mul3 a b c ⟨7,17,3⟩) case3Inverse423) (
  Nat.add (scale (mul3 a b c ⟨1,19,3⟩) case3Inverse424) (
  Nat.add (scale (mul3 a b c ⟨3,19,3⟩) case3Inverse425) (
  Nat.add (scale (mul3 a b c ⟨5,19,3⟩) case3Inverse426) (
  Nat.add (scale (mul3 a b c ⟨1,1,4⟩) case3Inverse427) (
  Nat.add (scale (mul3 a b c ⟨3,1,4⟩) case3Inverse428) (
  Nat.add (scale (mul3 a b c ⟨5,1,4⟩) case3Inverse429) (
  Nat.add (scale (mul3 a b c ⟨7,1,4⟩) case3Inverse430) (
  Nat.add (scale (mul3 a b c ⟨9,1,4⟩) case3Inverse431) (
    case3Dot432 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot336 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨23,1,3⟩) case3Inverse336) (
  Nat.add (scale (mul3 a b c ⟨25,1,3⟩) case3Inverse337) (
  Nat.add (scale (mul3 a b c ⟨27,1,3⟩) case3Inverse338) (
  Nat.add (scale (mul3 a b c ⟨29,1,3⟩) case3Inverse339) (
  Nat.add (scale (mul3 a b c ⟨31,1,3⟩) case3Inverse340) (
  Nat.add (scale (mul3 a b c ⟨33,1,3⟩) case3Inverse341) (
  Nat.add (scale (mul3 a b c ⟨35,1,3⟩) case3Inverse342) (
  Nat.add (scale (mul3 a b c ⟨1,3,3⟩) case3Inverse343) (
  Nat.add (scale (mul3 a b c ⟨3,3,3⟩) case3Inverse344) (
  Nat.add (scale (mul3 a b c ⟨5,3,3⟩) case3Inverse345) (
  Nat.add (scale (mul3 a b c ⟨7,3,3⟩) case3Inverse346) (
  Nat.add (scale (mul3 a b c ⟨9,3,3⟩) case3Inverse347) (
  Nat.add (scale (mul3 a b c ⟨11,3,3⟩) case3Inverse348) (
  Nat.add (scale (mul3 a b c ⟨13,3,3⟩) case3Inverse349) (
  Nat.add (scale (mul3 a b c ⟨15,3,3⟩) case3Inverse350) (
  Nat.add (scale (mul3 a b c ⟨17,3,3⟩) case3Inverse351) (
  Nat.add (scale (mul3 a b c ⟨19,3,3⟩) case3Inverse352) (
  Nat.add (scale (mul3 a b c ⟨21,3,3⟩) case3Inverse353) (
  Nat.add (scale (mul3 a b c ⟨23,3,3⟩) case3Inverse354) (
  Nat.add (scale (mul3 a b c ⟨25,3,3⟩) case3Inverse355) (
  Nat.add (scale (mul3 a b c ⟨27,3,3⟩) case3Inverse356) (
  Nat.add (scale (mul3 a b c ⟨29,3,3⟩) case3Inverse357) (
  Nat.add (scale (mul3 a b c ⟨31,3,3⟩) case3Inverse358) (
  Nat.add (scale (mul3 a b c ⟨1,5,3⟩) case3Inverse359) (
  Nat.add (scale (mul3 a b c ⟨3,5,3⟩) case3Inverse360) (
  Nat.add (scale (mul3 a b c ⟨5,5,3⟩) case3Inverse361) (
  Nat.add (scale (mul3 a b c ⟨7,5,3⟩) case3Inverse362) (
  Nat.add (scale (mul3 a b c ⟨9,5,3⟩) case3Inverse363) (
  Nat.add (scale (mul3 a b c ⟨11,5,3⟩) case3Inverse364) (
  Nat.add (scale (mul3 a b c ⟨13,5,3⟩) case3Inverse365) (
  Nat.add (scale (mul3 a b c ⟨15,5,3⟩) case3Inverse366) (
  Nat.add (scale (mul3 a b c ⟨17,5,3⟩) case3Inverse367) (
  Nat.add (scale (mul3 a b c ⟨19,5,3⟩) case3Inverse368) (
  Nat.add (scale (mul3 a b c ⟨21,5,3⟩) case3Inverse369) (
  Nat.add (scale (mul3 a b c ⟨23,5,3⟩) case3Inverse370) (
  Nat.add (scale (mul3 a b c ⟨25,5,3⟩) case3Inverse371) (
  Nat.add (scale (mul3 a b c ⟨27,5,3⟩) case3Inverse372) (
  Nat.add (scale (mul3 a b c ⟨1,7,3⟩) case3Inverse373) (
  Nat.add (scale (mul3 a b c ⟨3,7,3⟩) case3Inverse374) (
  Nat.add (scale (mul3 a b c ⟨5,7,3⟩) case3Inverse375) (
  Nat.add (scale (mul3 a b c ⟨7,7,3⟩) case3Inverse376) (
  Nat.add (scale (mul3 a b c ⟨9,7,3⟩) case3Inverse377) (
  Nat.add (scale (mul3 a b c ⟨11,7,3⟩) case3Inverse378) (
  Nat.add (scale (mul3 a b c ⟨13,7,3⟩) case3Inverse379) (
  Nat.add (scale (mul3 a b c ⟨15,7,3⟩) case3Inverse380) (
  Nat.add (scale (mul3 a b c ⟨17,7,3⟩) case3Inverse381) (
  Nat.add (scale (mul3 a b c ⟨19,7,3⟩) case3Inverse382) (
  Nat.add (scale (mul3 a b c ⟨21,7,3⟩) case3Inverse383) (
    case3Dot384 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot288 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨13,9,2⟩) case3Inverse288) (
  Nat.add (scale (mul3 a b c ⟨15,9,2⟩) case3Inverse289) (
  Nat.add (scale (mul3 a b c ⟨17,9,2⟩) case3Inverse290) (
  Nat.add (scale (mul3 a b c ⟨19,9,2⟩) case3Inverse291) (
  Nat.add (scale (mul3 a b c ⟨21,9,2⟩) case3Inverse292) (
  Nat.add (scale (mul3 a b c ⟨1,11,2⟩) case3Inverse293) (
  Nat.add (scale (mul3 a b c ⟨3,11,2⟩) case3Inverse294) (
  Nat.add (scale (mul3 a b c ⟨5,11,2⟩) case3Inverse295) (
  Nat.add (scale (mul3 a b c ⟨7,11,2⟩) case3Inverse296) (
  Nat.add (scale (mul3 a b c ⟨9,11,2⟩) case3Inverse297) (
  Nat.add (scale (mul3 a b c ⟨11,11,2⟩) case3Inverse298) (
  Nat.add (scale (mul3 a b c ⟨13,11,2⟩) case3Inverse299) (
  Nat.add (scale (mul3 a b c ⟨15,11,2⟩) case3Inverse300) (
  Nat.add (scale (mul3 a b c ⟨17,11,2⟩) case3Inverse301) (
  Nat.add (scale (mul3 a b c ⟨19,11,2⟩) case3Inverse302) (
  Nat.add (scale (mul3 a b c ⟨1,13,2⟩) case3Inverse303) (
  Nat.add (scale (mul3 a b c ⟨3,13,2⟩) case3Inverse304) (
  Nat.add (scale (mul3 a b c ⟨5,13,2⟩) case3Inverse305) (
  Nat.add (scale (mul3 a b c ⟨7,13,2⟩) case3Inverse306) (
  Nat.add (scale (mul3 a b c ⟨9,13,2⟩) case3Inverse307) (
  Nat.add (scale (mul3 a b c ⟨11,13,2⟩) case3Inverse308) (
  Nat.add (scale (mul3 a b c ⟨13,13,2⟩) case3Inverse309) (
  Nat.add (scale (mul3 a b c ⟨15,13,2⟩) case3Inverse310) (
  Nat.add (scale (mul3 a b c ⟨1,15,2⟩) case3Inverse311) (
  Nat.add (scale (mul3 a b c ⟨3,15,2⟩) case3Inverse312) (
  Nat.add (scale (mul3 a b c ⟨5,15,2⟩) case3Inverse313) (
  Nat.add (scale (mul3 a b c ⟨7,15,2⟩) case3Inverse314) (
  Nat.add (scale (mul3 a b c ⟨9,15,2⟩) case3Inverse315) (
  Nat.add (scale (mul3 a b c ⟨11,15,2⟩) case3Inverse316) (
  Nat.add (scale (mul3 a b c ⟨1,17,2⟩) case3Inverse317) (
  Nat.add (scale (mul3 a b c ⟨3,17,2⟩) case3Inverse318) (
  Nat.add (scale (mul3 a b c ⟨5,17,2⟩) case3Inverse319) (
  Nat.add (scale (mul3 a b c ⟨7,17,2⟩) case3Inverse320) (
  Nat.add (scale (mul3 a b c ⟨9,17,2⟩) case3Inverse321) (
  Nat.add (scale (mul3 a b c ⟨1,19,2⟩) case3Inverse322) (
  Nat.add (scale (mul3 a b c ⟨3,19,2⟩) case3Inverse323) (
  Nat.add (scale (mul3 a b c ⟨5,19,2⟩) case3Inverse324) (
  Nat.add (scale (mul3 a b c ⟨1,1,3⟩) case3Inverse325) (
  Nat.add (scale (mul3 a b c ⟨3,1,3⟩) case3Inverse326) (
  Nat.add (scale (mul3 a b c ⟨5,1,3⟩) case3Inverse327) (
  Nat.add (scale (mul3 a b c ⟨7,1,3⟩) case3Inverse328) (
  Nat.add (scale (mul3 a b c ⟨9,1,3⟩) case3Inverse329) (
  Nat.add (scale (mul3 a b c ⟨11,1,3⟩) case3Inverse330) (
  Nat.add (scale (mul3 a b c ⟨13,1,3⟩) case3Inverse331) (
  Nat.add (scale (mul3 a b c ⟨15,1,3⟩) case3Inverse332) (
  Nat.add (scale (mul3 a b c ⟨17,1,3⟩) case3Inverse333) (
  Nat.add (scale (mul3 a b c ⟨19,1,3⟩) case3Inverse334) (
  Nat.add (scale (mul3 a b c ⟨21,1,3⟩) case3Inverse335) (
    case3Dot336 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot240 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨5,3,2⟩) case3Inverse240) (
  Nat.add (scale (mul3 a b c ⟨7,3,2⟩) case3Inverse241) (
  Nat.add (scale (mul3 a b c ⟨9,3,2⟩) case3Inverse242) (
  Nat.add (scale (mul3 a b c ⟨11,3,2⟩) case3Inverse243) (
  Nat.add (scale (mul3 a b c ⟨13,3,2⟩) case3Inverse244) (
  Nat.add (scale (mul3 a b c ⟨15,3,2⟩) case3Inverse245) (
  Nat.add (scale (mul3 a b c ⟨17,3,2⟩) case3Inverse246) (
  Nat.add (scale (mul3 a b c ⟨19,3,2⟩) case3Inverse247) (
  Nat.add (scale (mul3 a b c ⟨21,3,2⟩) case3Inverse248) (
  Nat.add (scale (mul3 a b c ⟨23,3,2⟩) case3Inverse249) (
  Nat.add (scale (mul3 a b c ⟨25,3,2⟩) case3Inverse250) (
  Nat.add (scale (mul3 a b c ⟨27,3,2⟩) case3Inverse251) (
  Nat.add (scale (mul3 a b c ⟨29,3,2⟩) case3Inverse252) (
  Nat.add (scale (mul3 a b c ⟨31,3,2⟩) case3Inverse253) (
  Nat.add (scale (mul3 a b c ⟨1,5,2⟩) case3Inverse254) (
  Nat.add (scale (mul3 a b c ⟨3,5,2⟩) case3Inverse255) (
  Nat.add (scale (mul3 a b c ⟨5,5,2⟩) case3Inverse256) (
  Nat.add (scale (mul3 a b c ⟨7,5,2⟩) case3Inverse257) (
  Nat.add (scale (mul3 a b c ⟨9,5,2⟩) case3Inverse258) (
  Nat.add (scale (mul3 a b c ⟨11,5,2⟩) case3Inverse259) (
  Nat.add (scale (mul3 a b c ⟨13,5,2⟩) case3Inverse260) (
  Nat.add (scale (mul3 a b c ⟨15,5,2⟩) case3Inverse261) (
  Nat.add (scale (mul3 a b c ⟨17,5,2⟩) case3Inverse262) (
  Nat.add (scale (mul3 a b c ⟨19,5,2⟩) case3Inverse263) (
  Nat.add (scale (mul3 a b c ⟨21,5,2⟩) case3Inverse264) (
  Nat.add (scale (mul3 a b c ⟨23,5,2⟩) case3Inverse265) (
  Nat.add (scale (mul3 a b c ⟨25,5,2⟩) case3Inverse266) (
  Nat.add (scale (mul3 a b c ⟨27,5,2⟩) case3Inverse267) (
  Nat.add (scale (mul3 a b c ⟨29,5,2⟩) case3Inverse268) (
  Nat.add (scale (mul3 a b c ⟨1,7,2⟩) case3Inverse269) (
  Nat.add (scale (mul3 a b c ⟨3,7,2⟩) case3Inverse270) (
  Nat.add (scale (mul3 a b c ⟨5,7,2⟩) case3Inverse271) (
  Nat.add (scale (mul3 a b c ⟨7,7,2⟩) case3Inverse272) (
  Nat.add (scale (mul3 a b c ⟨9,7,2⟩) case3Inverse273) (
  Nat.add (scale (mul3 a b c ⟨11,7,2⟩) case3Inverse274) (
  Nat.add (scale (mul3 a b c ⟨13,7,2⟩) case3Inverse275) (
  Nat.add (scale (mul3 a b c ⟨15,7,2⟩) case3Inverse276) (
  Nat.add (scale (mul3 a b c ⟨17,7,2⟩) case3Inverse277) (
  Nat.add (scale (mul3 a b c ⟨19,7,2⟩) case3Inverse278) (
  Nat.add (scale (mul3 a b c ⟨21,7,2⟩) case3Inverse279) (
  Nat.add (scale (mul3 a b c ⟨23,7,2⟩) case3Inverse280) (
  Nat.add (scale (mul3 a b c ⟨25,7,2⟩) case3Inverse281) (
  Nat.add (scale (mul3 a b c ⟨1,9,2⟩) case3Inverse282) (
  Nat.add (scale (mul3 a b c ⟨3,9,2⟩) case3Inverse283) (
  Nat.add (scale (mul3 a b c ⟨5,9,2⟩) case3Inverse284) (
  Nat.add (scale (mul3 a b c ⟨7,9,2⟩) case3Inverse285) (
  Nat.add (scale (mul3 a b c ⟨9,9,2⟩) case3Inverse286) (
  Nat.add (scale (mul3 a b c ⟨11,9,2⟩) case3Inverse287) (
    case3Dot288 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot192 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨11,11,1⟩) case3Inverse192) (
  Nat.add (scale (mul3 a b c ⟨13,11,1⟩) case3Inverse193) (
  Nat.add (scale (mul3 a b c ⟨15,11,1⟩) case3Inverse194) (
  Nat.add (scale (mul3 a b c ⟨17,11,1⟩) case3Inverse195) (
  Nat.add (scale (mul3 a b c ⟨19,11,1⟩) case3Inverse196) (
  Nat.add (scale (mul3 a b c ⟨1,13,1⟩) case3Inverse197) (
  Nat.add (scale (mul3 a b c ⟨3,13,1⟩) case3Inverse198) (
  Nat.add (scale (mul3 a b c ⟨5,13,1⟩) case3Inverse199) (
  Nat.add (scale (mul3 a b c ⟨7,13,1⟩) case3Inverse200) (
  Nat.add (scale (mul3 a b c ⟨9,13,1⟩) case3Inverse201) (
  Nat.add (scale (mul3 a b c ⟨11,13,1⟩) case3Inverse202) (
  Nat.add (scale (mul3 a b c ⟨13,13,1⟩) case3Inverse203) (
  Nat.add (scale (mul3 a b c ⟨15,13,1⟩) case3Inverse204) (
  Nat.add (scale (mul3 a b c ⟨1,15,1⟩) case3Inverse205) (
  Nat.add (scale (mul3 a b c ⟨3,15,1⟩) case3Inverse206) (
  Nat.add (scale (mul3 a b c ⟨5,15,1⟩) case3Inverse207) (
  Nat.add (scale (mul3 a b c ⟨7,15,1⟩) case3Inverse208) (
  Nat.add (scale (mul3 a b c ⟨9,15,1⟩) case3Inverse209) (
  Nat.add (scale (mul3 a b c ⟨11,15,1⟩) case3Inverse210) (
  Nat.add (scale (mul3 a b c ⟨13,15,1⟩) case3Inverse211) (
  Nat.add (scale (mul3 a b c ⟨1,17,1⟩) case3Inverse212) (
  Nat.add (scale (mul3 a b c ⟨3,17,1⟩) case3Inverse213) (
  Nat.add (scale (mul3 a b c ⟨5,17,1⟩) case3Inverse214) (
  Nat.add (scale (mul3 a b c ⟨7,17,1⟩) case3Inverse215) (
  Nat.add (scale (mul3 a b c ⟨9,17,1⟩) case3Inverse216) (
  Nat.add (scale (mul3 a b c ⟨1,19,1⟩) case3Inverse217) (
  Nat.add (scale (mul3 a b c ⟨3,19,1⟩) case3Inverse218) (
  Nat.add (scale (mul3 a b c ⟨5,19,1⟩) case3Inverse219) (
  Nat.add (scale (mul3 a b c ⟨1,1,2⟩) case3Inverse220) (
  Nat.add (scale (mul3 a b c ⟨3,1,2⟩) case3Inverse221) (
  Nat.add (scale (mul3 a b c ⟨5,1,2⟩) case3Inverse222) (
  Nat.add (scale (mul3 a b c ⟨7,1,2⟩) case3Inverse223) (
  Nat.add (scale (mul3 a b c ⟨9,1,2⟩) case3Inverse224) (
  Nat.add (scale (mul3 a b c ⟨11,1,2⟩) case3Inverse225) (
  Nat.add (scale (mul3 a b c ⟨13,1,2⟩) case3Inverse226) (
  Nat.add (scale (mul3 a b c ⟨15,1,2⟩) case3Inverse227) (
  Nat.add (scale (mul3 a b c ⟨17,1,2⟩) case3Inverse228) (
  Nat.add (scale (mul3 a b c ⟨19,1,2⟩) case3Inverse229) (
  Nat.add (scale (mul3 a b c ⟨21,1,2⟩) case3Inverse230) (
  Nat.add (scale (mul3 a b c ⟨23,1,2⟩) case3Inverse231) (
  Nat.add (scale (mul3 a b c ⟨25,1,2⟩) case3Inverse232) (
  Nat.add (scale (mul3 a b c ⟨27,1,2⟩) case3Inverse233) (
  Nat.add (scale (mul3 a b c ⟨29,1,2⟩) case3Inverse234) (
  Nat.add (scale (mul3 a b c ⟨31,1,2⟩) case3Inverse235) (
  Nat.add (scale (mul3 a b c ⟨33,1,2⟩) case3Inverse236) (
  Nat.add (scale (mul3 a b c ⟨35,1,2⟩) case3Inverse237) (
  Nat.add (scale (mul3 a b c ⟨1,3,2⟩) case3Inverse238) (
  Nat.add (scale (mul3 a b c ⟨3,3,2⟩) case3Inverse239) (
    case3Dot240 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot144 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨29,3,1⟩) case3Inverse144) (
  Nat.add (scale (mul3 a b c ⟨31,3,1⟩) case3Inverse145) (
  Nat.add (scale (mul3 a b c ⟨33,3,1⟩) case3Inverse146) (
  Nat.add (scale (mul3 a b c ⟨1,5,1⟩) case3Inverse147) (
  Nat.add (scale (mul3 a b c ⟨3,5,1⟩) case3Inverse148) (
  Nat.add (scale (mul3 a b c ⟨5,5,1⟩) case3Inverse149) (
  Nat.add (scale (mul3 a b c ⟨7,5,1⟩) case3Inverse150) (
  Nat.add (scale (mul3 a b c ⟨9,5,1⟩) case3Inverse151) (
  Nat.add (scale (mul3 a b c ⟨11,5,1⟩) case3Inverse152) (
  Nat.add (scale (mul3 a b c ⟨13,5,1⟩) case3Inverse153) (
  Nat.add (scale (mul3 a b c ⟨15,5,1⟩) case3Inverse154) (
  Nat.add (scale (mul3 a b c ⟨17,5,1⟩) case3Inverse155) (
  Nat.add (scale (mul3 a b c ⟨19,5,1⟩) case3Inverse156) (
  Nat.add (scale (mul3 a b c ⟨21,5,1⟩) case3Inverse157) (
  Nat.add (scale (mul3 a b c ⟨23,5,1⟩) case3Inverse158) (
  Nat.add (scale (mul3 a b c ⟨25,5,1⟩) case3Inverse159) (
  Nat.add (scale (mul3 a b c ⟨27,5,1⟩) case3Inverse160) (
  Nat.add (scale (mul3 a b c ⟨29,5,1⟩) case3Inverse161) (
  Nat.add (scale (mul3 a b c ⟨1,7,1⟩) case3Inverse162) (
  Nat.add (scale (mul3 a b c ⟨3,7,1⟩) case3Inverse163) (
  Nat.add (scale (mul3 a b c ⟨5,7,1⟩) case3Inverse164) (
  Nat.add (scale (mul3 a b c ⟨7,7,1⟩) case3Inverse165) (
  Nat.add (scale (mul3 a b c ⟨9,7,1⟩) case3Inverse166) (
  Nat.add (scale (mul3 a b c ⟨11,7,1⟩) case3Inverse167) (
  Nat.add (scale (mul3 a b c ⟨13,7,1⟩) case3Inverse168) (
  Nat.add (scale (mul3 a b c ⟨15,7,1⟩) case3Inverse169) (
  Nat.add (scale (mul3 a b c ⟨17,7,1⟩) case3Inverse170) (
  Nat.add (scale (mul3 a b c ⟨19,7,1⟩) case3Inverse171) (
  Nat.add (scale (mul3 a b c ⟨21,7,1⟩) case3Inverse172) (
  Nat.add (scale (mul3 a b c ⟨23,7,1⟩) case3Inverse173) (
  Nat.add (scale (mul3 a b c ⟨25,7,1⟩) case3Inverse174) (
  Nat.add (scale (mul3 a b c ⟨1,9,1⟩) case3Inverse175) (
  Nat.add (scale (mul3 a b c ⟨3,9,1⟩) case3Inverse176) (
  Nat.add (scale (mul3 a b c ⟨5,9,1⟩) case3Inverse177) (
  Nat.add (scale (mul3 a b c ⟨7,9,1⟩) case3Inverse178) (
  Nat.add (scale (mul3 a b c ⟨9,9,1⟩) case3Inverse179) (
  Nat.add (scale (mul3 a b c ⟨11,9,1⟩) case3Inverse180) (
  Nat.add (scale (mul3 a b c ⟨13,9,1⟩) case3Inverse181) (
  Nat.add (scale (mul3 a b c ⟨15,9,1⟩) case3Inverse182) (
  Nat.add (scale (mul3 a b c ⟨17,9,1⟩) case3Inverse183) (
  Nat.add (scale (mul3 a b c ⟨19,9,1⟩) case3Inverse184) (
  Nat.add (scale (mul3 a b c ⟨21,9,1⟩) case3Inverse185) (
  Nat.add (scale (mul3 a b c ⟨23,9,1⟩) case3Inverse186) (
  Nat.add (scale (mul3 a b c ⟨1,11,1⟩) case3Inverse187) (
  Nat.add (scale (mul3 a b c ⟨3,11,1⟩) case3Inverse188) (
  Nat.add (scale (mul3 a b c ⟨5,11,1⟩) case3Inverse189) (
  Nat.add (scale (mul3 a b c ⟨7,11,1⟩) case3Inverse190) (
  Nat.add (scale (mul3 a b c ⟨9,11,1⟩) case3Inverse191) (
    case3Dot192 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot96 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨1,15,0⟩) case3Inverse96) (
  Nat.add (scale (mul3 a b c ⟨3,15,0⟩) case3Inverse97) (
  Nat.add (scale (mul3 a b c ⟨5,15,0⟩) case3Inverse98) (
  Nat.add (scale (mul3 a b c ⟨7,15,0⟩) case3Inverse99) (
  Nat.add (scale (mul3 a b c ⟨9,15,0⟩) case3Inverse100) (
  Nat.add (scale (mul3 a b c ⟨11,15,0⟩) case3Inverse101) (
  Nat.add (scale (mul3 a b c ⟨13,15,0⟩) case3Inverse102) (
  Nat.add (scale (mul3 a b c ⟨1,17,0⟩) case3Inverse103) (
  Nat.add (scale (mul3 a b c ⟨3,17,0⟩) case3Inverse104) (
  Nat.add (scale (mul3 a b c ⟨5,17,0⟩) case3Inverse105) (
  Nat.add (scale (mul3 a b c ⟨7,17,0⟩) case3Inverse106) (
  Nat.add (scale (mul3 a b c ⟨9,17,0⟩) case3Inverse107) (
  Nat.add (scale (mul3 a b c ⟨1,19,0⟩) case3Inverse108) (
  Nat.add (scale (mul3 a b c ⟨3,19,0⟩) case3Inverse109) (
  Nat.add (scale (mul3 a b c ⟨5,19,0⟩) case3Inverse110) (
  Nat.add (scale (mul3 a b c ⟨7,19,0⟩) case3Inverse111) (
  Nat.add (scale (mul3 a b c ⟨1,1,1⟩) case3Inverse112) (
  Nat.add (scale (mul3 a b c ⟨3,1,1⟩) case3Inverse113) (
  Nat.add (scale (mul3 a b c ⟨5,1,1⟩) case3Inverse114) (
  Nat.add (scale (mul3 a b c ⟨7,1,1⟩) case3Inverse115) (
  Nat.add (scale (mul3 a b c ⟨9,1,1⟩) case3Inverse116) (
  Nat.add (scale (mul3 a b c ⟨11,1,1⟩) case3Inverse117) (
  Nat.add (scale (mul3 a b c ⟨13,1,1⟩) case3Inverse118) (
  Nat.add (scale (mul3 a b c ⟨15,1,1⟩) case3Inverse119) (
  Nat.add (scale (mul3 a b c ⟨17,1,1⟩) case3Inverse120) (
  Nat.add (scale (mul3 a b c ⟨19,1,1⟩) case3Inverse121) (
  Nat.add (scale (mul3 a b c ⟨21,1,1⟩) case3Inverse122) (
  Nat.add (scale (mul3 a b c ⟨23,1,1⟩) case3Inverse123) (
  Nat.add (scale (mul3 a b c ⟨25,1,1⟩) case3Inverse124) (
  Nat.add (scale (mul3 a b c ⟨27,1,1⟩) case3Inverse125) (
  Nat.add (scale (mul3 a b c ⟨29,1,1⟩) case3Inverse126) (
  Nat.add (scale (mul3 a b c ⟨31,1,1⟩) case3Inverse127) (
  Nat.add (scale (mul3 a b c ⟨33,1,1⟩) case3Inverse128) (
  Nat.add (scale (mul3 a b c ⟨35,1,1⟩) case3Inverse129) (
  Nat.add (scale (mul3 a b c ⟨1,3,1⟩) case3Inverse130) (
  Nat.add (scale (mul3 a b c ⟨3,3,1⟩) case3Inverse131) (
  Nat.add (scale (mul3 a b c ⟨5,3,1⟩) case3Inverse132) (
  Nat.add (scale (mul3 a b c ⟨7,3,1⟩) case3Inverse133) (
  Nat.add (scale (mul3 a b c ⟨9,3,1⟩) case3Inverse134) (
  Nat.add (scale (mul3 a b c ⟨11,3,1⟩) case3Inverse135) (
  Nat.add (scale (mul3 a b c ⟨13,3,1⟩) case3Inverse136) (
  Nat.add (scale (mul3 a b c ⟨15,3,1⟩) case3Inverse137) (
  Nat.add (scale (mul3 a b c ⟨17,3,1⟩) case3Inverse138) (
  Nat.add (scale (mul3 a b c ⟨19,3,1⟩) case3Inverse139) (
  Nat.add (scale (mul3 a b c ⟨21,3,1⟩) case3Inverse140) (
  Nat.add (scale (mul3 a b c ⟨23,3,1⟩) case3Inverse141) (
  Nat.add (scale (mul3 a b c ⟨25,3,1⟩) case3Inverse142) (
  Nat.add (scale (mul3 a b c ⟨27,3,1⟩) case3Inverse143) (
    case3Dot144 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot48 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨25,5,0⟩) case3Inverse48) (
  Nat.add (scale (mul3 a b c ⟨27,5,0⟩) case3Inverse49) (
  Nat.add (scale (mul3 a b c ⟨29,5,0⟩) case3Inverse50) (
  Nat.add (scale (mul3 a b c ⟨1,7,0⟩) case3Inverse51) (
  Nat.add (scale (mul3 a b c ⟨3,7,0⟩) case3Inverse52) (
  Nat.add (scale (mul3 a b c ⟨5,7,0⟩) case3Inverse53) (
  Nat.add (scale (mul3 a b c ⟨7,7,0⟩) case3Inverse54) (
  Nat.add (scale (mul3 a b c ⟨9,7,0⟩) case3Inverse55) (
  Nat.add (scale (mul3 a b c ⟨11,7,0⟩) case3Inverse56) (
  Nat.add (scale (mul3 a b c ⟨13,7,0⟩) case3Inverse57) (
  Nat.add (scale (mul3 a b c ⟨15,7,0⟩) case3Inverse58) (
  Nat.add (scale (mul3 a b c ⟨17,7,0⟩) case3Inverse59) (
  Nat.add (scale (mul3 a b c ⟨19,7,0⟩) case3Inverse60) (
  Nat.add (scale (mul3 a b c ⟨21,7,0⟩) case3Inverse61) (
  Nat.add (scale (mul3 a b c ⟨23,7,0⟩) case3Inverse62) (
  Nat.add (scale (mul3 a b c ⟨25,7,0⟩) case3Inverse63) (
  Nat.add (scale (mul3 a b c ⟨27,7,0⟩) case3Inverse64) (
  Nat.add (scale (mul3 a b c ⟨1,9,0⟩) case3Inverse65) (
  Nat.add (scale (mul3 a b c ⟨3,9,0⟩) case3Inverse66) (
  Nat.add (scale (mul3 a b c ⟨5,9,0⟩) case3Inverse67) (
  Nat.add (scale (mul3 a b c ⟨7,9,0⟩) case3Inverse68) (
  Nat.add (scale (mul3 a b c ⟨9,9,0⟩) case3Inverse69) (
  Nat.add (scale (mul3 a b c ⟨11,9,0⟩) case3Inverse70) (
  Nat.add (scale (mul3 a b c ⟨13,9,0⟩) case3Inverse71) (
  Nat.add (scale (mul3 a b c ⟨15,9,0⟩) case3Inverse72) (
  Nat.add (scale (mul3 a b c ⟨17,9,0⟩) case3Inverse73) (
  Nat.add (scale (mul3 a b c ⟨19,9,0⟩) case3Inverse74) (
  Nat.add (scale (mul3 a b c ⟨21,9,0⟩) case3Inverse75) (
  Nat.add (scale (mul3 a b c ⟨23,9,0⟩) case3Inverse76) (
  Nat.add (scale (mul3 a b c ⟨1,11,0⟩) case3Inverse77) (
  Nat.add (scale (mul3 a b c ⟨3,11,0⟩) case3Inverse78) (
  Nat.add (scale (mul3 a b c ⟨5,11,0⟩) case3Inverse79) (
  Nat.add (scale (mul3 a b c ⟨7,11,0⟩) case3Inverse80) (
  Nat.add (scale (mul3 a b c ⟨9,11,0⟩) case3Inverse81) (
  Nat.add (scale (mul3 a b c ⟨11,11,0⟩) case3Inverse82) (
  Nat.add (scale (mul3 a b c ⟨13,11,0⟩) case3Inverse83) (
  Nat.add (scale (mul3 a b c ⟨15,11,0⟩) case3Inverse84) (
  Nat.add (scale (mul3 a b c ⟨17,11,0⟩) case3Inverse85) (
  Nat.add (scale (mul3 a b c ⟨19,11,0⟩) case3Inverse86) (
  Nat.add (scale (mul3 a b c ⟨1,13,0⟩) case3Inverse87) (
  Nat.add (scale (mul3 a b c ⟨3,13,0⟩) case3Inverse88) (
  Nat.add (scale (mul3 a b c ⟨5,13,0⟩) case3Inverse89) (
  Nat.add (scale (mul3 a b c ⟨7,13,0⟩) case3Inverse90) (
  Nat.add (scale (mul3 a b c ⟨9,13,0⟩) case3Inverse91) (
  Nat.add (scale (mul3 a b c ⟨11,13,0⟩) case3Inverse92) (
  Nat.add (scale (mul3 a b c ⟨13,13,0⟩) case3Inverse93) (
  Nat.add (scale (mul3 a b c ⟨15,13,0⟩) case3Inverse94) (
  Nat.add (scale (mul3 a b c ⟨17,13,0⟩) case3Inverse95) (
    case3Dot96 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case3Dot0 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨1,1,0⟩) case3Inverse0) (
  Nat.add (scale (mul3 a b c ⟨3,1,0⟩) case3Inverse1) (
  Nat.add (scale (mul3 a b c ⟨5,1,0⟩) case3Inverse2) (
  Nat.add (scale (mul3 a b c ⟨7,1,0⟩) case3Inverse3) (
  Nat.add (scale (mul3 a b c ⟨9,1,0⟩) case3Inverse4) (
  Nat.add (scale (mul3 a b c ⟨11,1,0⟩) case3Inverse5) (
  Nat.add (scale (mul3 a b c ⟨13,1,0⟩) case3Inverse6) (
  Nat.add (scale (mul3 a b c ⟨15,1,0⟩) case3Inverse7) (
  Nat.add (scale (mul3 a b c ⟨17,1,0⟩) case3Inverse8) (
  Nat.add (scale (mul3 a b c ⟨19,1,0⟩) case3Inverse9) (
  Nat.add (scale (mul3 a b c ⟨21,1,0⟩) case3Inverse10) (
  Nat.add (scale (mul3 a b c ⟨23,1,0⟩) case3Inverse11) (
  Nat.add (scale (mul3 a b c ⟨25,1,0⟩) case3Inverse12) (
  Nat.add (scale (mul3 a b c ⟨27,1,0⟩) case3Inverse13) (
  Nat.add (scale (mul3 a b c ⟨29,1,0⟩) case3Inverse14) (
  Nat.add (scale (mul3 a b c ⟨31,1,0⟩) case3Inverse15) (
  Nat.add (scale (mul3 a b c ⟨33,1,0⟩) case3Inverse16) (
  Nat.add (scale (mul3 a b c ⟨35,1,0⟩) case3Inverse17) (
  Nat.add (scale (mul3 a b c ⟨37,1,0⟩) case3Inverse18) (
  Nat.add (scale (mul3 a b c ⟨1,3,0⟩) case3Inverse19) (
  Nat.add (scale (mul3 a b c ⟨3,3,0⟩) case3Inverse20) (
  Nat.add (scale (mul3 a b c ⟨5,3,0⟩) case3Inverse21) (
  Nat.add (scale (mul3 a b c ⟨7,3,0⟩) case3Inverse22) (
  Nat.add (scale (mul3 a b c ⟨9,3,0⟩) case3Inverse23) (
  Nat.add (scale (mul3 a b c ⟨11,3,0⟩) case3Inverse24) (
  Nat.add (scale (mul3 a b c ⟨13,3,0⟩) case3Inverse25) (
  Nat.add (scale (mul3 a b c ⟨15,3,0⟩) case3Inverse26) (
  Nat.add (scale (mul3 a b c ⟨17,3,0⟩) case3Inverse27) (
  Nat.add (scale (mul3 a b c ⟨19,3,0⟩) case3Inverse28) (
  Nat.add (scale (mul3 a b c ⟨21,3,0⟩) case3Inverse29) (
  Nat.add (scale (mul3 a b c ⟨23,3,0⟩) case3Inverse30) (
  Nat.add (scale (mul3 a b c ⟨25,3,0⟩) case3Inverse31) (
  Nat.add (scale (mul3 a b c ⟨27,3,0⟩) case3Inverse32) (
  Nat.add (scale (mul3 a b c ⟨29,3,0⟩) case3Inverse33) (
  Nat.add (scale (mul3 a b c ⟨31,3,0⟩) case3Inverse34) (
  Nat.add (scale (mul3 a b c ⟨33,3,0⟩) case3Inverse35) (
  Nat.add (scale (mul3 a b c ⟨1,5,0⟩) case3Inverse36) (
  Nat.add (scale (mul3 a b c ⟨3,5,0⟩) case3Inverse37) (
  Nat.add (scale (mul3 a b c ⟨5,5,0⟩) case3Inverse38) (
  Nat.add (scale (mul3 a b c ⟨7,5,0⟩) case3Inverse39) (
  Nat.add (scale (mul3 a b c ⟨9,5,0⟩) case3Inverse40) (
  Nat.add (scale (mul3 a b c ⟨11,5,0⟩) case3Inverse41) (
  Nat.add (scale (mul3 a b c ⟨13,5,0⟩) case3Inverse42) (
  Nat.add (scale (mul3 a b c ⟨15,5,0⟩) case3Inverse43) (
  Nat.add (scale (mul3 a b c ⟨17,5,0⟩) case3Inverse44) (
  Nat.add (scale (mul3 a b c ⟨19,5,0⟩) case3Inverse45) (
  Nat.add (scale (mul3 a b c ⟨21,5,0⟩) case3Inverse46) (
  Nat.add (scale (mul3 a b c ⟨23,5,0⟩) case3Inverse47) (
    case3Dot48 a b c))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem case3Dot_eq (a b c : ℕ) :
    dot a b c case3PivLow case3NPacked = case3Dot0 a b c := by rfl

theorem case3PivFits : case3PivLow.all fits = true := by decide +kernel

theorem case3InverseBounds : case3NPacked.all (bound 1649) = true := by decide +kernel

theorem case3Product {i : ℕ} {r : RowSpec53}
    (he : product 1649 i (case3Dot0 (table 64 (U r)) (table 32 (V 9 r)) (table 32 (S 21 r))) = true) :
    checkLimbsB 32 4294967296 1009 1649 i 0
      (spComb 0 (case3PivLow.map (entryMod53 1009 21 9 r)) case3NPacked) = true := by
  apply product_dot case3PivFits
  rwa [case3Dot_eq]


open Packed53

theorem case3BatchSplit {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

theorem case3ProductAt {start len : ℕ} {ys : List RowSpec53}
    (h : (case3Rows.drop start).take len = ys)
    (j : ℕ) (hj : j < len) (r : RowSpec53)
    (hr : ys.getD j ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩ = r)
    {a b e : ℕ}
    (hu : table 64 (U r) = a)
    (hv : table 32 (V 9 r) = b)
    (hs : table 32 (S 21 r) = e)
    (he : product 1649 (start + j) (case3Dot0 a b e) = true) :
    checkLimbsB 32 4294967296 1009 1649 (start + j) 0
      (spComb 0 (case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD (start + j) ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))) case3NPacked) = true := by
  apply case3Product
  rw [← h, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj, List.getElem?_drop,
      ← List.getD_eq_getElem?_getD] at hr
  rw [hr, hu, hv, hs]
  exact he

set_option maxRecDepth 5000 in
theorem case3Segment0 : (case3Rows.drop 0).take 160 = case3Rows_p0 := by rfl
set_option maxRecDepth 5000 in
theorem case3Segment1 : (case3Rows.drop 160).take 160 = case3Rows_p1 := by rfl
set_option maxRecDepth 5000 in
theorem case3Segment2 : (case3Rows.drop 320).take 160 = case3Rows_p2 := by rfl
set_option maxRecDepth 5000 in
theorem case3Segment3 : (case3Rows.drop 480).take 160 = case3Rows_p3 := by rfl
set_option maxRecDepth 5000 in
theorem case3Segment4 : (case3Rows.drop 640).take 160 = case3Rows_p4 := by rfl
set_option maxRecDepth 5000 in
theorem case3Segment5 : (case3Rows.drop 800).take 160 = case3Rows_p5 := by rfl
set_option maxRecDepth 5000 in
theorem case3Segment6 : (case3Rows.drop 960).take 160 = case3Rows_p6 := by rfl
set_option maxRecDepth 5000 in
theorem case3Segment7 : (case3Rows.drop 1120).take 160 = case3Rows_p7 := by rfl
set_option maxRecDepth 5000 in
theorem case3Segment8 : (case3Rows.drop 1280).take 160 = case3Rows_p8 := by rfl
set_option maxRecDepth 5000 in
theorem case3Segment9 : (case3Rows.drop 1440).take 160 = case3Rows_p9 := by rfl
set_option maxRecDepth 5000 in
theorem case3Segment10 : (case3Rows.drop 1600).take 49 = case3Rows_p10 := by rfl
theorem case3Factor0_0 : table 64 (U ⟨0, 1, 0, false, 1, 1, -16, 1, 0⟩) = 0x400 := by decide +kernel
theorem case3Factor1_0 : table 32 (V 9 ⟨0, 1, 0, false, 1, 1, -16, 1, 0⟩) = 0x401 := by decide +kernel
theorem case3Factor2_0 : table 32 (S 21 ⟨0, 1, 0, false, 1, 1, -16, 1, 0⟩) = 0xdaa40f36f762a5ed36ffe08465d96329dafe5d80f65fa95d9438cafe9d7fe6a3dc43c0ed500f8401 := by decide +kernel
theorem case3Factor2_1 : table 32 (S 21 ⟨0, 1, 0, false, 1, 1, -16, 1, 1⟩) = 0xaffaacdbae36b0d0116b9649c621391d58e76a7183d3a33ec2e510d69139f629cbf301c03d100400 := by decide +kernel
theorem case3Factor2_2 : table 32 (S 21 ⟨0, 1, 0, false, 1, 1, -16, 1, 2⟩) = 0x674de87819ef834fb895c4514bf0a1bc8e6c10b4545b88a5c3f3c52e238d501126660ff040100000 := by decide +kernel
theorem case3Factor2_3 : table 32 (S 21 ⟨0, 1, 0, false, 1, 1, -16, 1, 3⟩) = 0x4517790a15753d78e4e218b7e1d93ec425402dc42db83987699f693b16054bf3287bb10040000000 := by decide +kernel
theorem case3Factor2_4 : table 32 (S 21 ⟨0, 1, 0, false, 1, 1, -16, 1, 4⟩) = 0x9f12b924f9524a7e324c962892737dcb62ae42d81726a8df8689d03e3e5ee7f2de84010000000000 := by decide +kernel
theorem case3Factor2_5 : table 32 (S 21 ⟨0, 1, 0, false, 1, 1, -16, 1, 5⟩) = 0xa0de39f4e4af11ae6b5e5a851500e1485caa4ebad34af846cd5c32dde6a452f91004000000000000 := by decide +kernel
theorem case3Factor2_6 : table 32 (S 21 ⟨0, 1, 0, false, 1, 1, -16, 1, 6⟩) = 0xf589e1764041278e15b7cbf4546e731a7c84a38cebb820a2e0f6b2901469e0401000000000000000 := by decide +kernel
theorem case3Factor2_7 : table 32 (S 21 ⟨0, 1, 0, false, 1, 1, -16, 1, 7⟩) = 0xf733f1401fb12f0afde8931c9da12c2c6690afe89cc507d989f5f6821f7100400000000000000000 := by decide +kernel
theorem case3Factor2_8 : table 32 (S 21 ⟨0, 1, 0, false, 1, 1, -16, 1, 8⟩) = 0x10d2cb9dcc82207812f36bd7c46fb31395d1acf525976023ca2f9a5d840100000000000000000000 := by decide +kernel
theorem case3Factor2_9 : table 32 (S 21 ⟨0, 1, 0, false, 1, 1, -16, 1, 9⟩) = 0xae71b3e74189332d832dd6f948434ef04d6abe5b47e3d4639ef0f510040000000000000000000000 := by decide +kernel
theorem case3Factor2_10 : table 32 (S 21 ⟨0, 1, 0, false, 1, 2, -32, 1, 0⟩) = 0xdda9ac7dc0f8e38b8e40f7dbac98a41e518bb163931683c418bd25f718aff315cda0e18440ff4401 := by decide +kernel
theorem case3Factor2_11 : table 32 (S 21 ⟨0, 1, 0, false, 1, 2, -32, 1, 1⟩) = 0x74afbdd2693242b44a41132436859244d5bf794758d5b4e3e89bdf88dac9688bb1d0620b7b100400 := by decide +kernel
theorem case3Factor2_12 : table 32 (S 21 ⟨0, 1, 0, false, 1, 2, -32, 1, 2⟩) = 0x37c8f5cb1c13217a3b90192272e6dcc1b4640736140a66fac7bcb2caba972595c3d45ae440100000 := by decide +kernel
theorem case3Factor2_13 : table 32 (S 21 ⟨0, 1, 0, false, 1, 2, -32, 1, 3⟩) = 0xc96a1f2175c2e6f86720d76ac13c73e9e159bafbcfae00dbe69be5df5190cb1ea25b710040000000 := by decide +kernel
theorem case3Factor2_14 : table 32 (S 21 ⟨0, 1, 0, false, 2, 1, -8, 1, 0⟩) = 0xc4d18f3a7b4ad55931afcf60fcc418fba77c919471abc6844a3cd5c7363d8bf2d8443c7c440fa401 := by decide +kernel
theorem case3Factor2_15 : table 32 (S 21 ⟨0, 1, 0, false, 2, 1, -8, 1, 1⟩) = 0x983c83f52c1f899ab6d5037357e3b5de95acb8c966b19f0b82c863e1c1b4a18934b3d3303e100400 := by decide +kernel
theorem case3Factor2_16 : table 32 (S 21 ⟨0, 1, 0, false, 2, 1, -8, 1, 2⟩) = 0xdbb004eaf38a3417989cd85f35ef3c4110730cfd63aa8c630220a30ee63602b84e9980f640100000 := by decide +kernel
theorem case3Factor2_17 : table 32 (S 21 ⟨0, 1, 0, false, 2, 1, -8, 1, 3⟩) = 0xda471e306b6c8b048f621f9a9bbd84f84a1be5b95d69da1a08b11e6ac56b14b5ba03d10040000000 := by decide +kernel
theorem case3Factor2_18 : table 32 (S 21 ⟨0, 1, 0, false, 2, 1, -8, 1, 4⟩) = 0x1def404c0b2cd7ada2f4a9a5704fa102386995e3b9cf3aa46ad00d10f0a43cbc0f24010000000000 := by decide +kernel
theorem case3Factor2_19 : table 32 (S 21 ⟨0, 1, 0, true, 1, 1, 8, 1, 0⟩) = 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001 := by decide +kernel
theorem case3Factor2_20 : table 32 (S 21 ⟨0, 1, 0, true, 1, 1, 8, 1, 1⟩) = 0x980293f6c51fb58ab51c034bc7e03cdea97cbb28668d8f086fc85b31c23da1b5e4b01e3001000400 := by decide +kernel
theorem case3Factor1_21 : table 32 (V 9 ⟨0, 1, 1, false, 1, 1, -16, 1, 0⟩) = 0x100402409 := by decide +kernel
theorem case3Factor2_34 : table 32 (S 21 ⟨0, 1, 1, true, 1, 1, 8, 1, 2⟩) = 0x20f00adef37274182c9c241f39db3cbb507cb8fd98ea836702dbe300e236f9f8412d800600100000 := by decide +kernel
theorem case3Factor1_35 : table 32 (V 9 ⟨0, 1, 2, false, 1, 1, -16, 1, 0⟩) = 0x40100802009024 := by decide +kernel
theorem case3Factor2_45 : table 32 (S 21 ⟨0, 1, 2, true, 1, 1, 8, 1, 3⟩) = 0xda780e33866cb4148c8f1fa48bbe6df8750be6385d554a19e9b120bac68614896a00200040000000 := by decide +kernel
theorem case3Factor1_46 : table 32 (V 9 ⟨0, 1, 3, false, 1, 1, -16, 1, 0⟩) = 0x100401c0701c07015054 := by decide +kernel
theorem case3Factor2_54 : table 32 (S 21 ⟨0, 1, 3, true, 1, 1, 8, 1, 4⟩) = 0xdeaf4f780bcf97a226f452e57f7ba1fa786631e3428f35206a2c4d1ed4a4bffc00a0010000000000 := by decide +kernel
theorem case3Factor1_55 : table 32 (V 9 ⟨0, 1, 4, false, 1, 1, -16, 1, 0⟩) = 0x401006018054150380e01f87e := by decide +kernel
theorem case3Factor2_62 : table 32 (S 21 ⟨0, 1, 4, true, 1, 1, 8, 1, 5⟩) = 0xd577fd9e643846bbc57a21140a87d1fb80dd0c2cb6539dc4df40b797c5a453c30004000000000000 := by decide +kernel
theorem case3Factor2_63 : table 32 (S 21 ⟨0, 1, 4, true, 2, 1, 4, 1, 0⟩) = 0x18018019fa9dd9a97d941970eaf0af4a04a82d7f5705744a3de10e1cb7c03c03c03d001001001001 := by decide +kernel
theorem case3Factor1_64 : table 32 (V 9 ⟨0, 1, 5, true, 1, 1, 8, 1, 0⟩) = 0x3c0f43d0ff03c08c230461181f87e := by decide +kernel
theorem case3Factor2_70 : table 32 (S 21 ⟨0, 1, 5, true, 1, 1, 8, 1, 6⟩) = 0x6913feb029f68ec8da108ab12e07e7dc9e7737a7459764ee04c55ec9db0f0e001000000000000000 := by decide +kernel
theorem case3Factor2_72 : table 32 (S 21 ⟨0, 1, 5, true, 2, 1, 4, 1, 1⟩) = 0xba0b489203f528702996d0509a236b6354d7260b4a32960ac67243a8e38f6905a43d000c00800400 := by decide +kernel
theorem case3Factor1_73 : table 32 (V 9 ⟨0, 1, 6, true, 1, 1, 8, 1, 0⟩) = 0xf03c0f03c87a1e43d0f8c230380e015054 := by decide +kernel
theorem case3Factor2_80 : table 32 (S 21 ⟨0, 1, 6, true, 1, 1, 8, 1, 7⟩) = 0xad1a94eb959bb25271caf9691f4df6726f1874cb5c676a7b089d7844784000400000000000000000 := by decide +kernel
theorem case3Factor2_83 : table 32 (S 21 ⟨0, 1, 6, true, 2, 1, 4, 1, 2⟩) = 0xc1094e365b2788207b938344198fafa044de495e81aac90ed44ff368e29f4ef2da00600300100000 := by decide +kernel
theorem case3Factor1_84 : table 32 (V 9 ⟨0, 1, 7, true, 1, 1, 8, 1, 0⟩) = 0x3c0f02d0b41685a87a1ef03c0541501c07009024 := by decide +kernel
theorem case3Factor2_92 : table 32 (S 21 ⟨0, 1, 7, true, 1, 1, 8, 1, 8⟩) = 0xbf2a12ac9fce5fb2abcdfb9a68c67e647c50d6e2e869c3f1b7b775e1200100000000000000000000 := by decide +kernel
theorem case3Factor2_93 : table 32 (S 21 ⟨0, 1, 7, true, 1, 2, 16, 1, 0⟩) = 0x21e40092f799e5e292ff1bc469ed63d29af16980061fa66994c38af1297f15e3d387c00f10004001 := by decide +kernel
theorem case3Factor2_94 : table 32 (S 21 ⟨0, 1, 7, true, 1, 2, 16, 1, 1⟩) = 0xafc47cd843368e40128696755622b81d6637698083eb733d2fe52e4692b8f6155bf0f0c002000400 := by decide +kernel
theorem case3Factor2_98 : table 32 (S 21 ⟨0, 1, 7, true, 2, 1, 4, 1, 3⟩) = 0x2e009c4322285048c8a428b0d88f8ece1b79f848626acc3d0bf9224fb348de10f280100040000000 := by decide +kernel
theorem case3Factor1_99 : table 32 (V 9 ⟨0, 1, 8, true, 1, 1, 8, 1, 0⟩) = 0xf03c0781e02d0b40f03c43d0f601801c0700802002409 := by decide +kernel
theorem case3Factor2_108 : table 32 (S 21 ⟨0, 1, 8, true, 1, 1, 8, 1, 9⟩) = 0x2f23a2c3758017be37e99d81acc30bc906a60452c258882a817b4500040000000000000000000000 := by decide +kernel
theorem case3Factor2_111 : table 32 (S 21 ⟨0, 1, 8, true, 1, 2, 16, 1, 2⟩) = 0x950de74c190cc3400c95381143d4a13fce63b4b4a81b8721c3088521a78dac5129620f0c00100000 := by decide +kernel
theorem case3Factor2_112 : table 32 (S 21 ⟨0, 1, 8, true, 1, 2, 16, 1, 3⟩) = 0x4527a909dc7501a8e70f188731dab3c419d02e2d2d86e984889f55eb15ec4bcbf878400040000000 := by decide +kernel
theorem case3Factor2_117 : table 32 (S 21 ⟨0, 1, 8, true, 2, 1, 4, 1, 4⟩) = 0x50b4342476baa72043ccb0de63b454ce3554ca3388cda1bfca7c9ecdc6ff378f0050010000000000 := by decide +kernel
theorem case3Factor1_118 : table 32 (V 9 ⟨0, 1, 9, false, 0, 0, 0, 1, 0⟩) = 0xcb72df03c03c0f00f03c03c0f4010010040040100100400401 := by decide +kernel
theorem case3Factor2_118 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 0⟩) = 0x1 := by decide +kernel
theorem case3Factor2_119 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 1⟩) = 0x400 := by decide +kernel
theorem case3Factor2_120 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 2⟩) = 0x100000 := by decide +kernel
theorem case3Factor2_121 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 3⟩) = 0x40000000 := by decide +kernel
theorem case3Factor2_122 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 4⟩) = 0x10000000000 := by decide +kernel
theorem case3Factor2_123 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 5⟩) = 0x4000000000000 := by decide +kernel
theorem case3Factor2_124 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 6⟩) = 0x1000000000000000 := by decide +kernel
theorem case3Factor2_125 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 7⟩) = 0x400000000000000000 := by decide +kernel
theorem case3Factor2_126 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 8⟩) = 0x100000000000000000000 := by decide +kernel
theorem case3Factor2_127 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 9⟩) = 0x40000000000000000000000 := by decide +kernel
theorem case3Factor2_128 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 10⟩) = 0x10000000000000000000000000 := by decide +kernel
theorem case3Factor2_129 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 11⟩) = 0x4000000000000000000000000000 := by decide +kernel
theorem case3Factor2_130 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 12⟩) = 0x1000000000000000000000000000000 := by decide +kernel
theorem case3Factor2_131 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 13⟩) = 0x400000000000000000000000000000000 := by decide +kernel
theorem case3Factor2_132 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 14⟩) = 0x100000000000000000000000000000000000 := by decide +kernel
theorem case3Factor2_133 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 15⟩) = 0x40000000000000000000000000000000000000 := by decide +kernel
theorem case3Factor2_134 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 16⟩) = 0x10000000000000000000000000000000000000000 := by decide +kernel
theorem case3Factor2_135 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 17⟩) = 0x4000000000000000000000000000000000000000000 := by decide +kernel
theorem case3Factor2_136 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 18⟩) = 0x1000000000000000000000000000000000000000000000 := by decide +kernel
theorem case3Factor2_137 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 19⟩) = 0x400000000000000000000000000000000000000000000000 := by decide +kernel
theorem case3Factor2_138 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 20⟩) = 0x100000000000000000000000000000000000000000000000000 := by decide +kernel
theorem case3Factor2_139 : table 32 (S 21 ⟨0, 1, 9, false, 0, 0, 0, 1, 21⟩) = 0x40000000000000000000000000000000000000000000000000000 := by decide +kernel
theorem case3Factor0_140 : table 64 (U ⟨0, 3, 0, false, 1, 1, -16, 1, 0⟩) = 0x40000000 := by decide +kernel
theorem case3Factor0_217 : table 64 (U ⟨0, 5, 0, false, 1, 1, -16, 1, 0⟩) = 0x4000000000000 := by decide +kernel
theorem case3Factor0_259 : table 64 (U ⟨0, 7, 0, false, 1, 1, -16, 1, 0⟩) = 0x400000000000000000 := by decide +kernel
theorem case3Factor0_280 : table 64 (U ⟨0, 9, 0, false, 1, 1, -16, 1, 0⟩) = 0x40000000000000000000000 := by decide +kernel
theorem case3Factor0_288 : table 64 (U ⟨0, 11, 9, true, 1, 1, 8, 1, 0⟩) = 0x4000000000000000000000000000 := by decide +kernel
theorem case3Factor0_289 : table 64 (U ⟨1, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 := by decide +kernel
theorem case3Factor2_311 : table 32 (S 21 ⟨1, 0, 1, false, 1, 1, 24, 1, 0⟩) = 0x3cba71467a99d942e52e6c7d9fc02a3f9af0f1fbe21766d35b3daff12ba05dd8a97738b0e4006001 := by decide +kernel
theorem case3Factor2_312 : table 32 (S 21 ⟨1, 0, 1, false, 1, 1, 24, 1, 1⟩) = 0xb759c38043ccb0679d2e727dbdc8231d44788d528d432113a65b6e4463d6b925b1532ab3c3000400 := by decide +kernel
theorem case3Factor2_313 : table 32 (S 21 ⟨1, 0, 1, false, 1, 1, 24, 1, 2⟩) = 0x5314d74d6159d15bb1b7bd26dda0a12ab77d5de45dddc044ac089875ffae954fc01dad1200100000 := by decide +kernel
theorem case3Factor2_314 : table 32 (S 21 ⟨1, 0, 1, false, 1, 1, 24, 1, 3⟩) = 0x67a7a0c69476efd49febb56a51db1de34550d3df5aaf066488be65cca2479300eb2c600040000000 := by decide +kernel
theorem case3Factor2_315 : table 32 (S 21 ⟨1, 0, 1, false, 1, 1, 24, 1, 4⟩) = 0x5d768bb52a5cd9474d3a1b689e25fda40ea6b1b7c8b9f6e909a30028aca7846381e0010000000000 := by decide +kernel
theorem case3Factor2_316 : table 32 (S 21 ⟨1, 0, 1, false, 1, 1, 24, 1, 5⟩) = 0xbf5ca1ca99c072e8c6d55abbbe7e5e1494a143b8bef42ac56266065e28f1f9490004000000000000 := by decide +kernel
theorem case3Factor2_317 : table 32 (S 21 ⟨1, 0, 1, false, 1, 1, 24, 1, 6⟩) = 0x323a04f829f19d289b7c897419fb2090f055d6110fa7bff30045f5d8be12a001000000000000000 := by decide +kernel
theorem case3Factor2_318 : table 32 (S 21 ⟨1, 0, 1, false, 1, 1, 24, 1, 7⟩) = 0x36a926560e9237aafc0be9a64cd0f736f728e40968a0d12b7e7cc548b0c000400000000000000000 := by decide +kernel
theorem case3Factor2_319 : table 32 (S 21 ⟨1, 0, 1, false, 1, 1, 24, 1, 8⟩) = 0xc42fa2341a39607a67103d8ed4382b52413e1b4497a7aae0f49b2b73600100000000000000000000 := by decide +kernel
theorem case3Factor2_320 : table 32 (S 21 ⟨1, 0, 1, false, 1, 2, 48, 1, 0⟩) = 0xea9e2f46a003acb1e1fb712568bd7150d182b97e0cbc8d74514f5968adc5907e82f44398d1e0c001 := by decide +kernel
theorem case3Factor2_321 : table 32 (S 21 ⟨1, 0, 1, false, 2, 1, 12, 1, 0⟩) = 0x3c7b152dc0b1b8412efb792c9a20367f67776674b5689f4df634a0a8917e321619aa2cb3c9003001 := by decide +kernel
theorem case3Factor2_322 : table 32 (S 21 ⟨1, 0, 1, false, 2, 1, 12, 1, 1⟩) = 0x8b51dd2c5153ade46053fc821f45ade9ba929f5a3a4d761f6ae5b366e4f716a9beb5a6c01800400 := by decide +kernel
theorem case3Factor2_323 : table 32 (S 21 ⟨1, 0, 1, false, 2, 1, 12, 1, 2⟩) = 0x88c8fadca716f02e44217996eec73c28ce5b5cbbdd9153b092dbc2522723d990c1ff600900100000 := by decide +kernel
theorem case3Factor2_324 : table 32 (S 21 ⟨1, 0, 1, false, 2, 1, 12, 1, 3⟩) = 0xc978043601db0b144f5dc536cbbd9e1a54660d615e2fdf25e97631961d2e484fe6bc300040000000 := by decide +kernel
theorem case3Factor2_325 : table 32 (S 21 ⟨1, 0, 1, false, 2, 1, 12, 1, 4⟩) = 0xde9f86e04e6d912152b4fa657a520d08ce43bdef17b655219767dd92be42ed48e0f0010000000000 := by decide +kernel
theorem case3Factor2_327 : table 32 (S 21 ⟨1, 0, 1, true, 1, 1, -12, 1, 0⟩) = 0xc03b1a99c04af84e9afb836c95a4367d2778627447289079f6c7e0a7357eca56161e2c48890f9401 := by decide +kernel
theorem case3Factor2_328 : table 32 (S 21 ⟨1, 0, 1, true, 1, 1, -12, 1, 1⟩) = 0x88a0dd12c15044e45ec3ff6f1f797dea37929fca39a4761fbae63e66da271548be8976c3d900400 := by decide +kernel
theorem case3Factor2_329 : table 32 (S 21 ⟨1, 0, 1, true, 1, 1, -12, 1, 2⟩) = 0x7388f4e8a7e5b021802182d6e1033cd38e5468bb1ed15c149220825da32322d0cdcb60f340100000 := by decide +kernel
theorem case3Factor2_330 : table 32 (S 21 ⟨1, 0, 1, true, 1, 1, -12, 1, 3⟩) = 0xc9471435f0db34044c94c5085bbe531a6ab60e905e0f4f2608760d861ec3486f36bfc10040000000 := by decide +kernel
theorem case3Factor2_345 : table 32 (S 21 ⟨1, 0, 2, true, 1, 1, -12, 1, 4⟩) = 0x1ddf88e44e8ed12e76b4022575760df38e4c09efe4f65aa597949d9d0a420f08eed4010000000000 := by decide +kernel
theorem case3Factor2_346 : table 32 (S 21 ⟨1, 0, 2, true, 2, 1, -6, 1, 0⟩) = 0x82c517aef75ebb280ef3b2c31282868d44a513bb025f7bd42afab4a312808d8f24a11fc6424fac01 := by decide +kernel
theorem case3Factor2_358 : table 32 (S 21 ⟨1, 0, 3, true, 1, 1, -12, 1, 5⟩) = 0xe2583d630810f066c5ba2107b2ef65416f2a8b8e936b83ec0d9f6936cc60fbba9004000000000000 := by decide +kernel
theorem case3Factor2_360 : table 32 (S 21 ⟨1, 0, 3, true, 2, 1, -6, 1, 1⟩) = 0x7b65ccd9ee4f511b24071d9ed704c96371316c90789fc88b9d2d7b7b2decab6ff6a8911b3e500400 := by decide +kernel
theorem case3Factor2_370 : table 32 (S 21 ⟨1, 0, 4, true, 1, 1, -12, 1, 6⟩) = 0x798f40ce897221328210f400d81f66b080438382b6f9ad950907ed5243ede7401000000000000000 := by decide +kernel
theorem case3Factor2_373 : table 32 (S 21 ⟨1, 0, 4, true, 2, 1, -6, 1, 2⟩) = 0x464de19192268bc941971e387957afe5b3335f3dc3f1b73c4daca24312d22890dd8cd8f7c0100000 := by decide +kernel
theorem case3Factor2_382 : table 32 (S 21 ⟨1, 0, 5, true, 1, 1, -12, 1, 7⟩) = 0x7e28beff2fdfd322701f52dde9436026e404cf263dad957396d4dee22f9100400000000000000000 := by decide +kernel
theorem case3Factor2_386 : table 32 (S 21 ⟨1, 0, 5, true, 2, 1, -6, 1, 3⟩) = 0x453e8d6c5caada6af7c0d955688c4223919f988ced1dfa7ae6a613d251b0f12d55a3d90040000000 := by decide +kernel
theorem case3Factor2_395 : table 32 (S 21 ⟨1, 0, 6, true, 1, 1, -12, 1, 8⟩) = 0xdcd3d8ba62451fb37fe11c66b3eb7c59fafef1ec79261b7f046adaae140100000000000000000000 := by decide +kernel
theorem case3Factor2_396 : table 32 (S 21 ⟨1, 0, 6, true, 1, 2, -24, 1, 0⟩) = 0xbffa7e827a62994ce12e903d90042abcdafed5fb1a5768f75bbeeffe9fa09e98a653384ba40f6401 := by decide +kernel
theorem case3Factor2_401 : table 32 (S 21 ⟨1, 0, 6, true, 2, 1, -6, 1, 4⟩) = 0xabf7da6ee951810eeca9715e6d4ec6909c794efd85d47e0bd71cd72f33978021cf4c010000000000 := by decide +kernel
theorem case3Factor2_402 : table 32 (S 21 ⟨1, 0, 6, true, 3, 1, -4, 1, 0⟩) = 0xe4418fadfa5e99a64994e330e4d4afb244a7997fa5457b7e3d1b4e1313c0c043cf8900ec410fb401 := by decide +kernel
theorem case3Factor2_412 : table 32 (S 21 ⟨1, 0, 7, true, 1, 1, -12, 1, 9⟩) = 0x30f53630ba801a4653ceab5f3b800d317879459c01b27face9d67790040000000000000000000000 := by decide +kernel
theorem case3Factor2_414 : table 32 (S 21 ⟨1, 0, 7, true, 1, 2, -24, 1, 1⟩) = 0xb7655383aecc8eb79ec372416dcbce1d7aa88e9f8d7bf1104b5b50d4601bb9196150c7b3fc100400 := by decide +kernel
theorem case3Factor2_415 : table 32 (S 21 ⟨1, 0, 7, true, 1, 2, -24, 1, 2⟩) = 0xa954d87961a2915415b73f66d224a1d1f77269e49e9dcf80acf3d879cbae670fcfa9adea40100000 := by decide +kernel
theorem case3Factor2_421 : table 32 (S 21 ⟨1, 0, 7, true, 2, 1, -6, 1, 5⟩) = 0x163cf4759d7aba2d3630cdc70f1126b407c91ebff578454114cbba7d3c0cbd3cd004000000000000 := by decide +kernel
theorem case3Factor2_423 : table 32 (S 21 ⟨1, 0, 7, true, 3, 1, -4, 1, 1⟩) = 0xba33d891eef516a02a5bd06e8a2086636a4725e64a0c86092b727b78e0626939743ef10c3e900400 := by decide +kernel
theorem case3Factor0_468 : table 64 (U ⟨1, 1, 0, false, 1, 1, 24, 1, 0⟩) = 0xfafbe71ed0588ae9382a63f7d8763aabc289c667b1d31dd033d1e3e1c1d96f643b414323f3384c4aae8af7e4d153e1731f3682333ac4e84e0fe2c2698f69fc31682944b4780f700c0140200300400400 := by decide +kernel
theorem case3Factor2_477 : table 32 (S 21 ⟨1, 1, 0, false, 1, 1, 24, 1, 9⟩) = 0xebdd64d1088932060290eba94c166bea71b72ae56019ae449a644f00040000000000000000000000 := by decide +kernel
theorem case3Factor2_479 : table 32 (S 21 ⟨1, 1, 0, false, 1, 2, 48, 1, 1⟩) = 0xcc0314f5882185d8def69f4beab99644c696e32062bbb0b3096b9f90a644ec87d53daad686000400 := by decide +kernel
theorem case3Factor2_480 : table 32 (S 21 ⟨1, 1, 0, false, 1, 2, 48, 1, 2⟩) = 0x3fecf9ff63bbd3462a4529de338edc7b7a5ba87d971347fa323fccd942f5ebbed0e2c32400100000 := by decide +kernel
theorem case3Factor2_481 : table 32 (S 21 ⟨1, 1, 0, false, 1, 2, 48, 1, 3⟩) = 0xafd504d66bbcad421547a93e013e54d81b85d36384d6a1440b13e743f5ee51c70d28c00040000000 := by decide +kernel
theorem case3Factor2_580 : table 32 (S 21 ⟨1, 1, 8, true, 1, 2, -24, 1, 3⟩) = 0x679770c55d76cf449c06b554c1d8d4e379c0d0125a90166769be595ca1aa933e3b2f910040000000 := by decide +kernel
theorem case3Factor0_608 : table 64 (U ⟨1, 2, 0, false, 1, 1, 24, 1, 0⟩) = 0xe53dcc0e12163c62f049d39e1f4ec502dea6d79898498a0d283a54e1bf3cae2336aa2cb1fbb350452fa007f28ea62392e4bad2a046885d62e3fb02247b19f50bdee55a58f30fa80f0140180180100000 := by decide +kernel
theorem case3Factor2_709 : table 32 (S 21 ⟨1, 2, 9, true, 1, 2, -24, 1, 4⟩) = 0x9f3684112a9f9948793ae12891a1fd584ea915b733f9f8dd0959402718a778238de4010000000000 := by decide +kernel
theorem case3Factor0_714 : table 64 (U ⟨1, 3, 0, false, 1, 1, 24, 1, 0⟩) = 0x8e31f03aefd13b05ea91669d5bca0f40b7d3929706dba6503667e21364c74015f74dcc5eed1bdd59918234333013102876aae86c7a2d17edcbcbbe5e0e73e3fa81d9ce152f0f8c0a00a0080040000000 := by decide +kernel
theorem case3Factor0_791 : table 64 (U ⟨1, 4, 0, false, 1, 1, 24, 1, 0⟩) = 0x380d9979b0c9db4076b7a1c592b14786f404b944a366219e110e6fd44a1e23f8936d807ef869026c04fe9d9e14393e2b6e11ca431b12cfdf7590d4e493b79cda53d9d43fb46f4603c028010000000000 := by decide +kernel
theorem case3Factor0_848 : table 64 (U ⟨1, 5, 0, false, 1, 1, 24, 1, 0⟩) = 0xe5b579d65be2ee4d724bf4dbda049dccbea5780dac620b546283779cb087fb43269012412b00e2d7588b5a6042e83d09cc319d522c8221d0fe6f476fa2779869dc4cfe9fbdc01500c004000000000000 := by decide +kernel
theorem case3Factor0_890 : table 64 (U ⟨1, 6, 0, false, 1, 1, 24, 1, 0⟩) = 0x6470e917e689b9206ed9dd2d488abb6f4e2ecdd3e08b1b7f372567f68a86516821be27a2bde74f6fbfd254fe77592bb091f26de43629adc9b91f4431b1797ade66a494da807003801000000000000000 := by decide +kernel
theorem case3Factor0_921 : table 64 (U ⟨1, 7, 0, false, 1, 1, 24, 1, 0⟩) = 0xf6065c0586e8600bac0910cb0ce2370f5a63c988bd31a85968989ea092c0ad81a739cce4bcb3f0bfb44d67119f859a630560737b6459ad4f0ce1dc23a817dd50773afc02401000400000000000000000 := by decide +kernel
theorem case3Factor0_942 : table 64 (U ⟨1, 8, 0, false, 1, 1, 24, 1, 0⟩) = 0x6849e31d99bb66fecdd53260557f85693f05fdf4dc62401d48d90bd915bb5eea99984d1583ee4b62906ae1d75c28d7716d7673504fa3163b608b054f541e2ce3594dcb40480100000000000000000000 := by decide +kernel
theorem case3Factor0_956 : table 64 (U ⟨1, 9, 0, false, 1, 1, 24, 1, 0⟩) = 0x185daa0a6dec4a19a242ad4585d6e9a6d4e783e70ed049de90e1d65e04e3e947ebf5582061acd5e272586a058b1d17723b7d363db7cb5f4e591d650574df1556ef370140040000000000000000000000 := by decide +kernel
theorem case3Factor0_964 : table 64 (U ⟨1, 10, 0, false, 1, 1, 24, 1, 0⟩) = 0x2855cd7a71d4558da68c790c66874d1657ef01e5355e1e988b9cc879d2c1dff790fb64da8a82cb5932392a047b7f23bb3f9a586b418672a5482237b53c77143908058010000000000000000000000000 := by decide +kernel
theorem case3Factor0_968 : table 64 (U ⟨1, 11, 9, true, 1, 1, -12, 1, 0⟩) = 0x55bee120e430ba685dbef798c7b9491e36ef22eac0c911b9ea6d28f8199bbffb46ed24b39138a759d05d06828b901fbe1def11cc28a5d46608bfc216a2f7e4e018004000000000000000000000000000 := by decide +kernel
theorem case3Factor0_969 : table 64 (U ⟨2, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x8708747a4024024026f76ea6765a5ea40a40a6ff6f06f4604682a7b66d635574ab2daf5a05a83d8018018019fa9dd9a97d941970eaf0af4a04a82d7f5705744a3de10e1cb7c03c03c03d001001001001 := by decide +kernel
theorem case3Factor2_991 : table 32 (S 21 ⟨2, 0, 1, false, 1, 1, -96, 1, 0⟩) = 0xf60f282fb7640a4b27a0a5d93af11f7ae67e31c5360fa97f38910245ebaeca9b10183f27487e4401 := by decide +kernel
theorem case3Factor2_992 : table 32 (S 21 ⟨2, 0, 1, false, 1, 1, -96, 1, 1⟩) = 0x6de2b5406562178fab092f109f5ae3928c89f9adb4daa9bb8a632f1659aa010244ee746573100400 := by decide +kernel
theorem case3Factor2_993 : table 32 (S 21 ⟨2, 0, 1, false, 1, 1, -96, 1, 2⟩) = 0x6becf01bb07f961fcee836c83032fdeeb91cee32a13ed31669880ce30101fbb18c72ab440100000 := by decide +kernel
theorem case3Factor2_994 : table 32 (S 21 ⟨2, 0, 1, false, 1, 1, -96, 1, 3⟩) = 0x9b607e5fc22f9ac9f8a4bb98fa537f0aab27a380914ef339a60b1500c1502ec71556710040000000 := by decide +kernel
theorem case3Factor2_995 : table 32 (S 21 ⟨2, 0, 1, false, 1, 1, -96, 1, 4⟩) = 0xb9d4e68141d9c6f041d00625be4cd2bccb2c3532a12d1d8c84e7078bd17670807844010000000000 := by decide +kernel
theorem case3Factor2_996 : table 32 (S 21 ⟨2, 0, 1, false, 1, 1, -96, 1, 5⟩) = 0xd71dea2db6fad1d4b93d8abe7dcbea11d866cf522440688725421f7daed0cc5b1004000000000000 := by decide +kernel
theorem case3Factor2_997 : table 32 (S 21 ⟨2, 0, 1, false, 1, 1, -96, 1, 6⟩) = 0xc50e418fd5c2a7c780c64a8cf7823d389280dad303e578de10bc87111ef154401000000000000000 := by decide +kernel
theorem case3Factor2_998 : table 32 (S 21 ⟨2, 0, 1, false, 1, 1, -96, 1, 7⟩) = 0x48488df45548f968cd2d863a4b1ba65cd1bdeef3b0c7d652cc98aa6ce0f100400000000000000000 := by decide +kernel
theorem case3Factor2_999 : table 32 (S 21 ⟨2, 0, 1, false, 1, 1, -96, 1, 8⟩) = 0x83e3e2da02cf0404da57275b7ab9a7888ef36595d86c3a4f93aa0152440100000000000000000000 := by decide +kernel
theorem case3Factor2_1000 : table 32 (S 21 ⟨2, 0, 1, false, 1, 2, -192, 1, 0⟩) = 0xbe9d5303f03de1ccc401be9d5303f03de1ccc401be9d5303f03de1ccc401be9d5303f03de1ccc401 := by decide +kernel
theorem case3Factor2_1001 : table 32 (S 21 ⟨2, 0, 1, false, 2, 1, -48, 1, 0⟩) = 0x11de2082a0f8ecbde5fb8b65670971ab918d0d7eeffc825051ad196719c56c3e8cd0436391ef0401 := by decide +kernel
theorem case3Factor2_1002 : table 32 (S 21 ⟨2, 0, 1, false, 2, 1, -48, 1, 1⟩) = 0xcc3c04f66921b948dcfb9f733aba5b44f886e0d1628360b0e86b9f80a5adecb7453e47d6b9100400 := by decide +kernel
theorem case3Factor2_1003 : table 32 (S 21 ⟨2, 0, 1, false, 2, 1, -48, 1, 2⟩) = 0xbcacf5cb634093499e45d29e3c3adc813a541c7d655347ce32bc8cd686f510fedee6c3d840100000 := by decide +kernel
theorem case3Factor2_1004 : table 32 (S 21 ⟨2, 0, 1, false, 2, 1, -48, 1, 3⟩) = 0xafea14d586bc91d216aaa901113d9dd82395d08e84e87147e613d7d3f60351f81d2b310040000000 := by decide +kernel
theorem case3Factor2_1005 : table 32 (S 21 ⟨2, 0, 1, false, 2, 1, -48, 1, 4⟩) = 0x69f244c4e927968b6c1457babe2d1cea69918c6a27314b44ed48c8064a8ecb4fec04010000000000 := by decide +kernel
theorem case3Factor2_1025 : table 32 (S 21 ⟨2, 0, 2, true, 1, 1, 48, 1, 4⟩) = 0x92b24b00e9d4d6845814a4fab1991c12299e386ad5714480edb388097e8e310fe3c0010000000000 := by decide +kernel
theorem case3Factor2_1038 : table 32 (S 21 ⟨2, 0, 3, true, 1, 1, 48, 1, 5⟩) = 0xbacbcba946e9c2119152abcf7f7d207f4f9bf134568c9ccb94ddccd5cb97f0520004000000000000 := by decide +kernel
theorem case3Factor2_1050 : table 32 (S 21 ⟨2, 0, 4, true, 1, 1, 48, 1, 6⟩) = 0x9eebfe1fe8a34610feda1abaffc00f47112320fafbce34befd883b9dabb154001000000000000000 := by decide +kernel
theorem case3Factor2_1062 : table 32 (S 21 ⟨2, 0, 5, true, 1, 1, 48, 1, 7⟩) = 0xc9f4b3ee52398ea6f7aca208d0b57b05ce273e3c0da5eaf164e66a03398000400000000000000000 := by decide +kernel
theorem case3Factor2_1075 : table 32 (S 21 ⟨2, 0, 6, true, 1, 1, 48, 1, 8⟩) = 0x9aab1df325084b967fa706d781c232c551db1c6cdd0d812b6de72fa6c00100000000000000000000 := by decide +kernel
theorem case3Factor2_1076 : table 32 (S 21 ⟨2, 0, 6, true, 1, 2, 96, 1, 0⟩) = 0x64f279bb7984a44a3a0569934d51f81a67195c5c64fa64b386b4249dfae31db1fac3fd508718001 := by decide +kernel
theorem case3Factor2_1092 : table 32 (S 21 ⟨2, 0, 7, true, 1, 1, 48, 1, 9⟩) = 0x20e6bac1b78ad2e58c48101f2f3d98ea99d330025a003788df94de00040000000000000000000000 := by decide +kernel
theorem case3Factor2_1094 : table 32 (S 21 ⟨2, 0, 7, true, 1, 2, 96, 1, 1⟩) = 0x6ddc65438c62279fa8e82f2e8f590e92b299fa44b4e479b8676310065a47013cd4ed7d654c000400 := by decide +kernel
theorem case3Factor2_1095 : table 32 (S 21 ⟨2, 0, 7, true, 1, 2, 96, 1, 2⟩) = 0xf5fec0c5bbf4b96dc8ee792c8cc72f1dab9dfae3d253e2956663c0c19410dcfb17032a4800100000 := by decide +kernel
theorem case3Factor0_1148 : table 64 (U ⟨2, 1, 0, false, 1, 1, -96, 1, 0⟩) = 0x6c643cfa381aa0add618842dfd1f2f490203e87b2b3041ef020f86d6b60b89ba8cb3541eefd8d02dba0b489203f528702996d0509a236b6354d7260b4a32960ac67243a8e38f6905a43d000c00800400 := by decide +kernel
theorem case3Factor2_1157 : table 32 (S 21 ⟨2, 1, 0, false, 1, 1, -96, 1, 9⟩) = 0xd63af69e2e3014fbfef33870cf6f6dee5b2bf6f1d2b91a24ea5a8310040000000000000000000000 := by decide +kernel
theorem case3Factor2_1159 : table 32 (S 21 ⟨2, 1, 0, false, 1, 2, -192, 1, 1⟩) = 0x676cbf535e718350647eae4bcf73882aa4404454f569ef93b2dfc620242a4008ffb3dc98e7100400 := by decide +kernel
theorem case3Factor2_1160 : table 32 (S 21 ⟨2, 1, 0, false, 1, 2, -192, 1, 2⟩) = 0x7a23e61d2e34d458d9242430a66eb374499b2b11f779617d4586c2d2f40ffb7e2710d56c40100000 := by decide +kernel
theorem case3Factor2_1161 : table 32 (S 21 ⟨2, 1, 0, false, 1, 2, -192, 1, 3⟩) = 0x89b738d670e2e1513c8f3dfe4c8449f24f8132368a86b0fc8a296760b696f3b8858cf10040000000 := by decide +kernel
theorem case3Factor2_1260 : table 32 (S 21 ⟨2, 1, 8, true, 1, 2, 96, 1, 3⟩) = 0x9b5eae5c2f2fa459fb4dbba62a50720a93f7a0719170233a4b0b2a10c2a12ef80555800040000000 := by decide +kernel
theorem case3Factor0_1288 : table 64 (U ⟨2, 2, 0, false, 1, 1, -96, 1, 0⟩) = 0x915f92ac99421b823692865c7e4611cc0c47ac5cf772b2b163cfba91ff8e169259ccc4c1dfb3bb25c1094e365b2788207b938344198fafa044de495e81aac90ed44ff368e29f4ef2da00600300100000 := by decide +kernel
theorem case3Factor2_1389 : table 32 (S 21 ⟨2, 2, 9, true, 1, 2, 96, 1, 4⟩) = 0x4294e945412286ff85d0f665b178d23f8b2391325b6d123884154783f5768bc07780010000000000 := by decide +kernel
theorem case3Factor0_1394 : table 64 (U ⟨2, 3, 0, false, 1, 1, -96, 1, 0⟩) = 0x80dfb150eb3d6c462baf97922964124c710cfab1e991b462e2f6b01a64bfc3b6f0fcdbd9957c3df32e009c4322285048c8a428b0d88f8ece1b79f848626acc3d0bf9224fb348de10f280100040000000 := by decide +kernel
theorem case3Factor0_1471 : table 64 (U ⟨2, 4, 0, false, 1, 1, -96, 1, 0⟩) = 0xa7925ca6885869c8f59c72222b9faae4d1d1d06d0b8c1b7ef46fda8302f53d85e412ffb6c61535cf50b4342476baa72043ccb0de63b454ce3554ca3388cda1bfca7c9ecdc6ff378f0050010000000000 := by decide +kernel
theorem case3Factor0_1528 : table 64 (U ⟨2, 5, 0, false, 1, 1, -96, 1, 0⟩) = 0x73e236dcc83598772d08f0564a51b3de49741426fbec4bb9f7039928b7bfe9fc76b5a4a9e8ad13522124513eebbd51dce3cccdf4925d0d9aaba18888a386d7e184776f1f462d54018004000000000000 := by decide +kernel
theorem case3Factor0_1570 : table 64 (U ⟨2, 6, 0, false, 1, 1, -96, 1, 0⟩) = 0x308a4ac07af69917aa31e377f4dfd2c2c9df5fe17d6c13c5b7d7f6852f54b82bb8f0261716d9fec023d8b13f4ac2b70039095b77a6d42ad85260c6dfc24a72a3badb11b52dc007001000000000000000 := by decide +kernel
theorem case3Factor0_1601 : table 64 (U ⟨2, 7, 0, false, 1, 1, -96, 1, 0⟩) = 0x74d48e5fbc7c418610d1d08ed79b7645e17e07d91e75fa532cba3d1a69ca6cfaf56549cc16d6d3ae713032b45513c3480b339abad1f815c787ec22ff7d9500ab0db76699002000400000000000000000 := by decide +kernel
theorem case3Factor0_1622 : table 64 (U ⟨2, 8, 0, false, 1, 1, -96, 1, 0⟩) = 0x8d730b6cc42c71b58b193caf61112cbe935d7ad6e330006c38d17ce1349d6cf72dee85b2b4c19b1f54f852db0daa09d28f4d4d753eabda0bee1bafec9da4221a5375ad00900100000000000000000000 := by decide +kernel
theorem case3Factor0_1636 : table 64 (U ⟨2, 9, 0, false, 1, 1, -96, 1, 0⟩) = 0xa6cd7dc0ab7dfa8a2ad15d198156bfb9b613f4864dc8a460380e4177ae4cc6edff2b4607c313bf659f7afece2275e471a7385f5839ae99a4de56dc6f9cf0166fc3dc0280040000000000000000000000 := by decide +kernel
theorem case3Factor0_1644 : table 64 (U ⟨2, 10, 0, false, 1, 1, -96, 1, 0⟩) = 0xd499b21fe8dc6e7c310b389cb958e2dc1003f51a3d5173f031fbcf62fc9956293a9ecda919988da831f37f486ca69110a935f7c97df135687e0dfcc4a27d32382f0b0010000000000000000000000000 := by decide +kernel
theorem case3Factor0_1648 : table 64 (U ⟨2, 11, 9, true, 1, 1, 48, 1, 0⟩) = 0xf498a4f64aaafe28b945455cbb487ccd08df55ab89940047e97df35a5b7421f6e4ba8dbbe4e41cd4be2e53070a070bfc6b6e3830737de38267fec7b0518593bc30004000000000000000000000000000 := by decide +kernel

end
end Conjectures.Erdos.P931
